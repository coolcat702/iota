//! The FFI
//!
//! A foreign declaration is an ordinary `= _` binding that also names a C symbol. The rest of
//! the compiler treats it like a runtime primitive (`Intrinsic::Foreign`), so this module only
//! has to
//!
//!   1. turn the declared Iota type into a C signature ([`collect`]), and
//!   2. write a C wrapper for each declaration the program uses ([`shim`]).
//!
//! The wrappers are compiled by the same C compiler as the runtime, so that takes care
//! of the platform ABI (struct passing, narrow integers, `bool`). The generated LLVM IR only
//! ever passes `i32`, `double` and pointers to a wrapper:
//!
//! | Iota                        | C                       | wrapper parameter(s)  |
//! |-----------------------------|-------------------------|-----------------------|
//! | `Int`, `Int32`, `UInt32`    | `int32_t`, `uint32_t`   | `int32_t`             |
//! | `Int8` ... `UInt16`         | `int8_t` ... `uint16_t` | `int32_t`             |
//! | `Int64`, `UInt64` (hi * lo) | `int64_t`, `uint64_t`   | `int32_t, int32_t`    |
//! | `Float32`, `Float`          | `float`, `double`       | `double`              |
//! | `Bool`, fieldless `type`    | `bool`, `int32_t`       | `int32_t` (the tag)   |
//! | `String`                    | `const char *`          | `void *` (a `StrBuf`) |
//! | `a * b * ...`               | `struct` by value       | one per field         |
//! | `Ptr a`                     | `T *`                   | `int32_t, int32_t`    |
//!
//! The library name `iota` is not a library: it asks for a memory operation on a pointer,
//! which the wrapper performs itself (see [`MEMORY_OPS`]).

use std::collections::HashMap;
use std::fmt::Write;

use crate::diag::Diagnostic;
use crate::parser::{Binding, KindAst, Program, Span, Spanned, TopLevel, Type, expr_to_type};

#[derive(Debug, Clone, PartialEq)]
pub enum CTy {
	/// An integer of at most 32 bits
	Int {
		bits: u8,
		signed: bool,
	},
	/// A 64-bit integer, `high * low` on the Iota side
	Int64 {
		signed: bool,
	},
	F32,
	F64,
	/// `Bool` (C `bool`) or a type whose constructors take no arguments (C `int32_t`, numbered
	/// in declaration order). `tags[i]` is the run time tag of the i-th declared constructor; it
	/// is filled in by the lowering, which knows the data layout.
	Enum {
		ctors: Vec<String>,
		tags: Vec<usize>,
		is_bool: bool,
	},
	Str,
	/// `Ptr a`, with the C type of `a` if it has one; without, the pointer is opaque.
	Ptr(Option<Box<CTy>>),
	Struct(Vec<CTy>),
	Unit,
	/// `FunPtr (a -> b -> IO r)`: the address of a C function, passed like a `Ptr`.
	Fun(Box<Sig>),
	/// An Iota function `a -> b -> IO r`; only as the argument of the `callback` operation.
	Callback(Box<Sig>),
	/// The `List a` that ends a variadic declaration: `a` is a type each of whose constructors
	/// carries one C value. Passed to the wrapper as a token; the arguments themselves are
	/// pushed into a frame beforehand (see [`VA_MAX`]).
	Va(Vec<VaAlt>),
}

/// The C signature of a function pointer or a callback.
#[derive(Debug, Clone, PartialEq)]
pub struct Sig {
	pub params: Vec<CTy>,
	pub ret: CTy,
}

/// One constructor of the argument type of a variadic declaration.
#[derive(Debug, Clone, PartialEq)]
pub struct VaAlt {
	pub ctor: String,
	pub ty: CTy,
}

impl CTy {
	/// The constructor that wraps the address of a pointer-like type.
	pub fn address_ctor(&self) -> Option<&'static str> {
		match self {
			CTy::Ptr(_) => Some(PTR_CTOR),
			CTy::Fun(_) => Some(FUN_CTOR),
			_ => None,
		}
	}
}

#[derive(Debug, Clone)]
pub struct Foreign {
	/// The Iota name, `Module:name`.
	pub name: String,
	pub lib: String,
	pub symbol: String,
	pub params: Vec<CTy>,
	/// The `t` of the declared `IO t`.
	pub ret: CTy,
	/// The address of a C variable or function, not a call: declared as a plain `Ptr t` or
	/// `FunPtr t`, with no parameters and no `IO`.
	pub global: bool,
}

const MAX_DEPTH: usize = 32;

/// The library name that selects a memory operation.
const MEMORY_LIB: &str = "iota";

/// The constructor of `Ptr` in `std/ffi.iota`.
pub const PTR_CTOR: &str = "Address";

/// The constructor of `FunPtr` in `std/ffi.iota`.
pub const FUN_CTOR: &str = "Entry";

/// How many variadic arguments one call can take. Each distinct mix of integer and floating
/// point arguments needs its own call in the wrapper, so this stays small.
pub const VA_MAX: usize = 8;

/// How many callbacks of one declaration can be alive at once.
const CALLBACK_POOL: usize = 32;

const MEMORY_OPS: &str = "`load : Ptr t -> IO t`, `store : Ptr t -> t -> IO Unit`, \
`alloc : Int -> IO (Ptr t)`, `offset : Ptr t -> Int -> IO (Ptr t)`, \
`string : Ptr a -> IO String`, `cstring : String -> IO (Ptr a)`, \
`call : FunPtr (a -> IO b) -> a -> IO b`, `callback : (a -> IO b) -> IO (FunPtr (a -> IO b))` \
or `release : FunPtr t -> IO Unit`";

impl Foreign {
	pub fn is_memory_op(&self) -> bool {
		self.lib == MEMORY_LIB
	}
}

#[derive(Clone)]
struct TypeDecl {
	params: usize,
	body: Type,
	opaque: bool,
}

/// The `Ptr a = Address (Int * Int)` and `FunPtr a = Entry (Int * Int)` of
/// `std/ffi.iota`.
fn is_address_decl(d: &TypeDecl, ctor: &str) -> bool {
	let Type::App(c, p) = &d.body else {
		return false;
	};
	d.params == 1
		&& matches!(&c.item, Type::Var(n) if n == ctor)
		&& matches!(&p.item, Type::Product(a, b)
			if matches!(a.item, Type::Int) && matches!(b.item, Type::Int))
}

struct Resolver {
	types: HashMap<String, TypeDecl>,
}

/// The names in `std/ffi.iota`: aliases that mean nothing special to the type checker but pick
/// the C type here. A user's own type of the same name with a different definition is not one.
fn builtin(name: &str, body: &Type) -> Option<CTy> {
	let int = |bits, signed| Some(CTy::Int { bits, signed });
	let is_int = |t: &Type| matches!(t, Type::Int);
	match body {
		Type::Int => match name {
			"Int8" => int(8, true),
			"UInt8" => int(8, false),
			"Int16" => int(16, true),
			"UInt16" => int(16, false),
			"Int32" => int(32, true),
			"UInt32" => int(32, false),
			_ => None,
		},
		Type::Float => match name {
			"Float32" => Some(CTy::F32),
			"Float64" => Some(CTy::F64),
			_ => None,
		},
		Type::Product(a, b) if is_int(&a.item) && is_int(&b.item) => match name {
			"Int64" => Some(CTy::Int64 { signed: true }),
			"UInt64" => Some(CTy::Int64 { signed: false }),
			_ => None,
		},
		_ => None,
	}
}

/// New data declarations wrap each constructor in `Annot(ctor, result)`; the C layout only
/// needs the constructor itself (`Ctor` or `Ctor Field`).
fn normalize_data_body(t: &Spanned<Type>) -> Spanned<Type> {
	match &t.item {
		Type::Sum(a, b) => Spanned {
			item: Type::Sum(Box::new(normalize_data_body(a)), Box::new(normalize_data_body(b))),
			span: t.span,
		},
		Type::Annot(inner, _) => normalize_data_body(inner),
		_ => t.clone(),
	}
}

/// The constructor names of `A + B + C`, if no constructor takes an argument.
fn nullary_ctors(t: &Type, out: &mut Vec<String>) -> bool {
	match t {
		Type::Sum(a, b) => nullary_ctors(&a.item, out) && nullary_ctors(&b.item, out),
		Type::Var(n) => {
			out.push(n.clone());
			true
		}
		_ => false,
	}
}

impl Resolver {
	fn insert_type(&mut self, module: &str, name: &str, decl: TypeDecl) {
		let short = name.rsplit(':').next().unwrap_or(name).to_string();
		self.types.insert(short, decl.clone());
		if !module.is_empty() {
			self.types.insert(format!("{module}:{name}"), decl);
		}
	}

	fn collect_types(&mut self, items: &[Spanned<TopLevel>], module: &str) {
		for it in items {
			match &it.item {
				TopLevel::Module(name, body) => {
					let m = if module.is_empty() {
						name.item.clone()
					} else {
						format!("{module}:{}", name.item)
					};
					self.collect_types(body, &m);
				}
				TopLevel::TypeDef(name, params, body, header) => {
					let n = name.item.0.join(":");
					self.insert_type(
						module,
						&n,
						TypeDecl {
							params: params.len(),
							body: normalize_data_body(body).item,
							opaque: header.opaque,
						},
					);
				}
				// A type alias is an ordinary `let` value of type `Type`.
				TopLevel::Binding(b)
					if b.foreign.is_none()
						&& b.value.is_some()
						&& b.with_clauses.is_empty() =>
				{
					let mut params = 0usize;
					let mut t = &b.typ.item;
					while let Type::Pi(_, _, _, rest) = t {
						params += 1;
						t = &rest.item;
					}
					if !matches!(t, Type::Var(n) if n == "Type") {
						continue;
					}
					let body = expr_to_type(b.value.as_ref().unwrap().clone()).item;
					if matches!(body, Type::Hole | Type::Term(_)) {
						continue;
					}
					self.insert_type(
						module,
						&b.name.item,
						TypeDecl {
							params,
							body,
							opaque: false,
						},
					);
				}
				_ => {}
			}
		}
	}

	/// Follow zero-parameter type aliases that are not themselves FFI types.
	fn expand<'b>(&'b self, mut t: &'b Type) -> &'b Type {
		for _ in 0..MAX_DEPTH {
			let Type::Var(n) = t else { break };
			match self.types.get(n) {
				Some(d)
					if d.params == 0
						&& !d.opaque
						&& !matches!(&d.body, Type::Sum(..))
						&& builtin(n.rsplit(':').next().unwrap_or(n), &d.body).is_none()
						&& n.rsplit(':').next().unwrap_or(n) != "String" =>
				{
						t = &d.body
				}
				_ => break,
			}
		}
		t
	}

	/// The C type of an argument, a result or a struct field.
	fn value(&self, t: &Type, depth: usize) -> Result<CTy, String> {
		if depth > MAX_DEPTH {
			return Err("this type is recursive, so it has no C layout".into());
		}
		Ok(match self.expand(t) {
			Type::Int => CTy::Int {
				bits: 32,
				signed: true,
			},
			Type::Float => CTy::F64,
			Type::Unit => CTy::Unit,
			Type::Char => {
				return Err(
					"`Char` is a whole code point, not a C `char`: use `Int8`, `UInt8` or `UInt32`"
						.into(),
				);
			}
			Type::Fn(..) => {
				let (params, ret) = self.signature(t)?;
				if params.iter().any(|p| matches!(p, CTy::Va(_))) {
					return Err("a function pointer or callback cannot be variadic".into());
				}
				CTy::Callback(Box::new(Sig { params, ret }))
			}
			Type::Product(a, b) => {
				// `a * b * c` is one struct of three fields; a parenthesised pair on the left
				// is a nested struct
				let mut fields = vec![self.field(&a.item, depth)?];
				match self.value(&b.item, depth + 1)? {
					CTy::Struct(rest) => fields.extend(rest),
					CTy::Str | CTy::Unit | CTy::Callback(_) => {
						return Err(
							"a struct field cannot be a `String`, `Unit` or a function".into()
						);
					}
					last => fields.push(last),
				}
				CTy::Struct(fields)
			}
			Type::App(f, a) => match (&f.item, &a.item) {
				(Type::Var(l), Type::Char) if l == "List" => CTy::Str,
				(Type::Var(h), _)
					if h == "FunPtr"
						&& self
							.types
							.get(h)
							.is_some_and(|d| is_address_decl(d, FUN_CTOR)) =>
				{
					// a type variable, as in `release`: any function pointer
					if matches!(&a.item, Type::Var(v) if !self.types.contains_key(v)) {
						return Ok(CTy::Fun(Box::new(Sig {
							params: Vec::new(),
							ret: CTy::Unit,
						})));
					}
					match self.value(&a.item, depth + 1)? {
						CTy::Callback(sig) => CTy::Fun(sig),
						_ => {
							return Err(
								"`FunPtr` takes a function type, `FunPtr (a -> IO b)`".into()
							);
						}
					}
				}
				(Type::Var(h), _)
					if h == "Ptr"
						&& self
							.types
							.get(h)
							.is_some_and(|d| is_address_decl(d, PTR_CTOR)) =>
				{
					// what cannot be read or written is still a fine thing to point to
					let pointee = match self.value(&a.item, depth + 1) {
						Ok(CTy::Str | CTy::Unit | CTy::Callback(_)) | Err(_) => None,
						Ok(c) => Some(Box::new(c)),
					};
					CTy::Ptr(pointee)
				}
				(Type::Var(h), _) if h == "IO" => {
					return Err("`IO` is only allowed as the final result".into());
				}
				_ => return Err("a parameterized type has no C equivalent".into()),
			},
			Type::Var(n) => {
				let Some(d) = self.types.get(n) else {
					return Err(format!("`{n}` has no C equivalent"));
				};
				if d.params != 0 {
					return Err(format!("the parameterized type `{n}` has no C equivalent"));
				}
				let short = n.rsplit(':').next().unwrap_or(n);
				if let Some(c) = builtin(short, &d.body) {
					return Ok(c);
				}
				if short == "String" {
					return Ok(CTy::Str);
				}
				if d.opaque {
					return Err(format!(
						"`{n}` is an `extern type`, which only exists behind a pointer: use `Ptr {n}`"
					));
				}
				let mut ctors = Vec::new();
				if !matches!(&d.body, Type::Sum(..)) || !nullary_ctors(&d.body, &mut ctors) {
					return Err(format!(
						"`{n}` has no C equivalent: only types whose constructors take no arguments can be passed (as an integer)"
					));
				}
				CTy::Enum {
					is_bool: short == "Bool" && ctors == ["False", "True"],
					ctors,
					tags: Vec::new(),
				}
			}
			_ => return Err("this type has no C equivalent".into()),
		})
	}

	fn field(&self, t: &Type, depth: usize) -> Result<CTy, String> {
		match self.value(t, depth + 1)? {
			CTy::Str | CTy::Unit | CTy::Callback(_) => {
				Err("a struct field cannot be a `String`, `Unit` or a function".into())
			}
			c => Ok(c),
		}
	}

	/// The constructors of a type for the variadic tail `List a`: every one carries one C value.
	fn variadic_alts(&self, t: &Type) -> Result<Vec<VaAlt>, String> {
		let Type::Var(n) = t else {
			return Err(variadic_hint());
		};
		let Some(d) = self.types.get(n).filter(|d| d.params == 0 && !d.opaque) else {
			return Err(variadic_hint());
		};
		let mut alts = Vec::new();
		let mut stack: Vec<&Type> = vec![&d.body];
		// `A + B + C` nests to the right, but be liberal
		let mut flat = Vec::new();
		while let Some(t) = stack.pop() {
			match t {
				Type::Sum(a, b) => {
					stack.push(&b.item);
					stack.push(&a.item);
				}
				other => flat.push(other),
			}
		}
		for alt in flat {
			let Type::App(c, p) = alt else {
				return Err(variadic_hint());
			};
			let Type::Var(ctor) = &c.item else {
				return Err(variadic_hint());
			};
			let ty = match self.expand(&p.item) {
				// `%c` takes the code point
				Type::Char => CTy::Int {
					bits: 32,
					signed: true,
				},
				other => self.value(other, 0).map_err(|m| format!("`{ctor}`: {m}"))?,
			};
			match ty {
				CTy::Struct(_) | CTy::Unit | CTy::Callback(_) | CTy::Va(_) => {
					return Err(format!(
						"`{ctor}` cannot be a variadic argument: pass integers, floats, enums, strings and pointers"
					));
				}
				_ => {}
			}
			alts.push(VaAlt {
				ctor: ctor.clone(),
				ty,
			});
		}
		if alts.is_empty() {
			return Err(variadic_hint());
		}
		Ok(alts)
	}

	/// `p0 -> p1 -> ... -> IO r`
	fn signature(&self, t: &Type) -> Result<(Vec<CTy>, CTy), String> {
		let mut t = self.expand(t);
		let mut params = Vec::new();
		while let Type::Fn(a, b) = t {
			if params.len() >= 64 {
				return Err("too many parameters".into());
			}
			let variadic = match self.expand(&a.item) {
				Type::App(l, x)
					if matches!(&l.item, Type::Var(n) if n == "List")
						&& !matches!(self.expand(&x.item), Type::Char) =>
				{
					Some(&x.item)
				}
				_ => None,
			};
			if let Some(x) = variadic {
				if params.is_empty() {
					return Err(
						"a variadic function needs at least one fixed parameter before the list"
							.into(),
					);
				}
				if matches!(self.expand(&b.item), Type::Fn(..)) {
					return Err("the variadic list must be the last parameter".into());
				}
				params.push(CTy::Va(self.variadic_alts(x)?));
				t = self.expand(&b.item);
				break;
			}
			match self.value(&a.item, 0)? {
				CTy::Unit => {
					return Err(
						"a C function without parameters is declared as just `IO t`, with no `Unit ->`"
							.into(),
					);
				}
				c => params.push(c),
			}
			t = self.expand(&b.item);
		}
		match t {
			Type::App(h, r) if matches!(&h.item, Type::Var(n) if n == "IO") => {
				Ok((params, self.value(&r.item, 0)?))
			}
			_ => Err("a foreign function must return `IO t`: C code may have side effects".into()),
		}
	}
}

fn variadic_hint() -> String {
	"the variadic arguments are a `List a` where `a` is a type of constructors that each carry one C value, \
like `type Arg = I Int32 + F Float64 + S String`"
		.into()
}

fn is_c_identifier(s: &str) -> bool {
	s.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
		&& s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn is_library_name(s: &str) -> bool {
	!s.is_empty()
		&& !s.starts_with('-')
		&& s.chars()
			.all(|c| c.is_ascii_alphanumeric() || "_-.+:".contains(c))
}

fn foreign_bindings<'a>(
	items: &'a [Spanned<TopLevel>],
	module: &'a str,
	out: &mut Vec<(&'a str, &'a Binding, Span)>,
) {
	for it in items {
		match &it.item {
			TopLevel::Module(name, body) => foreign_bindings(body, &name.item, out),
			TopLevel::Binding(b) if b.foreign.is_some() => out.push((module, b, it.span)),
			_ => {}
		}
	}
}

/// Every foreign declaration of the program, with its C signature.
pub fn collect(program: &Program) -> Result<Vec<Foreign>, Vec<Diagnostic>> {
	let mut r = Resolver {
		types: HashMap::new(),
	};
	r.collect_types(&program.0, "");
	let mut decls = Vec::new();
	foreign_bindings(&program.0, "", &mut decls);

	let mut out = Vec::new();
	let mut errors = Vec::new();
	for (module, b, span) in decls {
		let Some(link) = &b.foreign else { continue };
		let name = &b.name.item;
		let mut error = |msg: String, at: Span| {
			errors.push(Diagnostic::error(
				format!("foreign declaration `{name}`: {msg}"),
				Some(at),
			));
		};
		if !is_c_identifier(&link.symbol.item) {
			error(
				format!("\"{}\" is not a C symbol name", link.symbol.item),
				link.symbol.span,
			);
		}
		if !is_library_name(&link.lib.item) {
			error(
				format!(
					"\"{}\" is not a library name (use --lib-path or --link-arg for paths and flags)",
					link.lib.item
				),
				link.lib.span,
			);
		}
		if b.constraints.iter().any(|c| {
			!c.item.class_names.is_empty()
				|| matches!(&c.item.kind, Some(k) if !matches!(k, KindAst::Type))
		}) {
			error(
				"type parameters can only have kind `Type`, and may only appear as `Ptr a`"
					.into(),
				span,
			);
			continue;
		}
		let full_name = format!(
			"{}:{}",
			if module.is_empty() { "Prelude" } else { module },
			name
		);
		// no arrow and no `IO`: the address of a variable or a function
		let is_global = match r.expand(&b.typ.item) {
			Type::Fn(..) => false,
			Type::App(h, _) => !matches!(&h.item, Type::Var(n) if n == "IO"),
			_ => true,
		};
		if is_global {
			match r.value(&b.typ.item, 0) {
				Ok(ret @ (CTy::Ptr(_) | CTy::Fun(_))) if link.lib.item != MEMORY_LIB => {
					out.push(Foreign {
						name: full_name,
						lib: link.lib.item.clone(),
						symbol: link.symbol.item.clone(),
						params: Vec::new(),
						ret,
						global: true,
					})
				}
				Ok(_) | Err(_) if link.lib.item == MEMORY_LIB => error(
					format!("the memory operations are {MEMORY_OPS}"),
					b.typ.span,
				),
				Ok(_) => error(
					"a foreign value must be a `Ptr t` or a `FunPtr t`, the address of a C variable \
					 or function; a C function is declared as `... -> IO t`"
						.into(),
					b.typ.span,
				),
				Err(m) => error(m, b.typ.span),
			}
			continue;
		}
		match r.signature(&b.typ.item) {
			Ok((params, ret))
				if link.lib.item == MEMORY_LIB
					&& !is_memory_op(&link.symbol.item, &params, &ret) =>
			{
				error(
					format!("the memory operations are {MEMORY_OPS}, where `t` has a C type"),
					b.typ.span,
				)
			}
			Ok((params, ret)) => {
				match check_foreign(&link.lib.item, &link.symbol.item, &params, &ret) {
					Ok(()) => out.push(Foreign {
						name: full_name,
						lib: link.lib.item.clone(),
						symbol: link.symbol.item.clone(),
						params,
						ret,
						global: false,
					}),
					Err(m) => error(m, b.typ.span),
				}
			}
			Err(m) => error(m, b.typ.span),
		}
	}
	if out.len() > u16::MAX as usize {
		errors.push(Diagnostic::error("too many foreign declarations", None));
	}
	if errors.is_empty() {
		Ok(out)
	} else {
		Err(errors)
	}
}

/// Is this one of [`MEMORY_OPS`], at a usable type?
fn is_memory_op(symbol: &str, params: &[CTy], ret: &CTy) -> bool {
	let int = CTy::Int {
		bits: 32,
		signed: true,
	};
	match (symbol, params) {
		("load", [CTy::Ptr(Some(t))]) => **t == *ret,
		("store", [CTy::Ptr(Some(t)), v]) => **t == *v && *ret == CTy::Unit,
		("alloc", [n]) => *n == int && matches!(ret, CTy::Ptr(Some(_))),
		("offset", [p @ CTy::Ptr(Some(_)), n]) => *n == int && p == ret,
		("string", [CTy::Ptr(_)]) => *ret == CTy::Str,
		("cstring", [CTy::Str]) => matches!(ret, CTy::Ptr(_)),
		("call", [CTy::Fun(sig), rest @ ..]) => sig.params == rest && sig.ret == *ret,
		("callback", [CTy::Callback(sig)]) => matches!(ret, CTy::Fun(r) if r == sig),
		("release", [CTy::Fun(_)]) => *ret == CTy::Unit,
		_ => false,
	}
}

/// Rules that depend on more than one parameter.
fn check_foreign(lib: &str, symbol: &str, params: &[CTy], ret: &CTy) -> Result<(), String> {
	let is_callback = lib == MEMORY_LIB && symbol == "callback";
	for p in params {
		match p {
			CTy::Callback(sig) if is_callback => callback_ok(sig)?,
			CTy::Callback(_) => {
				return Err(
					"an Iota function cannot be passed to C directly: make a function pointer \
					 with `callback` (see std/ffi.iota) and pass that, as a `FunPtr`"
						.into(),
				);
			}
			_ => {}
		}
	}
	if matches!(ret, CTy::Callback(_) | CTy::Va(_)) {
		return Err("a function cannot be a result: use `FunPtr`".into());
	}
	Ok(())
}

/// What a trampoline can take from C and give back.
fn callback_ok(sig: &Sig) -> Result<(), String> {
	for p in &sig.params {
		match p {
			CTy::Str => {
				return Err(
					"a callback cannot take a `String`: take a `Ptr Int8` and read it with `FFI:from_cstring`"
						.into(),
				);
			}
			CTy::Callback(_) | CTy::Va(_) => {
				return Err("a callback cannot take a function".into());
			}
			_ => {}
		}
	}
	match sig.ret {
		CTy::Unit | CTy::Int { .. } | CTy::F32 | CTy::F64 | CTy::Enum { .. } => Ok(()),
		_ => Err(
			"a callback can return `Unit`, an integer of at most 32 bits, a float, a `Bool` or an enum"
				.into(),
		),
	}
}

// ---- the C wrappers ----------------------------------------------------------------------

/// The libraries the used declarations need, in first-use order. `c` and `m` are always linked.
pub fn libraries(used: &[Option<Foreign>]) -> Vec<&str> {
	let mut libs: Vec<&str> = Vec::new();
	for f in used.iter().flatten() {
		let l = f.lib.as_str();
		if l != "c" && l != "m" && l != MEMORY_LIB && !libs.contains(&l) {
			libs.push(l);
		}
	}
	libs
}

/// The name of the wrapper for declaration `i`.
pub fn wrapper_name(i: usize) -> String {
	format!("iota_ffi_{i}")
}

struct Wrapper {
	/// struct typedefs
	types: String,
	/// definitions the wrapper needs before it: trampolines, the variadic dispatcher
	items: String,
	/// statements before and after the call
	pre: String,
	post: String,
	params: Vec<String>,
	next: usize,
	structs: usize,
	slot: usize,
	/// numbers the helper functions of one wrapper
	uniq: usize,
}

impl Wrapper {
	fn param(&mut self, c: &str) -> String {
		let p = format!("a{}", self.next);
		self.next += 1;
		self.params.push(format!("{c} {p}"));
		p
	}

	/// The C spelling of `t`, declaring struct types as needed.
	fn ctype(&mut self, i: usize, t: &CTy) -> String {
		match t {
			CTy::Int { bits, signed } => {
				format!("{}int{}_t", if *signed { "" } else { "u" }, bits)
			}
			CTy::Int64 { signed } => format!("{}int64_t", if *signed { "" } else { "u" }),
			CTy::F32 => "float".into(),
			CTy::F64 => "double".into(),
			CTy::Enum { is_bool: true, .. } => "bool".into(),
			CTy::Enum { .. } => "int32_t".into(),
			CTy::Str => "const char *".into(),
			CTy::Unit => "void".into(),
			CTy::Ptr(_) | CTy::Fun(_) | CTy::Callback(_) => "void *".into(),
			CTy::Va(_) => "int32_t".into(),
			CTy::Struct(fields) => {
				let fields: Vec<String> = fields
					.iter()
					.enumerate()
					.map(|(k, f)| format!("{} f{k};", self.ctype(i, f)))
					.collect();
				let name = format!("iota_s{i}_{}", self.structs);
				self.structs += 1;
				let _ = writeln!(
					self.types,
					"typedef struct {{ {} }} {name};",
					fields.join(" ")
				);
				name
			}
		}
	}

	/// Take the wrapper parameters for one argument; returns the C expression (for a struct,
	/// the initializer) to pass on.
	fn argument(&mut self, i: usize, t: &CTy) -> String {
		match t {
			CTy::Int { .. } => {
				let ty = self.ctype(i, t);
				format!("({ty}){}", self.param("int32_t"))
			}
			CTy::Int64 { .. } => {
				let ty = self.ctype(i, t);
				let hi = self.param("int32_t");
				let lo = self.param("int32_t");
				format!("({ty})(((uint64_t)(uint32_t){hi} << 32) | (uint32_t){lo})")
			}
			CTy::Ptr(_) | CTy::Fun(_) => {
				let hi = self.param("int32_t");
				let lo = self.param("int32_t");
				format!("(void *)(uintptr_t)(((uint64_t)(uint32_t){hi} << 32) | (uint32_t){lo})")
			}
			// the closure; its reference now belongs to the callback pool
			CTy::Callback(_) => self.param("void *"),
			// a token that says the arguments are in the frame
			CTy::Va(_) => {
				self.param("int32_t");
				"0".into()
			}
			CTy::F32 => format!("(float){}", self.param("double")),
			CTy::F64 => self.param("double"),
			CTy::Enum { tags, is_bool, .. } => {
				let a = self.param("int32_t");
				// run time tag -> position in the declaration
				let mut index = vec![0; tags.len()];
				for (decl, tag) in tags.iter().enumerate() {
					index[*tag] = decl;
				}
				let table: Vec<String> = index.iter().map(usize::to_string).collect();
				let _ = writeln!(
					self.pre,
					"\tstatic const int32_t m_{a}[] = {{ {} }};",
					table.join(", ")
				);
				if *is_bool {
					format!("(m_{a}[{a}] != 0)")
				} else {
					format!("m_{a}[{a}]")
				}
			}
			CTy::Str => {
				let a = self.param("void *");
				let _ = writeln!(self.pre, "\tchar *s_{a} = rt_ffi_cstr({a});");
				let _ = writeln!(self.post, "\trt_ffi_free(s_{a});");
				format!("s_{a}")
			}
			CTy::Struct(fields) => {
				let parts: Vec<String> = fields.iter().map(|f| self.argument(i, f)).collect();
				format!("{{ {} }}", parts.join(", "))
			}
			CTy::Unit => unreachable!("rejected by `collect`"),
		}
	}

	/// What a memory operation does in place of a call.
	fn memory_op(
		&mut self,
		i: usize,
		f: &Foreign,
		args: &[String],
		arg_tys: &[String],
		ret: &str,
	) -> String {
		// the C type of what a pointer parameter or result points to
		let pointee = |w: &mut Self, t: &CTy| match t {
			CTy::Ptr(Some(t)) => w.ctype(i, t),
			_ => unreachable!("checked by `is_memory_op`"),
		};
		match f.symbol.as_str() {
			"load" => format!("*({ret} *)rt_ffi_deref({})", args[0]),
			"store" => format!("*({} *)rt_ffi_deref({}) = {}", arg_tys[1], args[0], args[1]),
			"alloc" => {
				let t = pointee(self, &f.ret);
				format!("rt_ffi_alloc({}, sizeof({t}))", args[0])
			}
			"offset" => {
				let t = pointee(self, &f.ret);
				format!("(void *)(({t} *){} + {})", args[0], args[1])
			}
			"string" => format!("(const char *){}", args[0]),
			"cstring" => {
				// the copy is the result, so it must outlive the call
				self.post.clear();
				args[0].clone()
			}
			"call" => {
				let types = if arg_tys.len() > 1 {
					arg_tys[1..].join(", ")
				} else {
					"void".into()
				};
				format!(
					"(({ret} (*)({types}))rt_ffi_deref({}))({})",
					args[0],
					args[1..].join(", ")
				)
			}
			"callback" => format!("iota_cb_new{i}({})", args[0]),
			"release" => format!("iota_cb_release({})", args[0]),
			"va_begin" => "iota_va_begin()".into(),
			"va_push" => match &f.params[1] {
				CTy::F32 | CTy::F64 => format!("iota_va_push_d({})", args[1]),
				CTy::Str => format!("iota_va_push_s({})", args[1]),
				CTy::Ptr(_) | CTy::Fun(_) => {
					format!("iota_va_push_i((int64_t)(intptr_t)({}))", args[1])
				}
				_ => format!("iota_va_push_i((int64_t)({}))", args[1]),
			},
			_ => unreachable!("checked by `is_memory_op`"),
		}
	}

	/// The scalars a trampoline hands to the Iota side for the C value `v`, in order.
	fn leaves(&mut self, i: usize, v: &str, t: &CTy, out: &mut Vec<String>) {
		match t {
			CTy::Struct(fields) => {
				for (k, f) in fields.iter().enumerate() {
					self.leaves(i, &format!("{v}.f{k}"), f, out);
				}
			}
			CTy::Int64 { .. } => {
				out.push(format!("(int32_t)((uint64_t)({v}) >> 32)"));
				out.push(format!("(int32_t)(uint32_t)(uint64_t)({v})"));
			}
			CTy::Ptr(_) | CTy::Fun(_) => {
				out.push(format!("(int32_t)((uint64_t)(uintptr_t)({v}) >> 32)"));
				out.push(format!("(int32_t)(uint32_t)(uint64_t)(uintptr_t)({v})"));
			}
			CTy::F32 | CTy::F64 => out.push(format!("(double)({v})")),
			CTy::Enum { tags, .. } => {
				// declaration position -> run time tag
				let n = self.uniq;
				self.uniq += 1;
				let table: Vec<String> = tags.iter().map(usize::to_string).collect();
				let _ = writeln!(
					self.items,
					"static int32_t iota_en{i}_{n}(int32_t d) {{\n\tstatic const int32_t t[] = {{ {} }};\n\tif ((uint32_t)d >= {}u) rt_fail(\"iota: a callback was given a value that is not a constructor of its type\");\n\treturn t[d];\n}}",
					table.join(", "),
					tags.len()
				);
				out.push(format!("iota_en{i}_{n}((int32_t)({v}))"));
			}
			_ => out.push(format!("(int32_t)({v})")),
		}
	}

	/// The C types of the scalars of `t`, as `leaves` makes them.
	fn leaf_types(t: &CTy, out: &mut Vec<&'static str>) {
		match t {
			CTy::Struct(fields) => fields.iter().for_each(|f| Self::leaf_types(f, out)),
			CTy::Int64 { .. } | CTy::Ptr(_) | CTy::Fun(_) => out.extend(["int32_t", "int32_t"]),
			CTy::F32 | CTy::F64 => out.push("double"),
			_ => out.push("int32_t"),
		}
	}

	/// The trampolines for the `callback` declaration `i`: C functions of the callback's type
	/// that call the Iota closure in their slot through `iota_cb{i}`, which the code generator
	/// writes. A callback of this declaration is one of `CALLBACK_POOL` of them.
	fn callback_pool(&mut self, i: usize, sig: &Sig) {
		let ptys: Vec<String> = sig.params.iter().map(|p| self.ctype(i, p)).collect();
		let rty = self.ctype(i, &sig.ret);
		let mut leaf_tys = Vec::new();
		sig.params
			.iter()
			.for_each(|p| Self::leaf_types(p, &mut leaf_tys));
		let (lret, conv) = match &sig.ret {
			CTy::Unit => ("void", String::new()),
			CTy::F32 | CTy::F64 => ("double", format!("({rty})")),
			CTy::Enum { tags, is_bool, .. } => {
				// run time tag -> declaration position
				let mut index = vec![0; tags.len()];
				for (decl, tag) in tags.iter().enumerate() {
					index[*tag] = decl;
				}
				let table: Vec<String> = index.iter().map(usize::to_string).collect();
				let _ = writeln!(
					self.items,
					"static {rty} iota_er{i}(int32_t tag) {{\n\tstatic const int32_t t[] = {{ {} }};\n\tif ((uint32_t)tag >= {}u) rt_fail(\"iota: a callback returned a value that is not a constructor of its type\");\n\treturn {}t[tag]{};\n}}",
					table.join(", "),
					tags.len(),
					if *is_bool { "(" } else { "" },
					if *is_bool { " != 0)" } else { "" },
				);
				("int32_t", format!("iota_er{i}"))
			}
			_ => ("int32_t", format!("({rty})")),
		};
		let _ = writeln!(
			self.items,
			"extern {lret} iota_cb{i}(void *{});\nstatic void *iota_cbclo{i}[{CALLBACK_POOL}];",
			leaf_tys
				.iter()
				.map(|t| format!(", {t}"))
				.collect::<String>()
		);
		for k in 0..CALLBACK_POOL {
			let params: Vec<String> = ptys
				.iter()
				.enumerate()
				.map(|(j, t)| format!("{t} p{j}"))
				.collect();
			let mut leaves = Vec::new();
			for (j, p) in sig.params.iter().enumerate() {
				self.leaves(i, &format!("p{j}"), p, &mut leaves);
			}
			let args: String = leaves.iter().map(|l| format!(", {l}")).collect();
			let call = format!("iota_cb{i}(c{args})");
			let call = match &sig.ret {
				CTy::Unit => format!("{call};"),
				_ => format!("return {conv}({call});"),
			};
			let _ = writeln!(
				self.items,
				"static {rty} iota_tr{i}_{k}({}) {{\n\tvoid *c = iota_cbclo{i}[{k}];\n\tif (!c) rt_fail(\"iota: a callback was called after it was released\");\n\t{call}\n}}",
				if params.is_empty() {
					"void".to_string()
				} else {
					params.join(", ")
				}
			);
		}
		let table: Vec<String> = (0..CALLBACK_POOL)
			.map(|k| format!("(void *)iota_tr{i}_{k}"))
			.collect();
		let _ = writeln!(
			self.items,
			"static void *const iota_cbtab{i}[{CALLBACK_POOL}] = {{ {} }};\nstatic void *iota_cb_new{i}(void *clo) {{\n\tfor (int k = 0; k < {CALLBACK_POOL}; k++) {{\n\t\tif (!iota_cbclo{i}[k]) {{ iota_cbclo{i}[k] = clo; return iota_cbtab{i}[k]; }}\n\t}}\n\trt_fail(\"iota: too many live callbacks for one declaration ({CALLBACK_POOL}): release the ones that are done\");\n\t__builtin_unreachable();\n}}",
			table.join(", ")
		);
	}

	/// The C expression for the run time tag of the enum value `v`.
	fn tag_of(&mut self, v: &str, tags: &[usize], symbol: &str) -> String {
		let k = self.slot;
		let table: Vec<String> = tags.iter().map(usize::to_string).collect();
		let _ = writeln!(
			self.post,
			"\tstatic const int32_t t{k}[] = {{ {} }};",
			table.join(", ")
		);
		let _ = writeln!(
			self.post,
			"\tif ((uint32_t)({v}) >= {}u) rt_fail(\"iota: {symbol} returned a value that is not a constructor of its result type\");",
			tags.len()
		);
		format!("t{k}[(int32_t)({v})]")
	}

	/// Store the leaves of a compound result into the caller's slots.
	fn store(&mut self, v: &str, t: &CTy, symbol: &str) {
		match t {
			CTy::Struct(fields) => {
				for (k, f) in fields.iter().enumerate() {
					self.store(&format!("{v}.f{k}"), f, symbol);
				}
			}
			CTy::Int64 { .. } | CTy::Ptr(_) | CTy::Fun(_) => {
				let k = self.slot;
				let bits = match t {
					CTy::Ptr(_) | CTy::Fun(_) => format!("(uint64_t)(uintptr_t)({v})"),
					_ => format!("(uint64_t)({v})"),
				};
				let _ = writeln!(
					self.post,
					"\tout[{k}].i = (int32_t)({bits} >> 32);\n\tout[{}].i = (int32_t)(uint32_t){bits};",
					k + 1
				);
				self.slot += 2;
			}
			CTy::F32 | CTy::F64 => {
				let _ = writeln!(self.post, "\tout[{}].f = {v};", self.slot);
				self.slot += 1;
			}
			CTy::Enum { tags, .. } => {
				let tag = self.tag_of(v, tags, symbol);
				let _ = writeln!(self.post, "\tout[{}].i = {tag};", self.slot);
				self.slot += 1;
			}
			_ => {
				let _ = writeln!(self.post, "\tout[{}].i = (int32_t)({v});", self.slot);
				self.slot += 1;
			}
		}
	}
}

/// The call of a variadic function: one call per mix of integer and floating point arguments,
/// so that the compiler places each as the platform's convention says. Every integer travels
/// as a 64-bit one and every float as a `double`, which is what the default argument
/// promotions make of them.
fn va_dispatch(i: usize, ret: &str, fixed: &[String]) -> String {
	let params: Vec<String> = fixed
		.iter()
		.enumerate()
		.map(|(k, t)| format!("{t} b{k}"))
		.collect();
	let names: Vec<String> = (0..fixed.len()).map(|k| format!("b{k}")).collect();
	let mut out = format!(
		"static {ret} iota_va{i}({}) {{\n\tswitch ((iota_va.n << 8) | iota_va.mask) {{\n",
		params.join(", ")
	);
	for n in 0..=VA_MAX {
		for mask in 0..(1usize << n) {
			let mut a = names.clone();
			for k in 0..n {
				a.push(if mask >> k & 1 == 1 {
					format!("iota_va.d[{k}]")
				} else {
					format!("iota_va.i[{k}]")
				});
			}
			let call = format!("iota_c{i}({})", a.join(", "));
			let _ = if ret == "void" {
				writeln!(out, "\tcase {}: {call}; return;", (n << 8) | mask)
			} else {
				writeln!(out, "\tcase {}: return {call};", (n << 8) | mask)
			};
		}
	}
	out.push_str(
		"\t}\n\trt_fail(\"iota: corrupt variadic argument frame\");\n\t__builtin_unreachable();\n}\n",
	);
	out
}

fn wrapper(i: usize, f: &Foreign) -> String {
	let mut w = Wrapper {
		types: String::new(),
		items: String::new(),
		pre: String::new(),
		post: String::new(),
		params: Vec::new(),
		next: 0,
		structs: 0,
		slot: 0,
		uniq: 0,
	};
	let mut args = Vec::new();
	let mut arg_tys = Vec::new();
	for p in &f.params {
		let ty = w.ctype(i, p);
		let expr = w.argument(i, p);
		args.push(match p {
			CTy::Struct(_) => format!("({ty}){expr}"),
			_ => expr,
		});
		arg_tys.push(ty);
	}
	let variadic = matches!(f.params.last(), Some(CTy::Va(_)));
	if variadic {
		// the token is not passed to C
		args.pop();
		arg_tys.pop();
	}
	let ret = w.ctype(i, &f.ret);
	let callback = f.is_memory_op() && f.symbol == "callback";
	if callback {
		if let CTy::Callback(sig) = &f.params[0] {
			w.callback_pool(i, sig);
		}
	}
	let call = if f.global {
		format!("(void *)&iota_cg{i}")
	} else if f.is_memory_op() {
		w.memory_op(i, f, &args, &arg_tys, &ret)
	} else if variadic {
		w.items.push_str(&va_dispatch(i, &ret, &arg_tys));
		let _ = writeln!(w.post, "\tiota_va_end();");
		format!("iota_va{i}({})", args.join(", "))
	} else {
		format!("iota_c{i}({})", args.join(", "))
	};
	let mut tail = String::new();
	let wret = match &f.ret {
		CTy::Unit => {
			let _ = writeln!(w.pre, "\t{call};");
			"void"
		}
		CTy::Str => {
			// copy before the argument strings are freed: the result may point into one
			let _ = writeln!(w.pre, "\tuint32_t *r = rt_ffi_string({call}, len);");
			w.params.push("uint64_t *len".into());
			tail = "\treturn r;\n".into();
			"uint32_t *"
		}
		CTy::Struct(_) | CTy::Int64 { .. } | CTy::Ptr(_) | CTy::Fun(_) => {
			let _ = writeln!(w.pre, "\t{ret} r = {call};");
			w.params.push("iota_slot *out".into());
			let t = f.ret.clone();
			w.store("r", &t, &f.symbol);
			"void"
		}
		CTy::F32 | CTy::F64 => {
			let _ = writeln!(w.pre, "\tdouble r = {call};");
			tail = "\treturn r;\n".into();
			"double"
		}
		CTy::Callback(_) | CTy::Va(_) => unreachable!("rejected by `collect`"),
		CTy::Int { .. } => {
			let _ = writeln!(w.pre, "\tint32_t r = (int32_t){call};");
			tail = "\treturn r;\n".into();
			"int32_t"
		}
		CTy::Enum { tags, .. } => {
			let _ = writeln!(w.pre, "\t{ret} r = {call};");
			let tag = w.tag_of("r", tags, &f.symbol);
			tail = format!("\treturn {tag};\n");
			"int32_t"
		}
	};
	let list = |v: &[String]| {
		if v.is_empty() {
			"void".to_string()
		} else {
			v.join(", ")
		}
	};
	// the asm label binds the declaration to the symbol without using its name in C, so it
	// cannot clash with a header, a builtin or another declaration of the same function
	let declaration = if f.is_memory_op() {
		String::new()
	} else if f.global {
		match f.ret {
			CTy::Fun(_) => format!(
				"extern void iota_cg{i}(void) __asm__(IOTA_SYMBOL(\"{}\"));\n",
				f.symbol
			),
			_ => format!(
				"extern char iota_cg{i}[] __asm__(IOTA_SYMBOL(\"{}\"));\n",
				f.symbol
			),
		}
	} else if variadic {
		format!(
			"extern {ret} iota_c{i}({}, ...) __asm__(IOTA_SYMBOL(\"{}\"));\n",
			arg_tys.join(", "),
			f.symbol
		)
	} else {
		format!(
			"extern {ret} iota_c{i}({}) __asm__(IOTA_SYMBOL(\"{}\"));\n",
			list(&arg_tys),
			f.symbol
		)
	};
	format!(
		"/* {} */\n{}{declaration}{}{wret} {}({}) {{\n{}{}{tail}}}\n\n",
		f.name,
		w.types,
		w.items,
		wrapper_name(i),
		list(&w.params),
		w.pre,
		w.post,
	)
}

/// The C source of the wrappers for the declarations that are used, or `None` if there are
/// none.
pub fn shim(used: &[Option<Foreign>]) -> Option<String> {
	if used.iter().all(Option::is_none) {
		return None;
	}
	let mut out = String::from(
		"/* generated by iota: wrappers for `extern` declarations */\n\
		 #include <stdbool.h>\n\
		 #include <stdint.h>\n\
		 #include <stdlib.h>\n\
		 #include <string.h>\n\n\
		 #define IOTA_STR2(x) #x\n\
		 #define IOTA_STR(x) IOTA_STR2(x)\n\
		 #define IOTA_SYMBOL(s) IOTA_STR(__USER_LABEL_PREFIX__) s\n\n\
		 typedef union { int64_t i; double f; } iota_slot;\n\
		 char *rt_ffi_cstr(void *);\n\
		 void rt_ffi_free(char *);\n\
		 uint32_t *rt_ffi_string(const char *, uint64_t *);\n\
		 void *rt_ffi_alloc(int32_t, uint64_t);\n\
		 void *rt_ffi_deref(void *);\n\
		 void rt_fail(const char *);\n\
		 void iota_ffi_drop_clo(void *);\n\n",
	);
	out.push_str(&format!(
		"/* the arguments of the variadic call being made: `mask` has a bit for each double */\n\
		 static struct {{ int n; unsigned mask; int64_t i[{VA_MAX}]; double d[{VA_MAX}]; char *s[{VA_MAX}]; int ns; }} iota_va;\n\
		 static void iota_va_end(void) {{\n\tfor (int k = 0; k < iota_va.ns; k++) free(iota_va.s[k]);\n\tiota_va.ns = 0;\n}}\n\
		 static int32_t iota_va_begin(void) {{\n\tiota_va_end();\n\tiota_va.n = 0;\n\tiota_va.mask = 0;\n\treturn 0;\n}}\n\
		 static int32_t iota_va_slot(void) {{\n\tif (iota_va.n >= {VA_MAX}) rt_fail(\"iota: a variadic call takes at most {VA_MAX} arguments\");\n\treturn iota_va.n++;\n}}\n\
		 static int32_t iota_va_push_i(int64_t v) {{\n\tint32_t k = iota_va_slot();\n\tiota_va.i[k] = v;\n\treturn k;\n}}\n\
		 static int32_t iota_va_push_d(double v) {{\n\tint32_t k = iota_va_slot();\n\tiota_va.d[k] = v;\n\tiota_va.mask |= 1u << k;\n\treturn k;\n}}\n\
		 static int32_t iota_va_push_s(const char *v) {{\n\tchar *copy = strdup(v);\n\tif (!copy) rt_fail(\"iota: out of memory\");\n\tiota_va.s[iota_va.ns++] = copy;\n\treturn iota_va_push_i((int64_t)(intptr_t)copy);\n}}\n\n"
	));
	out.push_str("static void iota_cb_release(void *p);\n\n");
	for (i, f) in used.iter().enumerate() {
		if let Some(f) = f {
			out.push_str(&wrapper(i, f));
		}
	}
	// a callback is released by address, whichever declaration made it
	out.push_str("static void iota_cb_release(void *p) {\n\tif (!p) return;\n");
	for (i, f) in used.iter().enumerate() {
		if f.as_ref()
			.is_some_and(|f| f.is_memory_op() && f.symbol == "callback")
		{
			let _ = writeln!(
				out,
				"\tfor (int k = 0; k < {CALLBACK_POOL}; k++) {{\n\t\tif (iota_cbtab{i}[k] == p && iota_cbclo{i}[k]) {{ void *c = iota_cbclo{i}[k]; iota_cbclo{i}[k] = 0; iota_ffi_drop_clo(c); return; }}\n\t}}"
			);
		}
	}
	out.push_str(
		"\trt_fail(\"iota: release was given a pointer that is not a live callback\");\n}\n",
	);
	Some(out)
}
