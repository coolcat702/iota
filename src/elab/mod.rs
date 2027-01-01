#![allow(dead_code)]
//! The elaborator (surface AST to kernel terms)
//!
//! It is bidirectional over the mixed AST: types and terms share one set of rules. It is
//! *untrusted*: everything it emits is re-checked by the kernel (`crate::dtt`), which is what
//! decides whether a program is well typed.
//!
//! * `termutil`  shifting, substitution, universe-level maps over kernel terms
//! * `unify`     Miller pattern unification with pruning
//! * `expr`      names, implicit arguments, lambdas, applications, products, literals
//! * `defs`      definitions, `type` declarations (data vs alias), module items, and the
//!               finishing pass that solves universe levels and re-checks in the kernel

pub mod classes;
pub mod defs;
pub mod expr;
pub mod matching;
pub mod termutil;
pub mod trace;
pub mod unify;

#[cfg(test)]
mod tests;

use crate::diag::Diagnostic;
use crate::dtt::check::Ctx;
use crate::dtt::level::Level;
use crate::dtt::nbe::{Head, V, Value};
use crate::dtt::term::{Name, Prim, T, Term};
use crate::dtt::{Kernel, KernelError, MetaEntry};
use crate::parser::Span;
use std::collections::HashMap;
use std::rc::Rc;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ErrKind {
	General,
	/// a metavariable would occur in its own solution
	Occurs,
	/// a variable outside the metavariable's scope
	Scope,
}

#[derive(Clone, Debug)]
pub struct ElabError {
	pub msg: String,
	pub span: Option<Span>,
	pub help: Option<String>,
	pub kind: ErrKind,
	/// a goal that failed on a type variable of the definition being elaborated: the
	/// definition needs this constraint (variable, class), which is inferred by elaborating
	/// it again with the constraint in its header
	pub needs: Vec<(String, Name)>,
	/// an unannotated definition whose type has this many unsolved type metavariables: it is
	/// elaborated again with that many implicit type parameters, which they become
	pub generalize: Option<usize>,
}

pub type ER<X> = Result<X, ElabError>;

impl ElabError {
	pub fn new(msg: impl Into<String>) -> ElabError {
		ElabError {
			msg: msg.into(),
			span: None,
			help: None,
			kind: ErrKind::General,
			needs: Vec::new(),
			generalize: None,
		}
	}
	pub fn at(mut self, span: Span) -> ElabError {
		if self.span.is_none() {
			self.span = Some(span);
		}
		self
	}
	pub fn help(mut self, h: impl Into<String>) -> ElabError {
		self.help = Some(h.into());
		self
	}
	pub fn kind(mut self, k: ErrKind) -> ElabError {
		self.kind = k;
		self
	}
	pub fn to_diagnostic(&self) -> Diagnostic {
		let mut d = Diagnostic::error(self.msg.clone(), self.span);
		if let Some(h) = &self.help {
			d = d.with_help(h.clone());
		}
		d
	}
}

impl From<KernelError> for ElabError {
	fn from(e: KernelError) -> ElabError {
		ElabError::new(e.0)
	}
}

pub fn eerr<X>(span: Span, msg: impl Into<String>) -> ER<X> {
	Err(ElabError::new(msg).at(span))
}

/// Whether an argument of a global is written at a use. Implicit arguments are inserted as
/// metavariables at every reference, from a per-global list of binder kinds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Binder {
	Implicit,
	Explicit,
	/// a dictionary: the argument is found by instance resolution, not written
	Instance,
}

#[derive(Clone)]
pub enum GEntry {
	Def {
		kname: Name,
		binders: Vec<Binder>,
	},
	Data {
		kname: Name,
	},
	Ctor {
		data: Name,
		idx: usize,
		binders: Vec<Binder>,
	},
	Prim(Prim),
	/// a type class: a record type (its dictionary), see `classes`
	Class {
		kname: Name,
	},
	/// a family being declared: its signature, until the kernel has it
	Pending {
		kname: Name,
		sig: V,
	},
}

/// a constraint that could not be decided yet (a non-pattern flexible term)
#[derive(Clone)]
pub struct Postponed {
	pub depth: usize,
	pub a: V,
	pub b: V,
}

/// one method of a class
#[derive(Clone)]
pub struct MethodInfo {
	pub name: String,
	/// the selector global
	pub selector: Name,
	/// the method's type, in the context of the class parameters (levels are the class's)
	pub field: T,
	/// how many binders of its own the method has
	pub own: usize,
}

/// a superclass of a class: its dictionary is one more field of the class's record
#[derive(Clone)]
pub struct SuperInfo {
	/// the superclass's record type
	pub class: Name,
	/// the selector global: the class's dictionary -> the superclass's dictionary
	pub selector: Name,
	/// the position of the field in the record (the methods come first, then the superclasses)
	pub field: usize,
}

#[derive(Clone)]
pub struct ClassInfo {
	pub kname: Name,
	pub nparams: usize,
	pub methods: Vec<MethodInfo>,
	pub supers: Vec<SuperInfo>,
}

/// A dictionary that has to be found: `meta` stands for it, and `ty` is `C args`. Goals are
/// solved after the types are known, and postponed while the type has unknowns.
#[derive(Clone)]
pub struct Goal {
	pub meta: usize,
	pub ty: V,
	pub cx: Ctx,
	pub span: Option<Span>,
	pub solved: bool,
}

/// the instance being defined: a goal for its own type is solved by the dictionary itself
#[derive(Clone)]
pub struct CurInst {
	pub class: Name,
	pub key: Name,
	pub args: Vec<V>,
	/// binders of the instance (variables and dictionaries): levels `0..ninst`
	pub ninst: usize,
}

pub struct Elab {
	pub k: Kernel,
	pub globals: HashMap<String, GEntry>,
	pub errors: Vec<ElabError>,
	/// metavariables solved, in order, so a speculative step can be undone
	pub trail: Vec<usize>,
	pub postponed: Vec<Postponed>,
	pub next_level: u32,
	/// the module being elaborated: bare names are looked up here first
	pub module: String,
	/// where each metavariable came from
	pub meta_spans: Vec<Option<Span>>,
	pub solving_final: bool,
	/// `import Target as local` inside module `M`: `M:local` -> `Target`
	pub import_aliases: std::collections::HashMap<String, String>,
	/// metavariables standing for an implicit type argument: one left unsolved (a type
	/// that nothing constrains, like the result of a function that never returns) is `Unit`
	pub type_metas: std::collections::HashSet<usize>,
	/// the declared type of an implicit argument's metavariable, when it was inserted at a
	/// reference to a definition: the arity narrowing reads the length index off it (`Vec ?n Type`)
	pub meta_decl: std::collections::HashMap<usize, (V, usize)>,
	pub cur_span: Option<Span>,
	/// pattern variables visible to a right-hand side: name -> context level
	pub aliases: Vec<(String, usize)>,
	/// definitions being elaborated, as variables: (context level, binder kinds), so a
	/// recursive reference inserts implicit arguments like any other reference
	pub self_refs: Vec<(usize, Vec<Binder>)>,
	/// per definition key: how many type parameters to add to an unannotated definition
	pub generalize: HashMap<String, usize>,
	pub classes: HashMap<Name, ClassInfo>,
	/// the dictionary globals of each class, in declaration order (first match wins)
	pub instances: HashMap<Name, Vec<Name>>,
	pub goals: Vec<Goal>,
	pub cur_inst: Option<CurInst>,
	/// when set, universe levels left free in a signature default to 0 instead of becoming
	/// level parameters (extern methods are axioms and must be level-monomorphic)
	pub mono_levels: bool,
	/// `&` definitions in scope: name as written -> the global it was lifted to
	pub local_defs: Vec<(String, String)>,
	/// definitions whose `&` definitions are being elaborated together with them, as one group of
	/// mutually recursive definitions (so the definition itself must not elaborate them again)
	pub clause_families: std::collections::HashSet<String>,
	/// how many groups of mutually recursive definitions are being elaborated (nested)
	pub group_depth: usize,
	/// the definitions the current item registered, so a failed or retried item can drop them
	pub created: Vec<String>,
	/// every definition that elaborated, kept for the totality pass
	pub all_created: Vec<String>,
	/// whether constructor `(data, index)` has an explicit field (and so a sub-pattern)
	pub ctor_fields: HashMap<(Name, usize), bool>,
	/// `-e` / `--elaborate-debug`: progress output (see `trace.rs`); `None` costs nothing
	pub trace: Option<trace::Trace>,
	/// do not format the two values in a failure (for a speculative unification whose
	/// error is discarded)
	pub quiet_unify: bool,
}

impl Elab {
	pub fn new() -> Elab {
		let mut e = Elab {
			k: Kernel::new(),
			globals: HashMap::new(),
			errors: Vec::new(),
			trail: Vec::new(),
			postponed: Vec::new(),
			next_level: 0,
			module: String::new(),
			meta_spans: Vec::new(),
			cur_span: None,
			aliases: Vec::new(),
			self_refs: Vec::new(),
			generalize: HashMap::new(),
			classes: HashMap::new(),
			instances: HashMap::new(),
			goals: Vec::new(),
			cur_inst: None,
			mono_levels: false,
			local_defs: Vec::new(),
			type_metas: Default::default(),
			meta_decl: Default::default(),
			solving_final: false,
			import_aliases: Default::default(),
			clause_families: Default::default(),
			group_depth: 0,
			created: Vec::new(),
			all_created: Vec::new(),
			ctor_fields: HashMap::new(),
			trace: None,
			quiet_unify: false,
		};
		e.install_builtins();
		e
	}

	/// turn on `--elaborate-debug` output; `sources` are the loaded files, by `Span::source_id`
	pub fn enable_trace(&mut self, sources: impl IntoIterator<Item = (String, String)>) {
		let mut t = trace::Trace::new();
		t.set_sources(sources);
		self.trace = Some(t);
	}

	/// one trace line; the message is only built when tracing
	pub fn tlog(&self, msg: impl FnOnce() -> String) {
		if let Some(t) = &self.trace {
			t.line(msg());
		}
	}

	/// what the watchdog should say the innermost item is doing
	pub fn tnote(&self, msg: impl FnOnce() -> String) {
		if let Some(t) = &self.trace {
			t.note(msg());
		}
	}

	fn install_builtins(&mut self) {
		let g = &mut self.globals;
		for (n, k) in [
			("Nat", "Nat"),
			("Bool", "Bool"),
			("Unit", "Unit"),
			("Void", "Void"),
			("Equal", "Equal"),
			("Sum", "Sum"),
		] {
			g.insert(n.to_string(), GEntry::Data { kname: k.into() });
		}
		for n in ["Int", "Float", "Char", "IO"] {
			g.insert(
				n.to_string(),
				GEntry::Def {
					kname: n.into(),
					binders: vec![],
				},
			);
		}
		let ctor = |data: &str, idx: usize, binders: Vec<Binder>| GEntry::Ctor {
			data: data.into(),
			idx,
			binders,
		};
		use Binder::{Explicit as X, Implicit as I};
		g.insert("Nat:Zero".into(), ctor("Nat", 0, vec![]));
		g.insert("Nat:Succ".into(), ctor("Nat", 1, vec![X]));
		g.insert("Bool:False".into(), ctor("Bool", 0, vec![]));
		g.insert("Bool:True".into(), ctor("Bool", 1, vec![]));
		g.insert("Unit:Unit".into(), ctor("Unit", 0, vec![]));
		g.insert("Equal:Refl".into(), ctor("Equal", 0, vec![I, I]));
		g.insert("Sum:Left".into(), ctor("Sum", 0, vec![I, I, X]));
		g.insert("Sum:Right".into(), ctor("Sum", 1, vec![I, I, X]));
		for (d, i, f) in [
			("Nat", 0, false),
			("Nat", 1, true),
			("Bool", 0, false),
			("Bool", 1, false),
			("Unit", 0, false),
			("Equal", 0, false),
			("Sum", 0, true),
			("Sum", 1, true),
		] {
			self.ctor_fields.insert((d.into(), i), f);
		}
		let g = &mut self.globals;
		for (n, p) in [
			("Add", Prim::NatAdd),
			("Mul", Prim::NatMul),
			("Sub", Prim::NatSub),
			("Nat:add", Prim::NatAdd),
			("Nat:mul", Prim::NatMul),
			("Nat:sub", Prim::NatSub),
			("Nat:div", Prim::NatDiv),
			("Nat:mod", Prim::NatMod),
			("Int:eq", Prim::IntEq),
			("Float:eq", Prim::FloatEq),
			("Char:eq", Prim::CharEq),
		] {
			g.insert(n.to_string(), GEntry::Prim(p));
		}
	}

	/// Find a global by the name as written. A bare name is looked up in the current module
	/// first, then as a global (the Prelude, builtins, types and constructors).
	pub fn lookup(&self, name: &str) -> Option<GEntry> {
		// a `&` definition in scope shadows everything else
		if let Some((_, key)) = self.local_defs.iter().rev().find(|(n, _)| n == name) {
			if let Some(e) = self.globals.get(key) {
				return Some(e.clone());
			}
		}
		if !self.module.is_empty() {
			if let Some(e) = self.globals.get(&format!("{}:{}", self.module, name)) {
				return Some(e.clone());
			}
		}
		// the Prelude's names are global, and it may name itself: `Prelude:name`
		if let Some(rest) = name.strip_prefix("Prelude:") {
			if let Some(e) = self.globals.get(rest) {
				return Some(e.clone());
			}
		}
		if let Some(e) = self.globals.get(name) {
			return Some(e.clone());
		}
		self.lookup_imported(name, 0)
	}

	/// names that only resolve through imports: `import A:f as g`, and `Utils:Math:f` where
	/// module `Utils` re-exports module `Math`
	fn lookup_imported(&self, name: &str, depth: usize) -> Option<GEntry> {
		if depth > 8 {
			return None;
		}
		let qualified = if self.module.is_empty() {
			name.to_string()
		} else {
			format!("{}:{}", self.module, name)
		};
		for key in [name.to_string(), qualified] {
			if let Some(target) = self.import_aliases.get(&key) {
				if let Some(e) = self
					.globals
					.get(target.as_str())
					.cloned()
					.or_else(|| self.lookup_imported(target, depth + 1))
				{
					return Some(e);
				}
			}
		}
		// a re-exported module: drop leading module segments
		let mut rest = name;
		while let Some((_, tail)) = rest.split_once(':') {
			if let Some(e) = self.globals.get(tail) {
				return Some(e.clone());
			}
			if let Some(target) = self.import_aliases.get(tail) {
				if let Some(e) = self.globals.get(target.as_str()) {
					return Some(e.clone());
				}
			}
			rest = tail;
		}
		None
	}

	pub fn fresh_level(&mut self) -> Level {
		let l = Level::meta(self.next_level);
		self.next_level += 1;
		l
	}

	/// A fresh term metavariable in `cx`. It is applied to every variable in scope, so its
	/// solution can be a closed term. Metavariables carry no types.
	pub fn fresh_meta(&mut self, cx: &Ctx) -> (T, V) {
		let depth = cx.depth();
		let t = self.fresh_meta_at(depth);
		let Term::Meta(id) = &*head_of(&t) else {
			unreachable!()
		};
		let sp = (0..depth)
			.map(|l| crate::dtt::nbe::Elim::App(crate::dtt::nbe::var(l)))
			.collect();
		(t.clone(), Rc::new(Value::Neutral(Head::Meta(*id), sp)))
	}

	/// A mark for dropping the term metavariables created since it (see `truncate_metas`).
	pub fn metas_mark(&self) -> usize {
		self.k.metas.len()
	}

	/// Drop the term metavariables created since `mark` and their side tables. Call this
	/// only between items or after a failed attempt, when no stored term mentions them.
	pub fn truncate_metas(&mut self, mark: usize) {
		if self.k.metas.len() <= mark {
			return;
		}
		self.k.metas.truncate(mark);
		self.meta_spans.truncate(mark);
		if self.type_metas.iter().any(|&m| m >= mark) {
			self.type_metas.retain(|&m| m < mark);
		}
		if !self.meta_decl.is_empty() {
			self.meta_decl.retain(|&m, _| m < mark);
		}
	}

	/// A fresh metavariable applied to the `depth` variables in scope.
	pub fn fresh_meta_at(&mut self, depth: usize) -> T {
		let id = self.k.metas.len();
		self.k.metas.push(MetaEntry {
			ty: Rc::new(Value::Type(Level::zero())),
			sol: None,
		});
		self.meta_spans.push(self.cur_span);
		let mut t: T = Rc::new(Term::Meta(id));
		for i in (0..depth).rev() {
			t = Rc::new(Term::App(t, Term::var(i)));
		}
		t
	}

	pub fn fresh_meta_ty(&mut self, cx: &Ctx) -> V {
		self.fresh_meta(cx).1
	}

	pub fn meta_unsolved(&self, m: usize) -> bool {
		self.k.metas[m].sol.is_none()
	}

	pub fn set_solution(&mut self, m: usize, v: V) {
		self.k.metas[m].sol = Some(v);
		self.trail.push(m);
	}

	pub fn mark(&self) -> (usize, usize, usize) {
		(
			self.trail.len(),
			self.k.constraints.len(),
			self.postponed.len(),
		)
	}

	/// undo every solution and constraint since `mark`
	pub fn rollback(&mut self, mark: (usize, usize, usize)) {
		while self.trail.len() > mark.0 {
			let m = self.trail.pop().unwrap();
			self.k.metas[m].sol = None;
		}
		self.k.truncate_constraints(mark.1);
		self.postponed.truncate(mark.2);
	}

	pub fn arity_fn(&self) -> impl Fn(&Name, usize) -> usize + '_ {
		move |d: &Name, c: usize| self.k.field_count(d, c)
	}
}

/// the head of an application spine
fn head_of(t: &T) -> T {
	let mut t = t.clone();
	while let Term::App(f, _) = &*t {
		let f = f.clone();
		t = f;
	}
	t
}
