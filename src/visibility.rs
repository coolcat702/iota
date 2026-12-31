//! Explicit exports: a pass over the parsed program, after parsing and before type
//! checking.
//!
//! Everything a module defines is private unless the module says `export name`. Values, types
//! and classes each need their own export; constructors are exported together with their type
//! and class methods together with their class. Instances are global.
//!
//! The pass collects, per module, the values, types, constructors, classes and methods it
//! defines and the names it exports, then checks every reference in the program against the
//! defining module's exports. A module and its instance bodies always see their own private
//! names (an instance body refers to a helper of its module as `Module:name`). It reports
//! privacy errors and bad `export` statements only: a name that resolves to nothing is left to
//! the type checker.
//!
//! Types, classes and constructors live in one global namespace (as in the type checker), so
//! a bare `Foo` is accepted when some module exports it. Values are module-scoped: a bare value
//! name is the module's own, an alias, a local variable or a Prelude export.
//!
//! Two environment variables serve `tools/add_exports.py`:
//!   IOTA_VIS_REPORT=file    append `Module<TAB>name` for each reference that crosses modules
//!   IOTA_VIS_BOOTSTRAP=1    record privacy errors without failing (used to generate exports)

use crate::diag::Diagnostic;
use crate::parser::{
	Binding, Constraint, Expr, Literal, Pattern, Program, Qualified, Span, Spanned, TopLevel, Type,
};
use std::collections::{HashMap, HashSet};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
	Value,
	Ctor,
	Method,
	Type,
	Class,
}

const EXPR_KINDS: &[Kind] = &[Kind::Value, Kind::Ctor, Kind::Method];
const TYPE_KINDS: &[Kind] = &[Kind::Type, Kind::Ctor, Kind::Class];
const CLASS_KINDS: &[Kind] = &[Kind::Class, Kind::Type];
const ANY_KINDS: &[Kind] = &[
	Kind::Value,
	Kind::Ctor,
	Kind::Method,
	Kind::Type,
	Kind::Class,
];

#[derive(Default)]
struct Module {
	values: HashSet<String>,
	types: HashSet<String>,
	/// constructor name -> the types of this module that have a constructor of that name
	ctors: HashMap<String, Vec<String>>,
	classes: HashSet<String>,
	/// method name -> its class
	methods: HashMap<String, String>,
	exports: HashSet<String>,
	aliases: HashSet<String>,
}

impl Module {
	/// `Some(exported)` if this module defines `name` as one of `kinds`.
	fn lookup(&self, name: &str, kinds: &[Kind]) -> Option<bool> {
		let mut found: Option<bool> = None;
		let mut note = |exp: bool| found = Some(found.unwrap_or(false) || exp);
		for k in kinds {
			match k {
				Kind::Value if self.values.contains(name) => note(self.exports.contains(name)),
				Kind::Type if self.types.contains(name) => note(self.exports.contains(name)),
				Kind::Class if self.classes.contains(name) => note(self.exports.contains(name)),
				Kind::Ctor => {
					if let Some(tys) = self.ctors.get(name) {
						note(tys.iter().any(|t| self.exports.contains(t)));
					}
				}
				Kind::Method => {
					if let Some(c) = self.methods.get(name) {
						note(self.exports.contains(c));
					}
				}
				_ => {}
			}
		}
		found
	}

	/// The names that `export` must list to make `name` (as one of `kinds`) visible.
	fn export_names(&self, name: &str, kinds: &[Kind]) -> Vec<String> {
		let mut v = Vec::new();
		for k in kinds {
			match k {
				Kind::Value if self.values.contains(name) => v.push(name.to_string()),
				Kind::Type if self.types.contains(name) => v.push(name.to_string()),
				Kind::Class if self.classes.contains(name) => v.push(name.to_string()),
				Kind::Ctor => v.extend(self.ctors.get(name).cloned().unwrap_or_default()),
				Kind::Method => v.extend(self.methods.get(name).cloned()),
				_ => {}
			}
		}
		if v.is_empty() {
			v.push(name.to_string());
		}
		v.sort();
		v.dedup();
		v
	}

	fn defines_anything(&self, name: &str) -> bool {
		self.lookup(name, ANY_KINDS).is_some() || self.aliases.contains(name)
	}
}

struct Cand {
	module: String,
	/// the names `export` must list to expose this reference
	names: Vec<String>,
	accessible: bool,
}

enum Res {
	Ok(Option<(String, Vec<String>)>),
	Private(String, Vec<String>),
	Unknown,
}

const BUILTIN_TYPES: &[&str] = &[
	"IO", "Add", "Mul", "Sub", "Ls", "Lse", "Unit", "Int", "Float", "Char",
];

struct Checker {
	mods: HashMap<String, Module>,
	known_types: HashSet<String>,
	cur: String,
	enclosing: Vec<String>,
	locals: Vec<String>,
	diags: Vec<Diagnostic>,
	report: Vec<(String, String)>,
	bootstrap: bool,
}

pub fn check(program: &Program) -> Vec<Diagnostic> {
	let mut c = Checker {
		mods: HashMap::new(),
		known_types: BUILTIN_TYPES.iter().map(|s| s.to_string()).collect(),
		cur: String::new(),
		enclosing: Vec::new(),
		locals: Vec::new(),
		diags: Vec::new(),
		report: Vec::new(),
		bootstrap: std::env::var_os("IOTA_VIS_BOOTSTRAP").is_some(),
	};
	c.collect_types(&program.0);
	c.collect(&program.0, "");
	c.check_items(&program.0);
	if let Some(path) = std::env::var_os("IOTA_VIS_REPORT") {
		use std::io::Write;
		if let Ok(mut f) = std::fs::OpenOptions::new()
			.create(true)
			.append(true)
			.open(path)
		{
			for (m, n) in &c.report {
				let _ = writeln!(f, "{m}\t{n}");
			}
		}
	}
	if c.bootstrap {
		c.diags.clear();
	}
	c.diags
}

/// The head of a constructor declaration `Name field`, or `None` if the arm is not one
/// (a type alias: its head is an existing type).
fn ctor_arm_name<'a>(arm: &'a Type, known: &HashSet<String>, own_type: &str) -> Option<&'a str> {
	let arm = match arm {
		Type::Annot(inner, _) => &inner.item,
		t => t,
	};
	let mut head = arm;
	while let Type::App(f, _) = head {
		head = &f.item;
	}
	match head {
		Type::Var(n) if n == own_type || !known.contains(n.as_str()) => Some(n.as_str()),
		_ => None,
	}
}

fn sum_arms<'a>(t: &'a Type, out: &mut Vec<&'a Type>) {
	match t {
		Type::Sum(a, b) => {
			sum_arms(&a.item, out);
			sum_arms(&b.item, out);
		}
		t => out.push(t),
	}
}

impl Checker {
	fn collect_types(&mut self, items: &[Spanned<TopLevel>]) {
		for it in items {
			match &it.item {
				TopLevel::Module(_, body) => self.collect_types(body),
				TopLevel::TypeDef(name, ..) => {
					self.known_types.insert(name.item.0.join(":"));
				}
				_ => {}
			}
		}
	}

	fn collect(&mut self, items: &[Spanned<TopLevel>], module: &str) {
		for it in items {
			match &it.item {
				TopLevel::Module(name, body) => {
					self.mods.entry(name.item.clone()).or_default();
					self.collect(body, &name.item);
				}
				_ if module.is_empty() => {}
				TopLevel::Binding(b) => {
					self.mods
						.get_mut(module)
						.unwrap()
						.values
						.insert(b.name.item.clone());
				}
				TopLevel::TypeDef(name, _, body, _) => {
					let tname = name.item.0.join(":");
					let mut ctors = Vec::new();
					if !matches!(body.item, Type::Match(_)) {
						let mut arms = Vec::new();
						sum_arms(&body.item, &mut arms);
						for a in arms {
							if let Some(c) = ctor_arm_name(a, &self.known_types, &tname) {
								ctors.push(c.to_string());
							}
						}
					}
					let m = self.mods.get_mut(module).unwrap();
					m.types.insert(tname.clone());
					for c in ctors {
						m.ctors.entry(c).or_default().push(tname.clone());
					}
				}
				TopLevel::ClassDef(name, _, _, bindings) => {
					let m = self.mods.get_mut(module).unwrap();
					m.classes.insert(name.item.clone());
					for b in bindings {
						m.methods
							.insert(b.item.name.item.clone(), name.item.clone());
					}
				}
				TopLevel::Export(q) => {
					self.mods
						.get_mut(module)
						.unwrap()
						.exports
						.insert(q.0.join(":"));
				}
				TopLevel::ImportAlias(_, alias) => {
					self.mods
						.get_mut(module)
						.unwrap()
						.aliases
						.insert(alias.item.0.join(":"));
				}
				_ => {}
			}
		}
	}

	// ---------------------------------------------------------------- resolution

	fn is_own(&self, module: &str) -> bool {
		module == self.cur || self.enclosing.iter().any(|m| m == module)
	}

	fn in_module(&self, d: &str, rest: &[String], kinds: &[Kind], out: &mut Vec<Cand>) {
		let Some(dm) = self.mods.get(d) else { return };
		let own = self.is_own(d);
		match rest {
			[x] => {
				if let Some(exp) = dm.lookup(x, kinds) {
					out.push(Cand {
						module: d.into(),
						names: dm.export_names(x, kinds),
						accessible: own || exp,
					});
				} else if dm.aliases.contains(x) || dm.exports.contains(x) {
					out.push(Cand {
						module: d.into(),
						names: vec![x.clone()],
						accessible: own || dm.exports.contains(x),
					});
				}
			}
			[t, c] if dm.ctors.get(c).is_some_and(|ts| ts.contains(t)) => {
				out.push(Cand {
					module: d.into(),
					names: vec![t.clone()],
					accessible: own || dm.exports.contains(t),
				});
			}
			[next, tail @ ..]
				if self.mods.contains_key(next) && (own || dm.exports.contains(next)) =>
			{
				self.in_module(next, tail, kinds, out);
			}
			_ => {}
		}
	}

	fn resolve(&self, q: &[String], kinds: &[Kind]) -> Res {
		let [name] = q else {
			return self.resolve_qualified(q, kinds);
		};
		if self.locals.iter().any(|l| l == name) {
			return Res::Ok(None);
		}
		if let Some(m) = self.mods.get(&self.cur) {
			if m.lookup(name, kinds).is_some() || m.aliases.contains(name) {
				return Res::Ok(None);
			}
		}
		let mut private: Option<(String, Vec<String>)> = None;
		if self.cur != "Prelude"
			&& let Some(p) = self.mods.get("Prelude")
			&& let Some(exp) = p.lookup(name, kinds)
		{
			let names = p.export_names(name, kinds);
			if exp {
				return Res::Ok(Some(("Prelude".into(), names)));
			}
			private = Some(("Prelude".into(), names));
		}
		// types, classes, constructors and methods are global names
		let global: Vec<Kind> = kinds
			.iter()
			.copied()
			.filter(|k| *k != Kind::Value)
			.collect();
		let mut names: Vec<&String> = self.mods.keys().collect();
		names.sort();
		for d in names {
			if *d == self.cur || d == "Prelude" {
				continue;
			}
			if let Some(exp) = self.mods[d].lookup(name, &global) {
				let names = self.mods[d].export_names(name, &global);
				if exp {
					return Res::Ok(Some((d.clone(), names)));
				}
				private.get_or_insert((d.clone(), names));
			}
		}
		match private {
			Some((d, names)) => Res::Private(d, names),
			None => Res::Unknown,
		}
	}

	fn resolve_qualified(&self, q: &[String], kinds: &[Kind]) -> Res {
		let mut cands = Vec::new();
		self.in_module(&q[0], &q[1..], kinds, &mut cands);
		// `Type:Ctor`
		if let [t, c] = q {
			for (d, m) in &self.mods {
				if m.ctors.get(c).is_some_and(|ts| ts.contains(t)) {
					cands.push(Cand {
						module: d.clone(),
						names: vec![t.clone()],
						accessible: self.is_own(d) || m.exports.contains(t),
					});
				}
			}
		}
		if let Some(c) = cands.iter().find(|c| c.accessible) {
			return Res::Ok(Some((c.module.clone(), c.names.clone())));
		}
		match cands.first() {
			Some(c) => Res::Private(c.module.clone(), c.names.clone()),
			None => Res::Unknown,
		}
	}

	fn check_ref(&mut self, q: &[String], kinds: &[Kind], span: Span) {
		match self.resolve(q, kinds) {
			Res::Ok(Some((m, names))) => {
				if m != self.cur {
					self.report
						.extend(names.into_iter().map(|n| (m.clone(), n)));
				}
			}
			Res::Ok(None) | Res::Unknown => {}
			Res::Private(m, names) => {
				let shown = q.join(":");
				let name = names
					.first()
					.cloned()
					.unwrap_or_else(|| q.last().unwrap().clone());
				self.report
					.extend(names.iter().map(|n| (m.clone(), n.clone())));
				self.diags.push(
					Diagnostic::error(format!("`{shown}` is private to module `{m}`"), Some(span))
						.with_label("not exported")
						.with_help(format!("add `export {name}` to module `{m}` (a type's constructors and a class's methods are exported with it)")),
				);
			}
		}
	}

	fn check_name(&mut self, name: &str, kinds: &[Kind], span: Span) {
		let q: Vec<String> = name.split(':').map(String::from).collect();
		self.check_ref(&q, kinds, span);
	}

	// ---------------------------------------------------------------- walking

	fn check_items(&mut self, items: &[Spanned<TopLevel>]) {
		for it in items {
			let span = it.span;
			match &it.item {
				TopLevel::Module(name, body) => {
					let saved = std::mem::replace(&mut self.cur, name.item.clone());
					self.enclosing.push(saved.clone());
					self.check_items(body);
					self.enclosing.pop();
					self.cur = saved;
				}
				TopLevel::Binding(b) => self.binding(b),
				TopLevel::TypeDef(name, _, body, _) => self.type_def(&name.item, body),
				TopLevel::ClassDef(_, _, supers, bindings) => {
					for s in supers {
						self.check_name(&s.item, CLASS_KINDS, s.span);
					}
					for b in bindings {
						self.constraints(&b.item.constraints);
						self.ty(&b.item.typ);
					}
				}
				TopLevel::Instance(class, args, bindings) => {
					self.check_name(&class.item, CLASS_KINDS, class.span);
					for a in args {
						self.ty(a);
					}
					for b in bindings {
						self.binding(&b.item);
					}
				}
				TopLevel::Import(q) => self.check_ref(&q.0, ANY_KINDS, span),
				TopLevel::ImportAlias(path, _) => {
					self.check_ref(&path.item.0, ANY_KINDS, path.span)
				}
				TopLevel::Export(q) => self.export(q, span),
				TopLevel::ImportFile(_) | TopLevel::ImportUnqualified(_) => {}
			}
		}
	}

	fn export(&mut self, q: &Qualified, span: Span) {
		let shown = q.0.join(":");
		if let [x] = q.0.as_slice() {
			let defined = self
				.mods
				.get(&self.cur)
				.is_some_and(|m| m.defines_anything(x));
			if !defined && !self.mods.contains_key(x) {
				self.diags.push(
					Diagnostic::error(format!("cannot export `{shown}`: module `{}` defines no such name", self.cur), Some(span))
						.with_label("unknown name")
						.with_help("only a name defined in this module, an alias made by `import .. as ..`, or an imported module can be exported"),
				);
			}
		} else {
			self.check_ref(&q.0, ANY_KINDS, span);
		}
	}

	fn constraints(&mut self, cs: &[Spanned<Constraint>]) {
		for c in cs {
			for cn in &c.item.class_names {
				self.check_name(&cn.item, CLASS_KINDS, cn.span);
			}
			// `(l : List Int)`: the names in a type written as the binder's annotation
			if let Some(crate::parser::KindAst::Term(ann)) = &c.item.kind {
				self.ty(&ann.0);
			}
		}
	}

	fn binding(&mut self, b: &Binding) {
		self.constraints(&b.constraints);
		self.ty(&b.typ);
		let mark = self.locals.len();
		for w in &b.with_clauses {
			self.locals.push(w.item.name.item.clone());
		}
		if let Some(v) = &b.value {
			self.expr(v);
		}
		for w in &b.with_clauses {
			self.binding(&w.item);
		}
		self.locals.truncate(mark);
	}

	fn type_def(&mut self, own: &Qualified, body: &Spanned<Type>) {
		let own = own.0.join(":");
		if matches!(body.item, Type::Match(_)) {
			return self.ty(body);
		}
		let mut arms = Vec::new();
		sum_arms(&body.item, &mut arms);
		// arms is a list of refs into body; map back to spans through the body span
		for arm in arms {
			self.ctor_arm(arm, &own, body.span);
		}
	}

	fn ctor_arm(&mut self, arm: &Type, own: &str, span: Span) {
		if ctor_arm_name(arm, &self.known_types, own).is_none() {
			return self.ty(&Spanned {
				item: arm.clone(),
				span,
			});
		}
		let (inner, result) = match arm {
			Type::Annot(inner, res) => (&inner.item, Some(res)),
			t => (t, None),
		};
		let mut t = inner;
		while let Type::App(f, a) = t {
			self.ty(a);
			t = &f.item;
		}
		if let Some(r) = result {
			self.ty(r);
		}
	}

	fn ty(&mut self, t: &Spanned<Type>) {
		match &t.item {
			Type::Var(name) if name.starts_with(':') => {}
			Type::Var(name) => self.check_name(name, TYPE_KINDS, t.span),
			Type::Fn(a, b)
			| Type::Sum(a, b)
			| Type::Product(a, b)
			| Type::App(a, b)
			| Type::Annot(a, b) => {
				self.ty(a);
				self.ty(b);
			}
			Type::Pi(_, x, a, b) | Type::Sigma(_, x, a, b) => {
				self.ty(a);
				self.locals.push(x.clone());
				self.ty(b);
				self.locals.pop();
			}
			Type::Match(clauses) => {
				for (pats, rhs) in clauses {
					for p in pats {
						self.ty(p);
					}
					self.ty(rhs);
				}
			}
			Type::Term(e) => self.expr(e),
			Type::Unit | Type::Int | Type::Float | Type::Char | Type::Lit(_) | Type::Hole => {}
		}
	}

	fn expr(&mut self, e: &Spanned<Expr>) {
		match &e.item {
			Expr::Qualified(q) if q.0.first().is_some_and(|n| n.starts_with(':')) => {}
			Expr::Qualified(q) => self.check_ref(&q.0, EXPR_KINDS, e.span),
			Expr::Literal(Literal::Constructor(q))
				if q.0.first().is_some_and(|n| n.starts_with(':')) => {}
			Expr::Literal(Literal::Constructor(q)) => self.check_ref(&q.0, EXPR_KINDS, e.span),
			Expr::Literal(_) | Expr::Hole => {}
			Expr::Type(t) => self.ty(t),
			// the name is the callee's parameter, not a reference from here
			Expr::Named(_, v) => self.expr(v),
			Expr::Fn(param, body) => {
				self.locals.push(param.item.clone());
				self.expr(body);
				self.locals.pop();
			}
			Expr::Let(name, ann, value, body) => {
				if let Some(t) = ann {
					self.ty(t);
				}
				self.expr(value);
				self.locals.push(name.item.clone());
				self.expr(body);
				self.locals.pop();
			}
			Expr::App(a, b) | Expr::Product(a, b) => {
				self.expr(a);
				self.expr(b);
			}
			Expr::Match(clauses) => {
				for (pats, rhs) in clauses {
					let mark = self.locals.len();
					for p in pats {
						self.pattern(p);
					}
					self.expr(rhs);
					self.locals.truncate(mark);
				}
			}
		}
	}

	fn pattern(&mut self, p: &Spanned<Pattern>) {
		match &p.item {
			Pattern::Hole => {}
			Pattern::Variable(v) => self.locals.push(v.clone()),
			Pattern::Literal(Literal::Constructor(q))
				if q.0.first().is_some_and(|n| n.starts_with(':')) => {}
			Pattern::Literal(Literal::Constructor(q)) => {
				self.check_ref(&q.0, &[Kind::Ctor, Kind::Value], p.span)
			}
			Pattern::Literal(_) => {}
			Pattern::Constructor(q, inner) => {
				if !q.item.0.first().is_some_and(|n| n.starts_with(':')) {
					self.check_ref(&q.item.0, &[Kind::Ctor], q.span);
				}
				self.pattern(inner);
			}
			Pattern::Product(a, b) => {
				self.pattern(a);
				self.pattern(b);
			}
			Pattern::Left(a) | Pattern::Right(a) => self.pattern(a),
			Pattern::And(ps) => {
				for p in ps {
					self.pattern(p);
				}
			}
		}
	}
}
