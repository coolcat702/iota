//! Kernel terms. Types are terms. Variables are de Bruijn indices.

use super::level::Level;
use num_bigint::BigUint;
use std::fmt;
use std::rc::Rc;

pub type Name = Rc<str>;
pub type T = Rc<Term>;

/// Quantity of a binder: 0 (erased), 1 (linear) or many.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Qty {
	Zero,
	One,
	Many,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Lit {
	Nat(BigUint),
	Int(i64),
	Float(f64),
	Char(char),
}

/// Built-in primitive operations on literals. Each takes two arguments.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Prim {
	NatAdd,
	NatMul,
	NatSub,
	NatDiv,
	NatMod,
	IntEq,
	FloatEq,
	CharEq,
}

#[derive(Clone, Debug)]
pub struct Branch {
	/// index of the constructor in its data type (0 for a Σ split)
	pub ctor: usize,
	/// under one binder per constructor field (two for a Σ)
	pub body: T,
}

#[derive(Clone, Debug)]
pub enum Term {
	Var(usize),
	/// a definition, with level arguments for its level parameters
	Global(Name, Vec<Level>),
	Type(Level),
	Pi(Qty, Name, T, T),
	Lam(Qty, Name, T),
	App(T, T),
	Sigma(Qty, Name, T, T),
	Pair(T, T),
	Fst(T),
	Snd(T),
	Lit(Lit),
	/// a data type family (a head: apply it to its arguments)
	Data(Name, Vec<Level>),
	/// constructor `i` of a data type (a head: apply it to parameters, then fields)
	Con(Name, usize, Vec<Level>),
	Prim(Prim),
	/// motive-based eliminator (`data` names the data type; it is `""` for a Σ). `motive : (indices) -> (x : D params indices) -> Type`; one
	/// branch per constructor, each under one binder per field.
	Case {
		data: Name,
		scrut: T,
		motive: T,
		branches: Vec<Branch>,
	},
	/// case analysis on a variable, checked against the expected type (no motive).
	/// A constructor without a branch must be impossible.
	Split {
		data: Name,
		var: usize,
		branches: Vec<Branch>,
	},
	Let(Name, T, T, T),
	/// `e using h1, h2, ..`: hints are equations used as rewrite rules while checking `e`
	Using(T, Vec<T>),
	/// elaboration only
	Meta(usize),
	/// placeholder produced when printing a stuck match on a non-variable
	Stuck(Name),
}

impl Term {
	pub fn app(f: T, args: impl IntoIterator<Item = T>) -> T {
		args.into_iter().fold(f, |f, a| Rc::new(Term::App(f, a)))
	}
	pub fn var(i: usize) -> T {
		Rc::new(Term::Var(i))
	}
	pub fn ty(l: Level) -> T {
		Rc::new(Term::Type(l))
	}
	pub fn pi(x: &str, a: T, b: T) -> T {
		Rc::new(Term::Pi(Qty::Many, x.into(), a, b))
	}
	pub fn pi0(x: &str, a: T, b: T) -> T {
		Rc::new(Term::Pi(Qty::Zero, x.into(), a, b))
	}
	pub fn lam(x: &str, b: T) -> T {
		Rc::new(Term::Lam(Qty::Many, x.into(), b))
	}
	pub fn lam0(x: &str, b: T) -> T {
		Rc::new(Term::Lam(Qty::Zero, x.into(), b))
	}
	pub fn sigma(x: &str, a: T, b: T) -> T {
		Rc::new(Term::Sigma(Qty::Many, x.into(), a, b))
	}
	pub fn global(n: &str, lv: Vec<Level>) -> T {
		Rc::new(Term::Global(n.into(), lv))
	}
	pub fn data(n: &str, lv: Vec<Level>) -> T {
		Rc::new(Term::Data(n.into(), lv))
	}
	pub fn con(n: &str, i: usize, lv: Vec<Level>) -> T {
		Rc::new(Term::Con(n.into(), i, lv))
	}
	pub fn nat(n: u64) -> T {
		Rc::new(Term::Lit(Lit::Nat(BigUint::from(n))))
	}
}

impl fmt::Display for Lit {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		match self {
			Lit::Nat(n) => write!(f, "{n}"),
			Lit::Int(n) => write!(f, "{n}"),
			Lit::Float(x) => write!(f, "{x}"),
			Lit::Char(c) => write!(f, "{c:?}"),
		}
	}
}

/// Print with de Bruijn indices turned back into the binder names.
pub fn show(t: &Term, names: &mut Vec<String>) -> String {
	fn atom(t: &Term, names: &mut Vec<String>) -> String {
		match t {
			Term::Var(_)
			| Term::Global(..)
			| Term::Type(_)
			| Term::Lit(_)
			| Term::Data(..)
			| Term::Con(..)
			| Term::Prim(_)
			| Term::Meta(_)
			| Term::Stuck(_) => show(t, names),
			_ => format!("({})", show(t, names)),
		}
	}
	fn under(x: &str, body: &Term, names: &mut Vec<String>) -> String {
		names.push(x.to_string());
		let s = show(body, names);
		names.pop();
		s
	}
	match t {
		Term::Var(i) => match names.len().checked_sub(i + 1).and_then(|k| names.get(k)) {
			Some(n) => n.clone(),
			None => format!("#{i}"),
		},
		Term::Global(n, lv) if lv.is_empty() => n.to_string(),
		Term::Global(n, lv) => format!(
			"{n}.{{{}}}",
			lv.iter()
				.map(|l| l.to_string())
				.collect::<Vec<_>>()
				.join(", ")
		),
		Term::Type(l) => format!("Type {l}"),
		Term::Pi(q, x, a, b) => {
			let q = match q {
				Qty::Zero => "0 ",
				Qty::One => "1 ",
				Qty::Many => "",
			};
			format!("({q}{x} : {}) -> {}", show(a, names), under(x, b, names))
		}
		Term::Sigma(_, x, a, b) => format!("({x} : {}) * {}", show(a, names), under(x, b, names)),
		Term::Lam(_, x, b) => format!("@ {x} -> {} ;", under(x, b, names)),
		Term::App(f, a) => format!("{} {}", show(f, names), atom(a, names)),
		Term::Pair(a, b) => format!("({} , {})", show(a, names), show(b, names)),
		Term::Fst(p) => format!("fst {}", atom(p, names)),
		Term::Snd(p) => format!("snd {}", atom(p, names)),
		Term::Lit(l) => l.to_string(),
		Term::Data(n, _) => n.to_string(),
		Term::Con(n, i, _) => format!("{n}#{i}"),
		Term::Prim(p) => format!("{p:?}"),
		Term::Case {
			scrut, branches, ..
		} => format!("case {} of {} branches", atom(scrut, names), branches.len()),
		Term::Split { var, branches, .. } => format!(
			"split {} ({} branches)",
			atom(&Term::Var(*var), names),
			branches.len()
		),
		Term::Let(x, a, v, b) => format!(
			"let {x} : {} = {} ; {}",
			show(a, names),
			show(v, names),
			under(x, b, names)
		),
		Term::Using(e, hs) => format!("{} using {} hints", atom(e, names), hs.len()),
		Term::Meta(m) => format!("?{m}"),
		Term::Stuck(s) => format!("<stuck {s}>"),
	}
}

impl fmt::Display for Term {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		write!(f, "{}", show(self, &mut Vec::new()))
	}
}
