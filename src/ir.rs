//! typed ANF IR: the output of erasure, and what specialization, optimization and the backend work on

use std::collections::HashMap;
use std::fmt;

use crate::lang::Intrinsic;
use crate::parser::{Literal, Span};
use crate::types::Ty;

pub type Name = String;

// ============================================================================
// IR types
// ============================================================================

/// A trivial, side-effect-free, duplicable value.
#[derive(Debug, Clone, PartialEq)]
pub enum Atom {
	/// A local: lambda/function parameter or `let` binder.
	Var(Name),
	/// `Int`, `Float` or `Char` only (see the module comment).
	Lit(Literal),
	/// The one value of `Unit` (`Unit:Unit`). It is its own atom rather than `Lit(Int(0))` so
	/// that it keeps the type `Unit` through to MIR.
	Unit,
	/// A top-level function/extern, with the type it is used at *here*.
	Global(Name, Ty),
}

/// The right-hand side of a `let`.
#[allow(unused)]
#[derive(Debug, Clone)]
pub enum Value {
	Atom(Atom),
	/// `fn param : ty -> body end`, one argument at a time.
	Lambda(Name, Ty, Box<Expr>),
	/// Apply a function value to one argument (curried).
	App(Atom, Atom),
	/// Build a product `(a * b)`.
	Pair(Atom, Atom),
	/// A data-constructor value; `tag` is the canonical `Type:Ctor` name.
	Ctor(String, Option<Atom>),
	/// Extract one side of a product.
	Proj(Atom, Side),
	/// Extract the payload of an already tag-checked constructor value.
	Unwrap(Atom),
	/// A string literal (a `List Char`).
	Str(String),
	/// Abort the program with this message when evaluated (`_`, or a
	/// non-exhaustive `@ ?`). Never removed or duplicated by the optimizer.
	Fail(String),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Side {
	Fst,
	Rst,
}

/// An ANF expression: a chain of lets ending in a tail position.
#[derive(Debug, Clone)]
pub enum Expr {
	Let(Name, Ty, Value, Box<Expr>),
	/// Dispatch on a scrutinee's shape. Compiled from `@ ?`.
	Case(Atom, Vec<Arm>),
	Halt(Atom),
}

#[derive(Debug, Clone)]
pub struct Arm {
	pub pat: CasePat,
	pub body: Expr,
}

#[derive(Debug, Clone)]
pub enum CasePat {
	/// Matches unconditionally.
	Wild,
	/// An `Int`, `Float` or `Char` literal.
	Lit(Literal),
	/// A canonical `Type:Ctor` name.
	Ctor(String),
}

#[derive(Debug, Clone)]
pub struct Function {
	pub name: Name,
	pub params: Vec<(Name, Ty)>,
	/// Result type once every parameter has been applied.
	pub ret: Ty,
	/// The signature `p0 -> ... -> ret` — an expression type, so it may have
	/// more arrows than there are parameters when the body is itself a function.
	pub ty: Ty,
	pub body: Expr,
	/// Span of the source binding this was lowered from (for diagnostics).
	pub span: Span,
}

/// A binding whose value is `_` in source — implemented by the
/// backend/runtime. `arity` is the number of nested `->`s in its type.
#[derive(Debug, Clone)]
pub struct Extern {
	pub name: Name,
	pub arity: usize,
	pub ty: Ty,
	/// The primitive the backend implements this binding with (from the lang manifest).
	pub intrinsic: Option<Intrinsic>,
	pub span: Span,
}

pub struct IrProgram {
	pub functions: Vec<Function>,
	pub externs: Vec<Extern>,
}

// ============================================================================
// Type helpers
// ============================================================================

/// Number of curried arguments implied by a type: `Int -> Int -> Int` is 2.
pub fn count_arrows(ty: &Ty) -> usize {
	match ty {
		Ty::Fn(_, ret) => 1 + count_arrows(ret),
		_ => 0,
	}
}

/// Split off up to `n` leading arrows: (parameter types, remaining type).
pub fn peel_fn(ty: &Ty, n: usize) -> (Vec<Ty>, Ty) {
	let mut params = Vec::new();
	let mut cur = ty;
	while params.len() < n {
		match cur {
			Ty::Fn(a, b) => {
				params.push((**a).clone());
				cur = b;
			}
			_ => break,
		}
	}
	(params, cur.clone())
}

pub fn display_ty(ty: &Ty) -> String {
	match ty {
		Ty::Unit => "Unit".to_string(),
		Ty::Int => "Int".to_string(),
		Ty::Float => "Float".to_string(),
		Ty::Char => "Char".to_string(),
		Ty::Var(n) => format!("t{}", n),
		Ty::Named(n) => n.clone(),
		Ty::Lit(n) => n.to_string(),
		Ty::App(f, a) => format!("({} {})", display_ty(f), display_ty(a)),
		Ty::Fn(a, b) => format!("({} -> {})", display_ty(a), display_ty(b)),
		Ty::Product(a, b) => format!("({} * {})", display_ty(a), display_ty(b)),
		Ty::Sum(a, b) => format!("({} + {})", display_ty(a), display_ty(b)),
	}
}

/// Replace type variables according to `m`.
pub fn subst_ty(t: &Ty, m: &HashMap<u32, Ty>) -> Ty {
	match t {
		Ty::Var(v) => m.get(v).cloned().unwrap_or_else(|| t.clone()),
		Ty::Fn(a, b) => Ty::Fn(Box::new(subst_ty(a, m)), Box::new(subst_ty(b, m))),
		Ty::Product(a, b) => Ty::Product(Box::new(subst_ty(a, m)), Box::new(subst_ty(b, m))),
		Ty::Sum(a, b) => Ty::Sum(Box::new(subst_ty(a, m)), Box::new(subst_ty(b, m))),
		Ty::App(a, b) => Ty::App(Box::new(subst_ty(a, m)), Box::new(subst_ty(b, m))),
		other => other.clone(),
	}
}

/// One-directional structural match: wherever `generic` has a type variable,
/// record what sits in the same position in `concrete` (first occurrence wins).
pub fn match_ty(generic: &Ty, concrete: &Ty, out: &mut HashMap<u32, Ty>) {
	match (generic, concrete) {
		(Ty::Var(id), _) => {
			out.entry(*id).or_insert_with(|| concrete.clone());
		}
		(Ty::Fn(a1, b1), Ty::Fn(a2, b2))
		| (Ty::Product(a1, b1), Ty::Product(a2, b2))
		| (Ty::Sum(a1, b1), Ty::Sum(a2, b2))
		| (Ty::App(a1, b1), Ty::App(a2, b2)) => {
			match_ty(a1, a2, out);
			match_ty(b1, b2, out);
		}
		_ => {}
	}
}

// ============================================================================
// Pretty-printing
// ============================================================================

impl fmt::Display for Atom {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		match self {
			Atom::Var(n) => write!(f, "{}", n),
			Atom::Lit(l) => write!(f, "{}", display_literal(l)),
			Atom::Unit => write!(f, "()"),
			Atom::Global(n, _) => write!(f, "@{}", n),
		}
	}
}

fn display_literal(l: &Literal) -> String {
	match l {
		Literal::Nil => "[]".to_string(),
		Literal::Int(n) => n.to_string(),
		Literal::Float(x) => format!("{:?}", x),
		Literal::Char(c) => format!("{:?}", c),
		Literal::String(s) => format!("{:?}", s),
		Literal::Constructor(q) => q.0.join(":"),
	}
}

impl fmt::Display for Value {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		match self {
			Value::Atom(a) => write!(f, "{}", a),
			Value::Lambda(p, t, body) => {
				write!(
					f,
					"fn {} : {} ->\n{}\nend",
					p,
					display_ty(t),
					indent(&body.to_string())
				)
			}
			Value::App(fa, aa) => write!(f, "{} {}", fa, aa),
			Value::Pair(a, b) => write!(f, "({} * {})", a, b),
			Value::Ctor(tag, Some(p)) => write!(f, "{} {}", tag, p),
			Value::Ctor(tag, None) => write!(f, "{}", tag),
			Value::Proj(a, Side::Fst) => write!(f, "fst {}", a),
			Value::Proj(a, Side::Rst) => write!(f, "rst {}", a),
			Value::Unwrap(a) => write!(f, "unwrap {}", a),
			Value::Str(s) => write!(f, "{:?}", s),
			Value::Fail(m) => write!(f, "fail {:?}", m),
		}
	}
}

fn indent(s: &str) -> String {
	s.lines()
		.map(|l| format!("    {}", l))
		.collect::<Vec<_>>()
		.join("\n")
}

impl fmt::Display for Expr {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		match self {
			Expr::Let(x, t, v, rest) => {
				write!(f, "let {} : {} = {}\n{}", x, display_ty(t), v, rest)
			}
			Expr::Halt(a) => write!(f, "{}", a),
			Expr::Case(scrut, arms) => {
				writeln!(f, "case {} of", scrut)?;
				for arm in arms {
					let pat_str = match &arm.pat {
						CasePat::Wild => "_".to_string(),
						CasePat::Lit(l) => display_literal(l),
						CasePat::Ctor(tag) => tag.clone(),
					};
					writeln!(f, "  {} ->", pat_str)?;
					write!(f, "{}", indent(&indent(&arm.body.to_string())))?;
					writeln!(f)?;
				}
				write!(f, "end")
			}
		}
	}
}

impl fmt::Display for Function {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		let ps: Vec<String> = self
			.params
			.iter()
			.map(|(n, t)| format!("{} : {}", n, display_ty(t)))
			.collect();
		writeln!(
			f,
			"fn {}({}) : {}:",
			self.name,
			ps.join(", "),
			display_ty(&self.ret)
		)?;
		write!(f, "{}", indent(&self.body.to_string()))
	}
}

impl fmt::Display for IrProgram {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		for e in &self.externs {
			writeln!(
				f,
				"extern {} : {} (arity {})",
				e.name,
				display_ty(&e.ty),
				e.arity
			)?;
		}
		writeln!(f)?;
		for func in &self.functions {
			writeln!(f, "{}\n", func)?;
		}
		Ok(())
	}
}

pub fn fn_chain(params: &[(Name, Ty)], ret: &Ty) -> Ty {
	params.iter().rev().fold(ret.clone(), |t, (_, p)| {
		Ty::Fn(Box::new(p.clone()), Box::new(t))
	})
}
