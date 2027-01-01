#![allow(dead_code)]
//! The dependent-type kernel
//!
//! * `level`  universe levels and their constraint solver
//! * `term`   terms (types are terms), de Bruijn variables, quantities
//! * `nbe`    values, evaluation, neutral terms, quoting
//! * `conv`   conversion (eta, Nat polynomials, hints), subtyping, the Split unifier
//! * `data`   data type declarations and the built-ins
//! * `check`  bidirectional checking, Case, Split

pub mod check;
pub mod conv;
pub mod data;
pub mod level;
pub mod nbe;
pub mod quant;
pub mod term;
pub mod total;

#[cfg(test)]
mod tests;

use level::{Level, LevelConstraint};
use nbe::V;
use std::collections::HashMap;
use term::{Name, T};

#[derive(Debug, Clone)]
pub struct KernelError(pub String);

impl std::fmt::Display for KernelError {
	fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
		write!(f, "{}", self.0)
	}
}

pub type Res<X> = Result<X, KernelError>;

pub fn err<X>(msg: impl Into<String>) -> Res<X> {
	Err(KernelError(msg.into()))
}

/// A definition. `arity` is the number of leading lambdas of the body: the definition
/// unfolds only once it is applied to that many arguments.
#[derive(Clone)]
pub struct GlobalDef {
	pub nlevels: u32,
	pub ty: T,
	pub body: Option<T>,
	pub arity: usize,
	/// never unfolds (axioms, dictionaries)
	pub opaque: bool,
	/// an instance dictionary: opaque to ordinary forcing, but a selection (a `Case`/`Split`
	/// on it) unfolds it. Unfolding it everywhere would loop on a recursive dictionary.
	pub dict: bool,
}

#[derive(Clone)]
pub struct CtorDecl {
	pub name: Name,
	/// closed type: `Π params. Π fields. D args`
	pub ty: T,
	pub nparams: usize,
	pub nfields: usize,
}

/// One entry per family. `mask[i]` is true when position `i` of the family is a parameter
/// and false when it is an index, in any order. Constructors take the parameters first.
#[derive(Clone)]
pub struct DataDecl {
	pub name: Name,
	pub nlevels: u32,
	/// `Π (positions). Type l`
	pub sig: T,
	pub mask: Vec<bool>,
	pub ctors: Vec<CtorDecl>,
	/// the universe of the family
	pub level: Level,
}

impl DataDecl {
	pub fn nparams(&self) -> usize {
		self.mask.iter().filter(|p| **p).count()
	}
}

pub struct MetaEntry {
	pub ty: V,
	pub sol: Option<V>,
}

/// an equation `lhs = rhs` used as a rewrite rule; `Pat` heads in `lhs` are its variables
#[derive(Clone)]
pub struct Hint {
	pub nvars: usize,
	pub lhs: V,
	pub rhs: V,
}

pub struct Kernel {
	pub globals: HashMap<Name, GlobalDef>,
	pub datas: HashMap<Name, DataDecl>,
	pub metas: Vec<MetaEntry>,
	/// `(variable level, value)`: `force` follows these, so types, conversion and unification
	/// see a branch's refinements without rewriting any context
	pub refinements: Vec<(usize, V)>,
	pub fuel: u64,
	pub fuel_limit: u64,
	pub depth: usize,
	/// when set, `add_def`/`add_data` leave level constraints for the caller to solve
	pub open_levels: bool,
	pub constraints: Vec<LevelConstraint>,
	/// the constraints in `constraints`, for O(1) duplicate detection in `level_leq`
	pub constraint_seen: std::collections::HashSet<(Level, Level)>,
	/// definitions being unfolded right now (see `unfold_raw`)
	pub active: Vec<(Name, Vec<V>)>,
	pub hints: Vec<Hint>,
}
