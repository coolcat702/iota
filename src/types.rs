//! The monomorphic type language shared by erasure, specialization and the backend, and the
//! type-level queries they make (`TypeInfo`).

use im::HashMap as ImHashMap;
use std::collections::HashMap;

/// A type as the IR sees it: what is left of a dependently typed term after erasure.
#[derive(Debug, Clone, PartialEq)]
pub enum Ty {
	Unit,
	Int,
	Float,
	Char,
	Var(u32),
	Named(String),
	App(Box<Ty>, Box<Ty>),
	Fn(Box<Ty>, Box<Ty>),
	Product(Box<Ty>, Box<Ty>),
	Sum(Box<Ty>, Box<Ty>),
	/// A type-level natural number literal.
	Lit(u64),
}

pub struct TypeInfo {
	/// canonical `Type:Ctor` -> its type: `payload -> result`, or just the result for a constant
	pub ctor_ty: HashMap<String, Ty>,
	pub type_ctors: HashMap<String, Vec<String>>, // name, ctor names (sorted)
	pub type_arity: ImHashMap<String, usize>,
	pub aliases: ImHashMap<String, Ty>,
}

fn arith_arity(name: &str) -> Option<usize> {
	match name {
		"Succ" => Some(1),
		"Add" | "Mul" | "Sub" => Some(2),
		_ => None,
	}
}

/// Is `t` a saturated application of a built-in type-level function?
pub fn is_arith(t: &Ty) -> bool {
	let mut n = 0;
	let mut cur = t;
	while let Ty::App(f, _) = cur {
		n += 1;
		cur = f;
	}
	matches!(cur, Ty::Named(name) if n > 0 && arith_arity(name) == Some(n))
}

/// App(App(f, a), b) -> (f, [a, b]).
pub fn spine(t: &Ty) -> (&Ty, Vec<&Ty>) {
	let mut args = Vec::new();
	let mut cur = t;
	while let Ty::App(f, a) = cur {
		args.push(&**a);
		cur = &**f;
	}
	args.reverse();
	(cur, args)
}

/// A type-level number (or arithmetic on them): erased from layouts.
pub fn is_index_ty(t: &Ty) -> bool {
	match t {
		Ty::Lit(_) => true,
		Ty::App(..) => matches!(
			spine(t).0,
			Ty::Named(n) if matches!(n.as_str(), "Add" | "Mul" | "Sub" | "Succ" | "Ls" | "Lse")
		),
		// promoted Bool values are erased indices too
		Ty::Named(n) => matches!(n.as_str(), "True" | "False"),
		_ => false,
	}
}

/// `t` with every type-level number (and unsolved variable) argument replaced by `Unit`, at any
/// depth: the shape of a type as a layout sees it, so `Vec 2 (Vec 3 Int)`, `Vec 2 (Vec 0 Int)`
/// and `Vec 2 (Vec _ Int)` are one layout.
pub fn erase_index_args(t: &Ty) -> Ty {
	match t {
		Ty::Fn(a, b) => Ty::Fn(Box::new(erase_index_args(a)), Box::new(erase_index_args(b))),
		Ty::Product(a, b) => {
			Ty::Product(Box::new(erase_index_args(a)), Box::new(erase_index_args(b)))
		}
		Ty::Sum(a, b) => Ty::Sum(Box::new(erase_index_args(a)), Box::new(erase_index_args(b))),
		Ty::App(f, a) if !is_index_ty(t) => {
			let a = if is_index_ty(a) || matches!(**a, Ty::Var(_)) {
				Ty::Unit
			} else {
				erase_index_args(a)
			};
			Ty::App(Box::new(erase_index_args(f)), Box::new(a))
		}
		other => other.clone(),
	}
}

pub fn default_vars(t: &Ty) -> Ty {
	match t {
		Ty::Var(_) => Ty::Unit,
		Ty::Fn(a, b) => Ty::Fn(Box::new(default_vars(a)), Box::new(default_vars(b))),
		Ty::Product(a, b) => Ty::Product(Box::new(default_vars(a)), Box::new(default_vars(b))),
		Ty::Sum(a, b) => Ty::Sum(Box::new(default_vars(a)), Box::new(default_vars(b))),
		Ty::App(a, b) => Ty::App(Box::new(default_vars(a)), Box::new(default_vars(b))),
		o => o.clone(),
	}
}

pub fn has_vars(t: &Ty) -> bool {
	match t {
		Ty::Var(_) => true,
		Ty::Fn(a, b) | Ty::Product(a, b) | Ty::Sum(a, b) | Ty::App(a, b) => {
			has_vars(a) || has_vars(b)
		}
		_ => false,
	}
}

impl TypeInfo {
	fn nominalize_sum(&self, t: &Ty) -> Option<Ty> {
		fn leaves(t: &Ty, out: &mut Vec<String>) -> bool {
			match t {
				Ty::Sum(a, b) => leaves(a, out) && leaves(b, out),
				Ty::Named(n) => {
					out.push(n.clone());
					true
				}
				Ty::App(..) => match spine(t).0 {
					Ty::Named(n) => {
						out.push(n.clone());
						true
					}
					_ => false,
				},
				_ => false,
			}
		}
		let mut ls = Vec::new();
		if !leaves(t, &mut ls) {
			return None;
		}
		ls.sort();
		ls.dedup();
		self.type_ctors
			.iter()
			.find(|(tn, cs)| self.type_arity.get(*tn).copied().unwrap_or(0) == 0 && **cs == ls)
			.map(|(tn, _)| Ty::Named(tn.clone()))
	}

	fn expand_head(&self, t: &Ty) -> Option<Ty> {
		match t {
			Ty::Named(n) if !self.type_ctors.contains_key(n) => self.aliases.get(n).cloned(),
			Ty::Sum(..) => self.nominalize_sum(t),
			_ => None,
		}
	}

	pub fn norm(&self, t: &Ty) -> Ty {
		let mut t = t.clone();
		for _ in 0..64 {
			match self.expand_head(&t) {
				Some(e) => t = e,
				None => break,
			}
		}
		match t {
			Ty::Fn(a, b) => Ty::Fn(Box::new(self.norm(&a)), Box::new(self.norm(&b))),
			Ty::Product(a, b) => Ty::Product(Box::new(self.norm(&a)), Box::new(self.norm(&b))),
			Ty::Sum(a, b) => Ty::Sum(Box::new(self.norm(&a)), Box::new(self.norm(&b))),
			Ty::App(a, b) => Ty::App(Box::new(self.norm(&a)), Box::new(self.norm(&b))),
			o => o,
		}
	}
}
