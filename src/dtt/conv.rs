//! Conversion, cumulative subtyping, hints (rewrite rules) and the unifier used by `Split`
//!
//! * eta for functions and pairs
//! * Nat arithmetic is compared as polynomials, so ring laws need no proof
//! * a neutral definition is compared with a same-head definition (up to level inference)
//!   before either is unfolded
//! * `using` hints are equations applied as rewrite rules (ground or first-order patterns,
//!   depth-bounded) when plain conversion fails

use super::level::{Level, LevelConstraint};
use super::nbe::{Elim, Head, V, Value, var};
use super::term::{Lit, Prim};
use super::{Hint, Kernel, Res, err};
use num_bigint::BigUint;
use num_traits::Zero;
use std::collections::BTreeMap;
use std::rc::Rc;

type Mono = Vec<usize>;
type Poly = BTreeMap<Mono, BigUint>;

/// What is left of an equation between Nat expressions once what both sides share is cancelled
pub enum NatRes {
	/// the sides are equal
	Equal,
	/// the sides can never be equal
	Clash,
	/// equal exactly when these two (simpler) values are
	Residual(V, V),
}

/// Outcome of unifying two values for a `Split` branch
#[derive(Debug, PartialEq, Eq)]
pub enum Unif {
	/// solved; variables were refined on the refinement stack
	Ok,
	/// the two sides can never be equal: the branch is impossible
	Clash,
	/// cannot decide
	Stuck(String),
}

impl Kernel {
	pub fn level_leq(&mut self, a: &Level, b: &Level, why: &str) -> Res<()> {
		if !a.has_meta() && !b.has_meta() {
			if a.leq_rigid(b) {
				return Ok(());
			}
			return err(format!("universe level {a} is not below {b} ({why})"));
		}
		// A constraint that holds with the variables left as they are holds for every solution,
		// and a repeat of one already recorded adds nothing. Both are common (every constructor
		// application of a long literal makes several), and are a fuck ton of work for the solver.
		if a.leq_rigid(b) || !self.constraint_seen.insert((a.clone(), b.clone())) {
			return Ok(());
		}
		self.constraints.push(LevelConstraint {
			lhs: a.clone(),
			rhs: b.clone(),
			why: why.to_string(),
		});
		Ok(())
	}

	/// drop the constraints and their duplicate-detection entries from `mark` on
	pub fn truncate_constraints(&mut self, mark: usize) {
		for c in self.constraints.drain(mark..) {
			self.constraint_seen.remove(&(c.lhs, c.rhs));
		}
	}

	/// take every constraint, clearing the duplicate-detection entries too
	pub fn take_constraints(&mut self) -> Vec<LevelConstraint> {
		self.constraint_seen.clear();
		std::mem::take(&mut self.constraints)
	}

	pub fn level_eq(&mut self, a: &Level, b: &Level) -> Res<()> {
		if !a.has_meta() && !b.has_meta() {
			if a == b || (a.leq_rigid(b) && b.leq_rigid(a)) {
				return Ok(());
			}
			return err(format!("universe levels {a} and {b} differ"));
		}
		self.level_leq(a, b, "equal levels")?;
		self.level_leq(b, a, "equal levels")
	}

	pub fn conv(&mut self, lvl: usize, a: &V, b: &V) -> Res<()> {
		let mark = self.constraints.len();
		match self.conv_plain(lvl, a, b) {
			Ok(()) => Ok(()),
			Err(e) => {
				self.truncate_constraints(mark);
				if self.hints.is_empty() {
					return Err(e);
				}
				let ra = self.rewrite(a, 8)?;
				let rb = self.rewrite(b, 8)?;
				match self.conv_plain(lvl, &ra, &rb) {
					Ok(()) => Ok(()),
					Err(_) => {
						self.truncate_constraints(mark);
						Err(e)
					}
				}
			}
		}
	}

	pub fn try_conv(&mut self, lvl: usize, a: &V, b: &V) -> bool {
		let mark = self.constraints.len();
		match self.conv_plain(lvl, a, b) {
			Ok(()) => true,
			Err(_) => {
				self.truncate_constraints(mark);
				false
			}
		}
	}

	/// `a` is usable where `b` is expected: conversion, with `Type l <= Type l'` when `l <= l'`
	pub fn subtype(&mut self, lvl: usize, a: &V, b: &V) -> Res<()> {
		if Rc::ptr_eq(a, b) {
			return Ok(());
		}
		let a = self.force(a)?;
		let b = self.force(b)?;
		match (&*a, &*b) {
			(Value::Type(l1), Value::Type(l2)) => self.level_leq(l1, l2, "cumulativity"),
			(Value::Pi(_, d1, c1), Value::Pi(_, d2, c2)) => {
				self.conv(lvl, d1, d2)?;
				let x = var(lvl);
				let (r1, r2) = (self.inst(c1, x.clone())?, self.inst(c2, x)?);
				self.subtype(lvl + 1, &r1, &r2)
			}
			_ => self.conv(lvl, &a, &b),
		}
	}

	fn mismatch<X>(&mut self, lvl: usize, a: &V, b: &V) -> Res<X> {
		let (sa, sb) = (self.show(lvl, a, &[]), self.show(lvl, b, &[]));
		err(format!("cannot convert `{sa}` with `{sb}`"))
	}

	fn conv_plain(&mut self, lvl: usize, a: &V, b: &V) -> Res<()> {
		self.tick()?;
		if Rc::ptr_eq(a, b) {
			return Ok(());
		}
		let a = self.force(a)?;
		let b = self.force(b)?;
		if Rc::ptr_eq(&a, &b) {
			return Ok(());
		}
		if self.is_arith(&a) && self.is_arith(&b) {
			return self.conv_nat(lvl, &a, &b);
		}
		match (&*a, &*b) {
			(Value::Type(l1), Value::Type(l2)) => self.level_eq(l1, l2),
			(Value::Pi(q1, d1, c1), Value::Pi(q2, d2, c2))
			| (Value::Sigma(q1, d1, c1), Value::Sigma(q2, d2, c2)) => {
				let _ = (q1, q2); // linear arrows are ordinary function types for type equality
				self.conv_plain(lvl, d1, d2)?;
				let x = var(lvl);
				let (r1, r2) = (self.inst(c1, x.clone())?, self.inst(c2, x)?);
				self.conv_plain(lvl + 1, &r1, &r2)
			}
			(Value::Lam(_, c1), Value::Lam(_, c2)) => {
				let x = var(lvl);
				let (r1, r2) = (self.inst(c1, x.clone())?, self.inst(c2, x)?);
				self.conv_plain(lvl + 1, &r1, &r2)
			}
			// eta for functions
			(Value::Lam(_, c), _) => {
				let x = var(lvl);
				let r1 = self.inst(c, x.clone())?;
				let r2 = self.apply(&b, x)?;
				self.conv_plain(lvl + 1, &r1, &r2)
			}
			(_, Value::Lam(_, c)) => {
				let x = var(lvl);
				let r2 = self.inst(c, x.clone())?;
				let r1 = self.apply(&a, x)?;
				self.conv_plain(lvl + 1, &r1, &r2)
			}
			(Value::Pair(a1, b1), Value::Pair(a2, b2)) => {
				self.conv_plain(lvl, a1, a2)?;
				self.conv_plain(lvl, b1, b2)
			}
			// eta for pairs
			(Value::Pair(a1, b1), _) => {
				let (f, s) = (self.fst(&b)?, self.snd(&b)?);
				self.conv_plain(lvl, a1, &f)?;
				self.conv_plain(lvl, b1, &s)
			}
			(_, Value::Pair(a2, b2)) => {
				let (f, s) = (self.fst(&a)?, self.snd(&a)?);
				self.conv_plain(lvl, &f, a2)?;
				self.conv_plain(lvl, &s, b2)
			}
			(Value::Lit(x), Value::Lit(y)) => {
				if x == y {
					Ok(())
				} else {
					self.mismatch(lvl, &a, &b)
				}
			}
			(Value::Data(n1, l1, a1), Value::Data(n2, l2, a2))
				if n1 == n2 && a1.len() == a2.len() =>
			{
				for (x, y) in l1.iter().zip(l2) {
					self.level_eq(x, y)?;
				}
				for (x, y) in a1.iter().zip(a2) {
					self.conv_plain(lvl, x, y)?;
				}
				Ok(())
			}
			(Value::Con(n1, i1, _, a1), Value::Con(n2, i2, _, a2))
				if n1 == n2 && i1 == i2 && a1.len() == a2.len() =>
			{
				for (x, y) in a1.iter().zip(a2) {
					self.conv_plain(lvl, x, y)?;
				}
				Ok(())
			}
			(Value::Neutral(h1, s1), Value::Neutral(h2, s2)) => {
				if self.heads_match(h1, h2) && s1.len() == s2.len() {
					let mark = self.constraints.len();
					match self.conv_heads_and_spines(lvl, h1, s1, h2, s2) {
						Ok(()) => return Ok(()),
						Err(e) => {
							self.truncate_constraints(mark);
							// a stuck case with unequal parts is a real mismatch
							if !matches!(h1, Head::Global(..)) {
								return Err(e);
							}
						}
					}
				}
				self.unfold_either(lvl, &a, &b)
			}
			(Value::Neutral(..), _) | (_, Value::Neutral(..)) => self.unfold_either(lvl, &a, &b),
			_ => self.mismatch(lvl, &a, &b),
		}
	}

	fn unfold_either(&mut self, lvl: usize, a: &V, b: &V) -> Res<()> {
		if let Value::Neutral(Head::Global(n, lv), sp) = &**a {
			if let Some(u) = self.unfold_raw(n, lv, sp)? {
				return self.conv_plain(lvl, &u, b);
			}
		}
		if let Value::Neutral(Head::Global(n, lv), sp) = &**b {
			if let Some(u) = self.unfold_raw(n, lv, sp)? {
				return self.conv_plain(lvl, a, &u);
			}
		}
		self.mismatch(lvl, a, b)
	}

	fn heads_match(&self, h1: &Head, h2: &Head) -> bool {
		match (h1, h2) {
			(Head::Var(a), Head::Var(b)) => a == b,
			(Head::Global(a, _), Head::Global(b, _)) => a == b,
			(Head::Meta(a), Head::Meta(b)) => a == b,
			(Head::Prim(a), Head::Prim(b)) => a == b,
			(Head::Pat(a), Head::Pat(b)) => a == b,
			(Head::Case(a), Head::Case(b)) => {
				a.data == b.data && a.branches.len() == b.branches.len()
			}
			_ => false,
		}
	}

	fn conv_heads_and_spines(
		&mut self,
		lvl: usize,
		h1: &Head,
		s1: &[Elim],
		h2: &Head,
		s2: &[Elim],
	) -> Res<()> {
		match (h1, h2) {
			(Head::Global(_, l1), Head::Global(_, l2)) => {
				// level arguments are compared up to inference, not structurally
				for (x, y) in l1.iter().zip(l2) {
					self.level_eq(x, y)?;
				}
			}
			(Head::Case(c1), Head::Case(c2)) => {
				self.conv_plain(lvl, &c1.scrut, &c2.scrut)?;
				for (b1, b2) in c1.branches.iter().zip(&c2.branches) {
					if b1.ctor != b2.ctor {
						return err("the two matches have different branches");
					}
					let n = self.field_count(&c1.data, b1.ctor);
					let (mut e1, mut e2) = (b1.env.clone(), b2.env.clone());
					for k in 0..n {
						e1 = e1.push(var(lvl + k));
						e2 = e2.push(var(lvl + k));
					}
					let (v1, v2) = (self.eval(&e1, &b1.body)?, self.eval(&e2, &b2.body)?);
					self.conv_plain(lvl + n, &v1, &v2)?;
				}
			}
			_ => {}
		}
		for (x, y) in s1.iter().zip(s2) {
			match (x, y) {
				(Elim::App(p), Elim::App(q)) => self.conv_plain(lvl, p, q)?,
				(Elim::Fst, Elim::Fst) | (Elim::Snd, Elim::Snd) => {}
				_ => return err("projections do not match"),
			}
		}
		Ok(())
	}

	/// a sum or product that is stuck
	pub fn is_add(&self, v: &V) -> bool {
		matches!(
			&**v,
			Value::Neutral(Head::Prim(Prim::NatAdd | Prim::NatMul), sp) if sp.len() == 2
		)
	}

	pub fn is_arith(&self, v: &V) -> bool {
		match &**v {
			Value::Lit(Lit::Nat(_)) => true,
			Value::Con(n, 1, _, a) => &**n == "Nat" && a.len() == 1,
			Value::Neutral(Head::Prim(Prim::NatAdd | Prim::NatMul), sp) => sp.len() == 2,
			_ => false,
		}
	}

	/// Offset unification: read both sides as polynomials, cancel the monomials they share
	/// (`n + 3 = k + 2` leaves `n + 1 = k`), and rebuild what is left when each side is a
	/// literal, an atom, or an atom plus a literal. `None` if it is not so simple.
	pub fn nat_residual(&mut self, lvl: usize, a: &V, b: &V) -> Res<Option<NatRes>> {
		let mut atoms: Vec<V> = Vec::new();
		let mut pa = self.to_poly(lvl, a, &mut atoms)?;
		let mut pb = self.to_poly(lvl, b, &mut atoms)?;
		let keys: Vec<Mono> = pa.keys().filter(|k| pb.contains_key(*k)).cloned().collect();
		for k in keys {
			let m = pa[&k].clone().min(pb[&k].clone());
			for p in [&mut pa, &mut pb] {
				let e = p.get_mut(&k).expect("a shared monomial");
				*e -= &m;
				if e.is_zero() {
					p.remove(&k);
				}
			}
		}
		let konst = |p: &Poly| p.get(&Vec::new()).cloned().unwrap_or_default();
		// a side that is zero cannot equal one that is at least 1
		for (x, y) in [(&pa, &pb), (&pb, &pa)] {
			if x.is_empty() && !konst(y).is_zero() {
				return Ok(Some(NatRes::Clash));
			}
		}
		if pa.is_empty() && pb.is_empty() {
			return Ok(Some(NatRes::Equal));
		}
		// `atom + k` (or `k`): the shape of an index
		let shape = |p: &Poly| -> Option<(Option<usize>, BigUint)> {
			let mut at = None;
			let mut c = BigUint::zero();
			for (m, n) in p {
				if m.is_empty() {
					c = n.clone();
				} else if m.len() == 1 && n == &BigUint::from(1u32) && at.is_none() {
					at = Some(m[0]);
				} else {
					return None;
				}
			}
			Some((at, c))
		};
		let (Some((aa, ca)), Some((ab, cb))) = (shape(&pa), shape(&pb)) else {
			return Ok(None);
		};
		if aa.is_none() && ab.is_none() {
			return Ok(Some(NatRes::Clash));
		}
		let m = ca.clone().min(cb.clone());
		let build = |at: Option<usize>, c: BigUint| -> V {
			let c = super::nbe::lit_nat(c);
			match at {
				None => c,
				Some(i) if c.is_zero_lit() => atoms[i].clone(),
				Some(i) => Rc::new(Value::Neutral(
					Head::Prim(Prim::NatAdd),
					vec![Elim::App(atoms[i].clone()), Elim::App(c)],
				)),
			}
		};
		let (l, r) = (build(aa, ca - &m), build(ab, cb - &m));
		Ok(Some(NatRes::Residual(l, r)))
	}

	fn conv_nat(&mut self, lvl: usize, a: &V, b: &V) -> Res<()> {
		let mut atoms: Vec<V> = Vec::new();
		let pa = self.to_poly(lvl, a, &mut atoms)?;
		let pb = self.to_poly(lvl, b, &mut atoms)?;
		if pa == pb {
			Ok(())
		} else {
			self.mismatch(lvl, a, b)
		}
	}

	fn to_poly(&mut self, lvl: usize, v: &V, atoms: &mut Vec<V>) -> Res<Poly> {
		self.tick()?;
		let v = self.force(v)?;
		match &*v {
			Value::Lit(Lit::Nat(n)) => {
				let mut p = Poly::new();
				if !n.is_zero() {
					p.insert(Vec::new(), n.clone());
				}
				Ok(p)
			}
			Value::Con(n, 1, _, a) if &**n == "Nat" && a.len() == 1 => {
				let mut p = self.to_poly(lvl, &a[0], atoms)?;
				poly_add_into(&mut p, &Poly::from([(Vec::new(), BigUint::from(1u32))]));
				Ok(p)
			}
			Value::Neutral(Head::Prim(op @ (Prim::NatAdd | Prim::NatMul)), sp) if sp.len() == 2 => {
				let (Elim::App(x), Elim::App(y)) = (&sp[0], &sp[1]) else {
					return err("malformed primitive");
				};
				let (px, py) = (self.to_poly(lvl, x, atoms)?, self.to_poly(lvl, y, atoms)?);
				if *op == Prim::NatAdd {
					let mut p = px;
					poly_add_into(&mut p, &py);
					Ok(p)
				} else {
					Ok(poly_mul(&px, &py))
				}
			}
			_ => {
				let mut idx = None;
				for (i, at) in atoms.clone().iter().enumerate() {
					if self.try_conv(lvl, at, &v) {
						idx = Some(i);
						break;
					}
				}
				let i = match idx {
					Some(i) => i,
					None => {
						atoms.push(v.clone());
						atoms.len() - 1
					}
				};
				Ok(Poly::from([(vec![i], BigUint::from(1u32))]))
			}
		}
	}

	/// Turn a proof of `Π xs. Equal A l r` (given its type) into a rewrite rule `l -> r`.
	pub fn make_hint(&mut self, lvl: usize, ty: &V) -> Res<Hint> {
		let mut ty = self.force(ty)?;
		let mut nvars = 0;
		loop {
			let t = self.force(&ty)?;
			match &*t {
				Value::Pi(_, _, c) => {
					let pat = Rc::new(Value::Neutral(Head::Pat(nvars), Vec::new()));
					nvars += 1;
					ty = self.inst(c, pat)?;
				}
				Value::Data(n, _, args) if &**n == "Equal" && args.len() == 3 => {
					let (lhs, rhs) = (args[1].clone(), args[2].clone());
					if matches!(&*self.force(&lhs)?, Value::Neutral(Head::Pat(_), sp) if sp.is_empty())
					{
						return err(
							"a hint whose left side is a bare variable would rewrite everything",
						);
					}
					let _ = lvl;
					return Ok(Hint { nvars, lhs, rhs });
				}
				_ => {
					return err(
						"a hint must prove an equation `Equal A l r`, possibly under binders",
					);
				}
			}
		}
	}

	fn rewrite(&mut self, v: &V, fuel: u32) -> Res<V> {
		if fuel == 0 {
			return Ok(v.clone());
		}
		self.tick()?;
		let v = self.force(v)?;
		let v2 = match &*v {
			Value::Neutral(h, sp) => {
				let mut sp2 = Vec::new();
				for e in sp {
					sp2.push(match e {
						Elim::App(a) => Elim::App(self.rewrite(a, fuel)?),
						other => other.clone(),
					});
				}
				let head = Rc::new(Value::Neutral(h.clone(), Vec::new()));
				self.apply_spine(head, &sp2)?
			}
			Value::Con(n, i, lv, args) => {
				let mut a2 = Vec::new();
				for a in args {
					a2.push(self.rewrite(a, fuel)?);
				}
				self.mk_con(n, *i, lv.clone(), a2)?
			}
			Value::Pair(a, b) => {
				Rc::new(Value::Pair(self.rewrite(a, fuel)?, self.rewrite(b, fuel)?))
			}
			Value::Data(n, lv, args) => {
				let mut a2 = Vec::new();
				for a in args {
					a2.push(self.rewrite(a, fuel)?);
				}
				Rc::new(Value::Data(n.clone(), lv.clone(), a2))
			}
			_ => v.clone(),
		};
		for h in self.hints.clone() {
			let mut binds: Vec<Option<V>> = vec![None; h.nvars];
			if self.match_pat(&h.lhs, &v2, &mut binds)? {
				if binds.iter().any(|b| b.is_none()) {
					continue;
				}
				let rhs = self.subst_pats(&h.rhs, &binds)?;
				return self.rewrite(&rhs, fuel - 1);
			}
		}
		Ok(v2)
	}

	fn match_pat(&mut self, p: &V, v: &V, binds: &mut Vec<Option<V>>) -> Res<bool> {
		self.tick()?;
		let v = self.force(v)?;
		match &**p {
			Value::Neutral(Head::Pat(k), sp) if sp.is_empty() => match binds[*k].clone() {
				Some(prev) => Ok(self.try_conv(0, &prev, &v)),
				None => {
					binds[*k] = Some(v);
					Ok(true)
				}
			},
			Value::Neutral(h, sp) => {
				let Value::Neutral(h2, sp2) = &*v else {
					return Ok(false);
				};
				if !self.heads_match_syntactic(h, h2) || sp.len() != sp2.len() {
					return Ok(false);
				}
				for (x, y) in sp.iter().zip(sp2) {
					match (x, y) {
						(Elim::App(a), Elim::App(b)) => {
							if !self.match_pat(a, b, binds)? {
								return Ok(false);
							}
						}
						(Elim::Fst, Elim::Fst) | (Elim::Snd, Elim::Snd) => {}
						_ => return Ok(false),
					}
				}
				Ok(true)
			}
			Value::Con(n, i, _, args) => {
				// a literal is `Succ` of its predecessor
				let v = match &*v {
					Value::Lit(Lit::Nat(k)) if &**n == "Nat" && *i == 1 && !k.is_zero() => {
						Rc::new(Value::Con(
							n.clone(),
							1,
							Vec::new(),
							vec![super::nbe::lit_nat(k - 1u32)],
						))
					}
					_ => v.clone(),
				};
				let Value::Con(n2, i2, _, args2) = &*v else {
					return Ok(false);
				};
				if n != n2 || i != i2 || args.len() != args2.len() {
					return Ok(false);
				}
				for (a, b) in args.iter().zip(args2) {
					if !self.match_pat(a, b, binds)? {
						return Ok(false);
					}
				}
				Ok(true)
			}
			Value::Pair(a, b) => {
				let Value::Pair(a2, b2) = &*v else {
					return Ok(false);
				};
				Ok(self.match_pat(a, a2, binds)? && self.match_pat(b, b2, binds)?)
			}
			_ => Ok(self.try_conv(0, p, &v)),
		}
	}

	fn heads_match_syntactic(&self, h1: &Head, h2: &Head) -> bool {
		match (h1, h2) {
			(Head::Case(_), _) | (_, Head::Case(_)) => false,
			_ => self.heads_match(h1, h2),
		}
	}

	fn subst_pats(&mut self, v: &V, binds: &[Option<V>]) -> Res<V> {
		self.tick()?;
		Ok(match &**v {
			Value::Neutral(Head::Pat(k), sp) => {
				let b = binds[*k]
					.clone()
					.ok_or_else(|| super::KernelError("unbound pattern variable".into()))?;
				let sp2 = self.subst_spine(sp, binds)?;
				self.apply_spine(b, &sp2)?
			}
			Value::Neutral(h, sp) => {
				let sp2 = self.subst_spine(sp, binds)?;
				let head = Rc::new(Value::Neutral(h.clone(), Vec::new()));
				self.apply_spine(head, &sp2)?
			}
			Value::Con(n, i, lv, args) => {
				let mut a2 = Vec::new();
				for a in args {
					a2.push(self.subst_pats(a, binds)?);
				}
				self.mk_con(n, *i, lv.clone(), a2)?
			}
			Value::Data(n, lv, args) => {
				let mut a2 = Vec::new();
				for a in args {
					a2.push(self.subst_pats(a, binds)?);
				}
				Rc::new(Value::Data(n.clone(), lv.clone(), a2))
			}
			Value::Pair(a, b) => Rc::new(Value::Pair(
				self.subst_pats(a, binds)?,
				self.subst_pats(b, binds)?,
			)),
			_ => v.clone(),
		})
	}

	fn subst_spine(&mut self, sp: &[Elim], binds: &[Option<V>]) -> Res<Vec<Elim>> {
		let mut out = Vec::new();
		for e in sp {
			out.push(match e {
				Elim::App(a) => Elim::App(self.subst_pats(a, binds)?),
				other => other.clone(),
			});
		}
		Ok(out)
	}

	/// Unify two values. Solving a variable refines it for the branch (pushed on the
	/// refinement stack, the caller truncates the stack when the branch is done). same
	/// constructors decompose. different constructors or literals clash (impossible). a
	/// variable occurring under constructors in its own solution is a cycle (impossible).
	/// identical sides are deleted (K). anything else is stuck.
	pub fn unify(&mut self, lvl: usize, a: &V, b: &V) -> Res<Unif> {
		self.tick()?;
		let a = self.force(a)?;
		let b = self.force(b)?;
		if self.try_conv(lvl, &a, &b) {
			return Ok(Unif::Ok);
		}
		match (&*a, &*b) {
			(Value::Neutral(Head::Var(l1), s1), Value::Neutral(Head::Var(l2), s2))
				if s1.is_empty() && s2.is_empty() =>
			{
				// refine the later variable to the earlier one
				let (hi, lo) = if l1 > l2 { (*l1, &b) } else { (*l2, &a) };
				self.refinements.push((hi, lo.clone()));
				Ok(Unif::Ok)
			}
			(Value::Neutral(Head::Var(l), sp), _) if sp.is_empty() => self.solve_var(*l, &b),
			(_, Value::Neutral(Head::Var(l), sp)) if sp.is_empty() => self.solve_var(*l, &a),
			(Value::Con(n1, i1, _, a1), Value::Con(n2, i2, _, a2)) => {
				if n1 == n2 && i1 == i2 && a1.len() == a2.len() {
					self.unify_all(lvl, a1, a2)
				} else {
					Ok(Unif::Clash)
				}
			}
			// offset arithmetic: `n + 1 = Succ m`, `0 = n + 1`, `n + 2 = k + 1`
			_ if (self.is_add(&a) || self.is_add(&b)) && self.is_arith(&a) && self.is_arith(&b) => {
				match self.nat_residual(lvl, &a, &b)? {
					Some(NatRes::Equal) => Ok(Unif::Ok),
					Some(NatRes::Clash) => Ok(Unif::Clash),
					Some(NatRes::Residual(x, y)) => self.unify(lvl, &x, &y),
					None => {
						let (sa, sb) = (self.show(lvl, &a, &[]), self.show(lvl, &b, &[]));
						Ok(Unif::Stuck(format!(
							"cannot decide whether `{sa}` and `{sb}` are equal"
						)))
					}
				}
			}
			(Value::Lit(Lit::Nat(n)), Value::Con(c, 1, _, args))
			| (Value::Con(c, 1, _, args), Value::Lit(Lit::Nat(n)))
				if &**c == "Nat" && args.len() == 1 =>
			{
				if n.is_zero() {
					Ok(Unif::Clash)
				} else {
					let pred = super::nbe::lit_nat(n - 1u32);
					self.unify(lvl, &pred, &args[0])
				}
			}
			(Value::Lit(_), Value::Lit(_))
			| (Value::Lit(_), Value::Con(..))
			| (Value::Con(..), Value::Lit(_)) => Ok(Unif::Clash),
			(Value::Pair(a1, b1), Value::Pair(a2, b2)) => {
				match self.unify(lvl, a1, a2)? {
					Unif::Ok => {}
					other => return Ok(other),
				}
				self.unify(lvl, b1, b2)
			}
			(Value::Data(n1, _, a1), Value::Data(n2, _, a2)) => {
				if n1 == n2 && a1.len() == a2.len() {
					self.unify_all(lvl, a1, a2)
				} else {
					Ok(Unif::Clash)
				}
			}
			(Value::Type(_), Value::Data(..))
			| (Value::Data(..), Value::Type(_))
			| (Value::Type(_), Value::Type(_)) => Ok(Unif::Clash),
			_ => {
				let (sa, sb) = (self.show(lvl, &a, &[]), self.show(lvl, &b, &[]));
				Ok(Unif::Stuck(format!(
					"cannot decide whether `{sa}` and `{sb}` are equal"
				)))
			}
		}
	}

	pub fn unify_all(&mut self, lvl: usize, xs: &[V], ys: &[V]) -> Res<Unif> {
		for (x, y) in xs.iter().zip(ys) {
			match self.unify(lvl, x, y)? {
				Unif::Ok => {}
				other => return Ok(other),
			}
		}
		Ok(Unif::Ok)
	}

	fn solve_var(&mut self, l: usize, v: &V) -> Res<Unif> {
		match self.occurs(l, v, true)? {
			None => {
				self.refinements.push((l, v.clone()));
				Ok(Unif::Ok)
			}
			// under constructors only: `x = S x` has no solution
			Some(true) => Ok(Unif::Clash),
			Some(false) => Ok(Unif::Stuck(
				"a variable occurs inside a computation in its own solution".to_string(),
			)),
		}
	}

	/// `Some(true)` if `l` occurs only under constructors, `Some(false)` if it also occurs
	/// somewhere else (inside a stuck computation), `None` if it doesn't occur
	fn occurs(&mut self, l: usize, v: &V, strict: bool) -> Res<Option<bool>> {
		self.tick()?;
		let v = self.force(v)?;
		let mut found: Option<bool> = None;
		let mut note = |s: bool| found = Some(found.unwrap_or(true) && s);
		match &*v {
			Value::Neutral(Head::Var(l2), sp) if sp.is_empty() => {
				if *l2 == l {
					note(strict);
				}
			}
			Value::Neutral(h, sp) => {
				if let Head::Var(l2) = h
					&& *l2 == l
				{
					note(false);
				}
				for e in sp {
					if let Elim::App(a) = e
						&& let Some(s) = self.occurs(l, a, false)?
					{
						note(s);
					}
				}
			}
			Value::Con(_, _, _, args) | Value::Data(_, _, args) => {
				for a in args {
					if let Some(s) = self.occurs(l, a, strict)? {
						note(s);
					}
				}
			}
			Value::Pair(a, b) => {
				for x in [a, b] {
					if let Some(s) = self.occurs(l, x, strict)? {
						note(s);
					}
				}
			}
			_ => {}
		}
		Ok(found)
	}
}

trait ZeroLit {
	fn is_zero_lit(&self) -> bool;
}

impl ZeroLit for V {
	fn is_zero_lit(&self) -> bool {
		matches!(&**self, Value::Lit(Lit::Nat(n)) if n.is_zero())
	}
}

fn poly_add_into(p: &mut Poly, q: &Poly) {
	for (m, c) in q {
		*p.entry(m.clone()).or_insert_with(BigUint::zero) += c;
	}
}

fn poly_mul(p: &Poly, q: &Poly) -> Poly {
	let mut out = Poly::new();
	for (m1, c1) in p {
		for (m2, c2) in q {
			let mut m = m1.clone();
			m.extend(m2.iter().copied());
			m.sort_unstable();
			*out.entry(m).or_insert_with(BigUint::zero) += c1 * c2;
		}
	}
	out
}
