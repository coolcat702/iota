//! Unification
//!
//! * Miller pattern unification with a partial renaming, and pruning of metavariables whose
//!   spines mention variables out of scope
//! * first-order approximation (`?f ?a =?= List Int`) only against *rigid* heads: against a
//!   flexible head it is wrong (it forces `?x` to the identity)
//! * for flex-flex, the side whose spine is a pattern is solved
//! * arithmetic cancellation (`Succ ?n =?= 3`, `?n + 2 =?= 5`)
//! * spines are inspected as written: a variable that a `Split` branch refined is still a
//!   variable, so it counts as one in a pattern
//! * a constraint that cannot be decided yet is postponed and retried.

use super::{ER, Elab, ElabError, ErrKind, Postponed};
use crate::dtt::level::Level;
use crate::dtt::nbe::{Elim, Env, Head, StuckCase, V, Value, var};
use crate::dtt::term::{Lit, Name, Prim, Qty, T, Term};
use num_bigint::BigUint;
use num_traits::Zero;
use std::collections::HashMap;
use std::rc::Rc;

struct PRen {
	occ: usize,
	/// depth of the solution's context (the spine length, plus binders entered)
	dom: usize,
	/// depth of the right-hand side's context
	cod: usize,
	ren: HashMap<usize, usize>,
}

fn lit_nat(n: BigUint) -> V {
	Rc::new(Value::Lit(Lit::Nat(n)))
}

impl Elab {
	/// follow solved metavariables only (not refinements)
	pub fn force_meta(&mut self, v: &V) -> ER<V> {
		let mut v = v.clone();
		loop {
			let next = match &*v {
				Value::Neutral(Head::Meta(m), sp) => {
					self.k.metas[*m].sol.clone().map(|s| (s, sp.clone()))
				}
				_ => None,
			};
			match next {
				Some((s, sp)) => v = self.k.apply_spine(s, &sp)?,
				None => return Ok(v),
			}
		}
	}

	fn mismatch(&mut self, d: usize, a: &V, b: &V) -> ElabError {
		if self.quiet_unify {
			return ElabError::new("cannot unify");
		}
		let (sa, sb) = (self.k.show(d, a, &[]), self.k.show(d, b, &[]));
		ElabError::new(format!("cannot unify `{sa}` with `{sb}`"))
	}

	/// Like `unify`, but for a speculative check whose error is discarded: a failure does
	/// not format the two values (which can be huge).
	pub fn unify_probe(&mut self, d: usize, a: &V, b: &V) -> bool {
		let saved = self.quiet_unify;
		self.quiet_unify = true;
		let r = self.unify(d, a, b);
		self.quiet_unify = saved;
		r.is_ok()
	}

	pub fn unify(&mut self, d: usize, a: &V, b: &V) -> ER<()> {
		self.k.tick()?;
		if Rc::ptr_eq(a, b) {
			return Ok(());
		}
		let a = self.k.force(a)?;
		let b = self.k.force(b)?;
		if Rc::ptr_eq(&a, &b) {
			return Ok(());
		}
		match (&*a, &*b) {
			(Value::Neutral(Head::Meta(m1), s1), Value::Neutral(Head::Meta(m2), s2))
				if m1 == m2 =>
			{
				self.flex_same(d, *m1, s1, s2, &a, &b)
			}
			(Value::Neutral(Head::Meta(m1), s1), Value::Neutral(Head::Meta(_), _)) => {
				let mark = self.mark();
				match self.solve_flex(d, *m1, s1, &b, &a) {
					Ok(()) => Ok(()),
					Err(e) if e.kind != ErrKind::General => {
						self.rollback(mark);
						let Value::Neutral(Head::Meta(m2), s2) = &*b else {
							unreachable!()
						};
						self.solve_flex(d, *m2, s2, &a, &b)
					}
					Err(e) => Err(e),
				}
			}
			(Value::Neutral(Head::Meta(m), sp), _) => self.solve_flex(d, *m, sp, &b, &a),
			(_, Value::Neutral(Head::Meta(m), sp)) => self.solve_flex(d, *m, sp, &a, &b),
			_ => self.unify_rigid(d, &a, &b),
		}
	}

	fn unify_rigid(&mut self, d: usize, a: &V, b: &V) -> ER<()> {
		match (&**a, &**b) {
			(Value::Type(l1), Value::Type(l2)) => Ok(self.k.level_eq(l1, l2)?),
			(Value::Pi(_, d1, c1), Value::Pi(_, d2, c2))
			| (Value::Sigma(_, d1, c1), Value::Sigma(_, d2, c2)) => {
				self.unify(d, d1, d2)?;
				let x = var(d);
				let (r1, r2) = (self.k.inst(c1, x.clone())?, self.k.inst(c2, x)?);
				self.unify(d + 1, &r1, &r2)
			}
			(Value::Lam(_, c1), Value::Lam(_, c2)) => {
				let x = var(d);
				let (r1, r2) = (self.k.inst(c1, x.clone())?, self.k.inst(c2, x)?);
				self.unify(d + 1, &r1, &r2)
			}
			(Value::Lam(_, c), _) => {
				let x = var(d);
				let r1 = self.k.inst(c, x.clone())?;
				let r2 = self.k.apply(b, x)?;
				self.unify(d + 1, &r1, &r2)
			}
			(_, Value::Lam(_, c)) => {
				let x = var(d);
				let r2 = self.k.inst(c, x.clone())?;
				let r1 = self.k.apply(a, x)?;
				self.unify(d + 1, &r1, &r2)
			}
			(Value::Pair(a1, b1), Value::Pair(a2, b2)) => {
				self.unify(d, a1, a2)?;
				self.unify(d, b1, b2)
			}
			(Value::Pair(a1, b1), _) => {
				let (f, s) = (self.k.fst(b)?, self.k.snd(b)?);
				self.unify(d, a1, &f)?;
				self.unify(d, b1, &s)
			}
			(_, Value::Pair(a2, b2)) => {
				let (f, s) = (self.k.fst(a)?, self.k.snd(a)?);
				self.unify(d, &f, a2)?;
				self.unify(d, &s, b2)
			}
			(Value::Lit(x), Value::Lit(y)) if x == y => Ok(()),
			(Value::Data(n1, l1, a1), Value::Data(n2, l2, a2))
				if n1 == n2 && a1.len() == a2.len() =>
			{
				for (x, y) in l1.iter().zip(l2) {
					self.k.level_eq(x, y)?;
				}
				for (x, y) in a1.iter().zip(a2) {
					self.unify(d, x, y)?;
				}
				Ok(())
			}
			(Value::Con(n1, i1, _, a1), Value::Con(n2, i2, _, a2))
				if n1 == n2 && i1 == i2 && a1.len() == a2.len() =>
			{
				for (x, y) in a1.iter().zip(a2) {
					self.unify(d, x, y)?;
				}
				Ok(())
			}
			// offset arithmetic: `?n + 1 =?= Succ k`, `?n + 3 =?= k + 2`, `?n + 2 =?= 5`: cancel what
			// the sides share and unify what is left
			_ if (self.k.is_add(a) || self.k.is_add(b))
				&& self.k.is_arith(a)
				&& self.k.is_arith(b)
				&& self.offset_unify(d, a, b)? =>
			{
				Ok(())
			}
			// arithmetic cancellation: Succ ?n =?= 3, ?n + 2 =?= 5
			(Value::Lit(Lit::Nat(n)), Value::Con(c, 1, _, args))
			| (Value::Con(c, 1, _, args), Value::Lit(Lit::Nat(n)))
				if &**c == "Nat" && args.len() == 1 && !n.is_zero() =>
			{
				self.unify(d, &lit_nat(n - 1u32), &args[0])
			}
			(Value::Lit(Lit::Nat(n)), Value::Neutral(Head::Prim(Prim::NatAdd), sp))
			| (Value::Neutral(Head::Prim(Prim::NatAdd), sp), Value::Lit(Lit::Nat(n)))
				if self.cancel_add(d, n, sp)?.is_some() =>
			{
				let (x, rest) = self.cancel_add(d, n, sp)?.unwrap();
				self.unify(d, &x, &rest)
			}
			(Value::Neutral(h1, s1), Value::Neutral(h2, s2)) => {
				self.unify_neutral(d, a, b, h1, s1, h2, s2)
			}
			(Value::Neutral(Head::Global(..), _), _) | (_, Value::Neutral(Head::Global(..), _)) => {
				self.unfold_unify(d, a, b)
			}
			_ => self.finish_conv(d, a, b),
		}
	}

	/// Cancel the monomials the two sides of a Nat equation share and unify the remainders.
	/// `false` if the equation is not of the simple shape (nothing was done then).
	fn offset_unify(&mut self, d: usize, a: &V, b: &V) -> ER<bool> {
		use crate::dtt::conv::NatRes;
		match self.k.nat_residual(d, a, b)? {
			None => Ok(false),
			Some(NatRes::Equal) => Ok(true),
			Some(NatRes::Clash) => Err(self.mismatch(d, a, b)),
			Some(NatRes::Residual(x, y)) => {
				self.unify(d, &x, &y)?;
				Ok(true)
			}
		}
	}

	/// `n =?= x + k` with `n >= k` literal: `x =?= n - k`
	fn cancel_add(&mut self, _d: usize, n: &BigUint, sp: &[Elim]) -> ER<Option<(V, V)>> {
		if sp.len() != 2 {
			return Ok(None);
		}
		let (Elim::App(x), Elim::App(y)) = (&sp[0], &sp[1]) else {
			return Ok(None);
		};
		let y = self.k.force(y)?;
		if let Value::Lit(Lit::Nat(k)) = &*y {
			if n >= k {
				return Ok(Some((x.clone(), lit_nat(n - k))));
			}
		}
		Ok(None)
	}

	fn unify_neutral(
		&mut self,
		d: usize,
		a: &V,
		b: &V,
		h1: &Head,
		s1: &[Elim],
		h2: &Head,
		s2: &[Elim],
	) -> ER<()> {
		let same_head = match (h1, h2) {
			(Head::Var(x), Head::Var(y)) => x == y,
			(Head::Global(x, _), Head::Global(y, _)) => x == y,
			(Head::Prim(x), Head::Prim(y)) => x == y,
			(Head::Case(x), Head::Case(y)) => {
				x.data == y.data && x.branches.len() == y.branches.len()
			}
			_ => false,
		};
		if same_head && s1.len() == s2.len() {
			let mark = self.mark();
			let r = (|| -> ER<()> {
				if let (Head::Global(_, l1), Head::Global(_, l2)) = (h1, h2) {
					for (x, y) in l1.iter().zip(l2) {
						self.k.level_eq(x, y)?;
					}
				}
				// two stuck matches are the same only if they scrutinize the same value
				// and agree branch by branch; unifying the branch bodies is what solves
				// metavariables that sit in a stuck type-level function (`Fn ?as ?b`)
				if let (Head::Case(c1), Head::Case(c2)) = (h1, h2) {
					self.unify_cases(d, c1, c2)?;
				}
				for (x, y) in s1.iter().zip(s2) {
					match (x, y) {
						(Elim::App(p), Elim::App(q)) => self.unify(d, p, q)?,
						(Elim::Fst, Elim::Fst) | (Elim::Snd, Elim::Snd) => {}
						_ => return Err(ElabError::new("projections do not match")),
					}
				}
				Ok(())
			})();
			match r {
				Ok(()) => return Ok(()),
				Err(e) => {
					self.rollback(mark);
					if !matches!(h1, Head::Global(..)) && !matches!(h1, Head::Prim(_)) {
						return Err(e);
					}
				}
			}
		}
		if matches!(h1, Head::Global(..)) || matches!(h2, Head::Global(..)) {
			return self.unfold_unify(d, a, b);
		}
		self.finish_conv(d, a, b)
	}

	fn unify_cases(&mut self, d: usize, c1: &StuckCase, c2: &StuckCase) -> ER<()> {
		self.unify(d, &c1.scrut, &c2.scrut)?;
		for (b1, b2) in c1.branches.iter().zip(&c2.branches) {
			if b1.ctor != b2.ctor {
				return Err(ElabError::new("the two matches have different branches"));
			}
			let n = self.k.field_count(&c1.data, b1.ctor);
			let (mut e1, mut e2) = (b1.env.clone(), b2.env.clone());
			for k in 0..n {
				e1 = e1.push(var(d + k));
				e2 = e2.push(var(d + k));
			}
			let (v1, v2) = (self.k.eval(&e1, &b1.body)?, self.k.eval(&e2, &b2.body)?);
			self.unify(d + n, &v1, &v2)?;
		}
		Ok(())
	}

	fn unfold_unify(&mut self, d: usize, a: &V, b: &V) -> ER<()> {
		if let Value::Neutral(Head::Global(n, lv), sp) = &**a {
			if let Some(u) = self.k.unfold_raw(n, lv, sp)? {
				return self.unify(d, &u, b);
			}
		}
		if let Value::Neutral(Head::Global(n, lv), sp) = &**b {
			if let Some(u) = self.k.unfold_raw(n, lv, sp)? {
				return self.unify(d, a, &u);
			}
		}
		self.finish_conv(d, a, b)
	}

	/// last resort: kernel conversion (Nat polynomials, eta), which has no metavariables
	fn finish_conv(&mut self, d: usize, a: &V, b: &V) -> ER<()> {
		if self.k.try_conv(d, a, b) {
			return Ok(());
		}
		// a stuck computation (a primitive, a definition, a match) that still mentions
		// unsolved metavariables may become decidable once they are solved
		let sa = self.is_stuck_neutral(a) && self.stuck_with_metas(a)?;
		let sb = self.is_stuck_neutral(b) && self.stuck_with_metas(b)?;
		if sa || sb {
			self.postponed.push(Postponed {
				depth: d,
				a: a.clone(),
				b: b.clone(),
			});
			return Ok(());
		}
		Err(self.mismatch(d, a, b))
	}

	/// a neutral value whose head is a primitive, definition or match (not a variable)
	fn is_stuck_neutral(&self, v: &V) -> bool {
		matches!(
			&**v,
			Value::Neutral(Head::Prim(_) | Head::Global(..) | Head::Case(_), _)
		)
	}

	fn stuck_with_metas(&mut self, v: &V) -> ER<bool> {
		fn go(this: &mut Elab, v: &V, depth: u32) -> ER<bool> {
			if depth > 8 {
				return Ok(false);
			}
			let v = this.force_meta(v)?;
			Ok(match &*v {
				Value::Neutral(Head::Meta(_), _) => true,
				Value::Neutral(h, sp) => {
					// a stuck match waits on its scrutinee
					if let Head::Case(sc) = h {
						if go(this, &sc.scrut, depth + 1)? {
							return Ok(true);
						}
					}
					for e in sp {
						if let Elim::App(a) = e {
							if go(this, a, depth + 1)? {
								return Ok(true);
							}
						}
					}
					false
				}
				Value::Con(_, _, _, args) | Value::Data(_, _, args) => {
					for a in args {
						if go(this, a, depth + 1)? {
							return Ok(true);
						}
					}
					false
				}
				_ => false,
			})
		}
		go(self, v, 0)
	}

	/// the variables of a spine, if it is a pattern: distinct variables
	fn pattern_vars(&mut self, sp: &[Elim]) -> ER<Option<Vec<usize>>> {
		let mut vs: Vec<usize> = Vec::new();
		for e in sp {
			let Elim::App(v) = e else { return Ok(None) };
			// as written: a refined variable is still a variable
			let v = self.force_meta(v)?;
			match &*v {
				Value::Neutral(Head::Var(l), s) if s.is_empty() && !vs.contains(l) => vs.push(*l),
				_ => return Ok(None),
			}
		}
		Ok(Some(vs))
	}

	fn flex_same(&mut self, d: usize, m: usize, s1: &[Elim], s2: &[Elim], a: &V, b: &V) -> ER<()> {
		if s1.len() != s2.len() {
			return Err(self.mismatch(d, a, b));
		}
		let (p1, p2) = (self.pattern_vars(s1)?, self.pattern_vars(s2)?);
		let (Some(p1), Some(p2)) = (p1, p2) else {
			// ?m a =?= ?m b with non-patterns: decide later
			self.postponed.push(Postponed {
				depth: d,
				a: a.clone(),
				b: b.clone(),
			});
			return Ok(());
		};
		if p1 == p2 {
			return Ok(());
		}
		// keep only the positions where both sides agree: ?m := \xs. ?m' (kept xs)
		let kept: Vec<usize> = (0..p1.len()).filter(|i| p1[*i] == p2[*i]).collect();
		self.solve_with_kept(m, p1.len(), &kept);
		Ok(())
	}

	/// ?m := \x1..xn. ?m' x_kept
	fn solve_with_kept(&mut self, m: usize, n: usize, kept: &[usize]) -> usize {
		let m2 = self.k.metas.len();
		self.k.metas.push(crate::dtt::MetaEntry {
			ty: Rc::new(Value::Type(Level::zero())),
			sol: None,
		});
		self.meta_spans.push(self.cur_span);
		let mut body: T = Rc::new(Term::Meta(m2));
		for i in kept {
			body = Rc::new(Term::App(body, Term::var(n - 1 - i)));
		}
		let mut t = body;
		for _ in 0..n {
			t = Rc::new(Term::Lam(Qty::Many, "x".into(), t));
		}
		let sol = self
			.k
			.eval(&Env::new(vec![]), &t)
			.expect("a lambda over a metavariable evaluates");
		self.set_solution(m, sol);
		m2
	}

	/// `?m sp =?= rhs`, where `flex` is the whole left side
	fn solve_flex(&mut self, d: usize, m: usize, sp: &[Elim], rhs: &V, flex: &V) -> ER<()> {
		match self.pattern_vars(sp)? {
			Some(vars) => self.solve_pattern(d, m, &vars, rhs),
			None => self.solve_nonpattern(d, m, sp, rhs, flex),
		}
	}

	fn solve_pattern(&mut self, d: usize, m: usize, vars: &[usize], rhs: &V) -> ER<()> {
		let mut pr = PRen {
			occ: m,
			dom: vars.len(),
			cod: d,
			ren: vars.iter().enumerate().map(|(i, l)| (*l, i)).collect(),
		};
		let body = self.rename(&mut pr, rhs)?;
		let mut t = body;
		for _ in 0..vars.len() {
			t = Rc::new(Term::Lam(Qty::Many, "x".into(), t));
		}
		let sol = self.k.eval(&Env::new(vec![]), &t)?;
		self.set_solution(m, sol);
		Ok(())
	}

	/// A spine that is not a pattern. First-order approximation, against a rigid head only:
	/// `?m xs a1..ak =?= H b1..bn` solves `a_i =?= b_(n-k+i)` and `?m xs =?= H b1..b(n-k)`.
	fn solve_nonpattern(&mut self, d: usize, m: usize, sp: &[Elim], rhs: &V, flex: &V) -> ER<()> {
		// the longest pattern prefix
		let mut prefix: Vec<usize> = Vec::new();
		let mut i = 0;
		while i < sp.len() {
			let Elim::App(v) = &sp[i] else { break };
			let v = self.force_meta(v)?;
			match &*v {
				Value::Neutral(Head::Var(l), s) if s.is_empty() && !prefix.contains(l) => {
					prefix.push(*l)
				}
				_ => break,
			}
			i += 1;
		}
		let rest = &sp[i..];
		let mut rest_vals = Vec::new();
		for e in rest {
			match e {
				Elim::App(v) => rest_vals.push(v.clone()),
				_ => return self.postpone(d, flex, rhs),
			}
		}
		let k = rest_vals.len();
		let rhs = self.k.force(rhs)?;
		let split: Option<(V, Vec<V>)> = match &*rhs {
			Value::Data(n, lv, args) if args.len() >= k => {
				let at = args.len() - k;
				Some((
					Rc::new(Value::Data(n.clone(), lv.clone(), args[..at].to_vec())),
					args[at..].to_vec(),
				))
			}
			Value::Con(n, c, lv, args) if args.len() >= k => {
				let at = args.len() - k;
				Some((
					Rc::new(Value::Con(n.clone(), *c, lv.clone(), args[..at].to_vec())),
					args[at..].to_vec(),
				))
			}
			Value::Neutral(h, sp2)
				if !matches!(h, Head::Meta(_) | Head::Case(_) | Head::Pat(_))
					&& sp2.len() >= k
					&& sp2.iter().all(|e| matches!(e, Elim::App(_))) =>
			{
				let at = sp2.len() - k;
				let tail = sp2[at..]
					.iter()
					.filter_map(|e| {
						if let Elim::App(v) = e {
							Some(v.clone())
						} else {
							None
						}
					})
					.collect();
				Some((Rc::new(Value::Neutral(h.clone(), sp2[..at].to_vec())), tail))
			}
			_ => None,
		};
		let Some((head, tail)) = split else {
			return self.postpone(d, flex, &rhs);
		};
		for (x, y) in rest_vals.iter().zip(&tail) {
			self.unify(d, x, y)?;
		}
		self.solve_pattern(d, m, &prefix, &head)
	}

	fn postpone(&mut self, d: usize, a: &V, b: &V) -> ER<()> {
		self.postponed.push(Postponed {
			depth: d,
			a: a.clone(),
			b: b.clone(),
		});
		Ok(())
	}

	/// Retry postponed constraints until a pass makes no progress.
	pub fn retry_postponed(&mut self) -> ER<()> {
		loop {
			if self.postponed.is_empty() {
				return Ok(());
			}
			let before = self.trail.len();
			let pending = std::mem::take(&mut self.postponed);
			let n = pending.len();
			for p in pending {
				self.unify(p.depth, &p.a, &p.b)?;
			}
			if self.trail.len() == before && self.postponed.len() >= n {
				return Ok(());
			}
		}
	}

	/// Is `data` a telescope of argument types? That is the shape of the arguments `Fn`
	/// recurses on, whatever it is called or however it is written: a list of types, either its
	/// own type, `Nil + Cons (Type * Self)`, or a list type with one parameter,
	/// `List a = Nil + Cons (a * List a)` or `Vec n a = Nil + Cons (a * Vec n a)`, standing for
	/// a list of `Type`s. A list type may be indexed by its length, a `Nat`, which `Cons` then
	/// binds as an erased field: `Vec (n + 1) a`.
	fn is_telescope(&self, data: &Name) -> bool {
		let Some(d) = self.k.datas.get(data) else {
			return false;
		};
		let nindices = d.mask.iter().filter(|p| !**p).count();
		if d.ctors.len() != 2 || d.ctors[0].nfields != 0 || d.nparams() > 1 || nindices > 1 {
			return false;
		}
		let cons = &d.ctors[1];
		// the field is the pair; the others are the length, erased
		if cons.nfields < 1 || cons.nfields > 1 + nindices {
			return false;
		}
		let erased = cons.nfields - 1;
		// `Cons : [a : Type] -> [n : Nat] -> (x : A * Self) -> Self`: step over the binders
		let mut ty: &Term = &cons.ty;
		for _ in 0..cons.nparams {
			match ty {
				Term::Pi(_, _, _, c) => ty = c,
				_ => return false,
			}
		}
		for _ in 0..erased {
			match ty {
				Term::Pi(Qty::Zero, _, dom, c) if matches!(&**dom, Term::Data(n, _) if &**n == "Nat") => ty = c,
				_ => return false,
			}
		}
		let Term::Pi(_, _, field, _) = ty else {
			return false;
		};
		let Term::Sigma(_, _, elem, rest) = &**field else {
			return false;
		};
		// the element is `Type`, or the data's one parameter
		let elem_ok = match &**elem {
			Term::Type(_) => true,
			Term::Var(i) => d.nparams() == 1 && *i == erased,
			_ => false,
		};
		// and the rest of the list is the same data type
		let mut head: &Term = rest;
		while let Term::App(f, _) = head {
			head = f;
		}
		elem_ok && matches!(head, Term::Data(n, _) if n == data)
	}

	/// The unsolved telescope metavariable a stuck match is waiting on, if any: `Fn ?as b`
	/// where `Fn` recurses on its first argument. Returns the meta, how many context variables
	/// it is applied to, and the telescope's data type.
	pub(super) fn blocking_arity_meta(&mut self, v: &V) -> ER<Option<(usize, usize, Name)>> {
		let mut v = self.k.force(v)?;
		if let Value::Neutral(Head::Global(n, lv), sp) = &*v {
			match self.k.unfold_raw(n, lv, sp)? {
				Some(u) => v = self.k.force(&u)?,
				None => return Ok(None),
			}
		}
		let Value::Neutral(Head::Case(sc), _) = &*v else {
			return Ok(None);
		};
		if !self.is_telescope(&sc.data) {
			return Ok(None);
		}
		let data = sc.data.clone();
		let s = self.force_meta(&sc.scrut)?;
		Ok(match &*s {
			Value::Neutral(Head::Meta(m), sp) => Some((*m, sp.len(), data)),
			_ => None,
		})
	}

	/// `\x1..xd. Cons ?t1 (Cons ?t2 (.. Nil))`: a telescope of `k` argument types, each a fresh
	/// metavariable, as the solution of a metavariable applied to `d` context variables. Unifying
	/// with the type the telescope is expected to produce is what solves the `?ti`.
	fn telescope_solution(&mut self, data: &Name, d: usize, k: usize) -> ER<V> {
		// the types in the telescope are small: `Type 0`
		// (and a list of `Type`s lives one universe up)
		let decl = self.k.datas.get(data);
		let nparams = decl.map_or(0, |d| d.nparams());
		let erased = decl.map_or(0, |d| d.ctors[1].nfields.saturating_sub(1));
		let up = if nparams > 0 { 1 } else { 0 };
		let lv = vec![Level::konst(up); decl.map_or(0, |d| d.nlevels as usize)];
		// a list type with a parameter (`List a`) takes it first: here the element type, `Type`
		let params: Vec<T> = (0..nparams).map(|_| Rc::new(Term::Type(Level::zero()))).collect();
		let nil: T = Rc::new(Term::Con(data.clone(), 0, lv.clone()));
		let mut t: T = Term::app(nil, params.clone());
		for i in 0..k {
			let ty = self.fresh_meta_at(d);
			let cons: T = Rc::new(Term::Con(data.clone(), 1, lv.clone()));
			let mut args = params.clone();
			if erased == 1 {
				// the length of the rest of the list
				args.push(Rc::new(Term::Lit(Lit::Nat(BigUint::from(i)))));
			}
			args.push(Rc::new(Term::Pair(ty, t)));
			t = Term::app(cons, args);
		}
		for _ in 0..d {
			t = Rc::new(Term::Lam(Qty::Many, "x".into(), t));
		}
		Ok(self.k.eval(&Env::new(vec![]), &t)?)
	}

	/// A telescope of `k` types was chosen for the metavariable `m`: if it was declared as an
	/// indexed list, `as : Vec n Type`, its length index is `k`. This keeps `B [n = 2] f g` to
	/// two arguments, and solves an `n` that was left out. False if the index says otherwise.
	fn tie_index(&mut self, m: usize, data: &Name, depth: usize, k: usize) -> ER<bool> {
		let Some((decl, _)) = self.meta_decl.get(&m).cloned() else {
			return Ok(true);
		};
		let decl = self.k.force(&decl)?;
		let Value::Data(name, _, args) = &*decl else {
			return Ok(true);
		};
		if name != data {
			return Ok(true);
		}
		let mask = self.k.datas.get(data).map(|d| d.mask.clone()).unwrap_or_default();
		for (i, is_param) in mask.iter().enumerate() {
			if !*is_param {
				if let Some(a) = args.get(i) {
					if !self.unify_probe(depth, a, &lit_nat(BigUint::from(k))) {
						return Ok(false);
					}
				}
			}
		}
		Ok(true)
	}

	/// The length of a telescope that is written out, `Cons (a * Cons (b * Nil))`.
	fn telescope_len(&mut self, v: &V) -> ER<Option<usize>> {
		let v = self.k.force(v)?;
		let Value::Con(_, i, _, args) = &*v else {
			return Ok(None);
		};
		if *i == 0 {
			return Ok(Some(0));
		}
		let Some(last) = args.last() else {
			return Ok(None);
		};
		let last = self.k.force(last)?;
		let Value::Pair(_, rest) = &*last else {
			return Ok(None);
		};
		Ok(self.telescope_len(rest)?.map(|n| n + 1))
	}

	/// A telescope that unification solved (`?as1 := ?as2`, narrowed later through `?as2`) never
	/// went through `narrow_postponed`, so its declared length index (`Vec ?n Type`) is still
	/// open. Now that it is written out, the index is its length.
	pub fn tie_solved_telescopes(&mut self) -> ER<()> {
		let metas: Vec<(usize, V, usize)> = self
			.meta_decl
			.iter()
			.map(|(m, (v, d))| (*m, v.clone(), *d))
			.collect();
		for (m, decl, depth) in metas {
			if self.meta_unsolved(m) {
				continue;
			}
			let f = self.k.force(&decl)?;
			let Value::Data(name, _, _) = &*f else {
				continue;
			};
			if !self.is_telescope(name) {
				continue;
			}
			let name = name.clone();
			// the solution is `\x1..xd. Cons ..`: step under the lambdas
			let mut sol = self.k.force(&Rc::new(Value::Neutral(Head::Meta(m), vec![])))?;
			for l in 0..depth {
				let Value::Lam(_, c) = &*sol else { break };
				let c = c.clone();
				sol = self.k.inst(&c, var(l))?;
			}
			if let Some(k) = self.telescope_len(&sol)? {
				self.tie_index(m, &name, depth, k)?;
			}
		}
		Ok(())
	}

	/// Narrowing for postponed constraints that wait on a telescope of argument types (the
	/// implicit `as` of `Fn as b = a1 -> ... -> an -> b`, which is what the variadic `~` is
	/// built on). A computed type cannot be inverted by unification, but the number of
	/// candidates is small: try the lengths `0, 1, 2, ...` in trial mode, each with a fresh
	/// metavariable per argument type, so the arguments may all differ. A candidate *fits* if
	/// the constraint then holds outright, and is *open* if it holds but leaves other
	/// constraints undecided.
	///
	/// * exactly one length fits and none is open: take it;
	/// * otherwise the types do not determine the arity (yet): leave the constraint postponed,
	///   or, with `default_one` (the end of a definition, nothing more will be learned), take
	///   one argument if that fits or is open. One is what `~` meant before it was variadic,
	///   so a program that worked then keeps its meaning.
	///
	/// Returns whether anything was solved. `from` skips the constraints before that index.
	pub fn narrow_postponed(&mut self, default_one: bool, from: usize) -> ER<bool> {
		const MAX_NARROW: usize = 32;
		// `from`: only the constraints at or after this index (those of one match branch)
		let pending = self.postponed[from.min(self.postponed.len())..].to_vec();
		for p in &pending {
			let (m, depth, data) = match self.blocking_arity_meta(&p.a)? {
				Some(r) => r,
				None => match self.blocking_arity_meta(&p.b)? {
					Some(r) => r,
					None => continue,
				},
			};
			if !self.meta_unsolved(m) {
				continue;
			}
			let saved = std::mem::take(&mut self.postponed);
			let (mut fits, mut open): (Vec<usize>, Vec<usize>) = (Vec::new(), Vec::new());
			let goals = self.goals.clone();
			for k in 0..=MAX_NARROW {
				let mark = self.mark();
				let sol = self.telescope_solution(&data, depth, k)?;
				self.set_solution(m, sol);
				// the candidate must also leave the class goals satisfiable: an argument type
				// that the types alone allow but no instance does (`Add (a -> b)`) is no fit
				let held = self.tie_index(m, &data, p.depth, k)?
					&& self.unify_probe(p.depth, &p.a, &p.b)
					&& self.solve_goals(false).is_ok();
				if held {
					if self.postponed.is_empty() {
						fits.push(k);
					} else {
						open.push(k);
					}
				}
				self.rollback(mark);
				self.goals = goals.clone();
				if fits.len() + open.len() > 1 && !default_one {
					break;
				}
			}
			self.postponed = saved;
			let pick = match (&fits[..], &open[..]) {
				([k], []) => Some(*k),
				_ if default_one && (fits.contains(&1) || open.contains(&1)) => Some(1),
				_ => None,
			};
			if let Some(k) = pick {
				let sol = self.telescope_solution(&data, depth, k)?;
				self.set_solution(m, sol);
				self.tie_index(m, &data, p.depth, k)?;
				return Ok(true);
			}
		}
		Ok(false)
	}

	/// `f` is stuck on an unsolved telescope (`Fn ?as b`, `FnA ?f ?as b`) and `k` more arguments
	/// are about to be applied to it. When the types so far did not settle the arity (the
	/// result type of the function being lifted or composed is free, as in `lift add x y`), the
	/// arguments that follow do: take the telescope that makes the call a full application, one
	/// argument type per argument. It is kept only if every constraint and class goal still
	/// holds; otherwise nothing changes. Returns whether the telescope was solved.
	pub(super) fn arity_from_args(&mut self, f: &V, k: usize) -> ER<bool> {
		let Some((m, depth, data)) = self.blocking_arity_meta(f)? else {
			return Ok(false);
		};
		if k == 0 || k > 32 || !self.meta_unsolved(m) {
			return Ok(false);
		}
		let (mark, goals, postponed) = (self.mark(), self.goals.clone(), self.postponed.clone());
		let sol = self.telescope_solution(&data, depth, k)?;
		self.set_solution(m, sol);
		if self.tie_index(m, &data, depth, k)?
			&& self.retry_postponed().is_ok()
			&& self.solve_goals(false).is_ok()
		{
			return Ok(true);
		}
		self.rollback(mark);
		self.goals = goals;
		self.postponed = postponed;
		Ok(false)
	}

	fn rename_under(&mut self, pr: &mut PRen, c: &crate::dtt::nbe::Closure) -> ER<T> {
		let x = var(pr.cod);
		pr.ren.insert(pr.cod, pr.dom);
		pr.dom += 1;
		pr.cod += 1;
		let body = self.k.inst(c, x)?;
		let r = self.rename(pr, &body);
		pr.dom -= 1;
		pr.cod -= 1;
		pr.ren.remove(&pr.cod);
		r
	}

	/// Read `v` back as a term in the solution's context. Fails with `Occurs` if the
	/// metavariable being solved occurs in `v`, and with `Scope` if a variable is not in the
	/// renaming. Other metavariables whose spines mention such variables are pruned.
	fn rename(&mut self, pr: &mut PRen, v: &V) -> ER<T> {
		self.k.tick()?;
		let v = self.k.force(v)?;
		let n = |t: Term| -> T { Rc::new(t) };
		Ok(match &*v {
			Value::Type(l) => n(Term::Type(l.clone())),
			Value::Pi(q, a, c) => {
				let a2 = self.rename(pr, a)?;
				n(Term::Pi(*q, "x".into(), a2, self.rename_under(pr, c)?))
			}
			Value::Sigma(q, a, c) => {
				let a2 = self.rename(pr, a)?;
				n(Term::Sigma(*q, "x".into(), a2, self.rename_under(pr, c)?))
			}
			Value::Lam(q, c) => n(Term::Lam(*q, "x".into(), self.rename_under(pr, c)?)),
			Value::Pair(a, b) => n(Term::Pair(self.rename(pr, a)?, self.rename(pr, b)?)),
			Value::Lit(l) => n(Term::Lit(l.clone())),
			Value::Data(name, lv, args) => {
				let mut t = n(Term::Data(name.clone(), lv.clone()));
				for a in args {
					t = n(Term::App(t, self.rename(pr, a)?));
				}
				t
			}
			Value::Con(name, i, lv, args) => {
				let mut t = n(Term::Con(name.clone(), *i, lv.clone()));
				for a in args {
					t = n(Term::App(t, self.rename(pr, a)?));
				}
				t
			}
			Value::Neutral(Head::Meta(m2), sp) => {
				if *m2 == pr.occ {
					return Err(ElabError::new(
						"the solution would contain the metavariable itself (an infinite type)",
					)
					.kind(ErrKind::Occurs));
				}
				let mut args: Vec<Option<T>> = Vec::new();
				let mut pruned = false;
				for e in sp {
					let Elim::App(a) = e else {
						return Err(ElabError::new("a projection of a metavariable"));
					};
					// as written: a refined variable in a spine is still that variable
					let written = self.force_meta(a)?;
					if let Value::Neutral(Head::Var(l), s) = &*written {
						if s.is_empty() {
							match pr.ren.get(l) {
								Some(tl) => args.push(Some(Term::var(pr.dom - 1 - tl))),
								None => {
									args.push(None);
									pruned = true;
								}
							}
							continue;
						}
					}
					match self.rename(pr, a) {
						Ok(t) => args.push(Some(t)),
						Err(er) if er.kind == ErrKind::Scope => {
							// prune: the argument must be a variable
							let af = self.force_meta(a)?;
							if matches!(&*af, Value::Neutral(Head::Var(_), s) if s.is_empty()) {
								args.push(None);
								pruned = true;
							} else {
								return Err(er);
							}
						}
						Err(er) => return Err(er),
					}
				}
				let (head, kept): (T, Vec<T>) = if pruned {
					let keep_idx: Vec<usize> =
						(0..args.len()).filter(|i| args[*i].is_some()).collect();
					let m3 = self.solve_with_kept(*m2, args.len(), &keep_idx);
					(n(Term::Meta(m3)), args.into_iter().flatten().collect())
				} else {
					(n(Term::Meta(*m2)), args.into_iter().flatten().collect())
				};
				let mut t = head;
				for a in kept {
					t = n(Term::App(t, a));
				}
				t
			}
			Value::Neutral(h, sp) => {
				let mut t: T = match h {
					Head::Var(l) => match pr.ren.get(l) {
						Some(tl) => Term::var(pr.dom - 1 - tl),
						None => {
							let name = self.k.show(pr.cod, &v, &[]);
							return Err(ElabError::new(format!(
								"`{name}` is not in scope where the metavariable was created"
							))
							.kind(ErrKind::Scope));
						}
					},
					Head::Global(name, lv) => n(Term::Global(name.clone(), lv.clone())),
					Head::Prim(p) => n(Term::Prim(*p)),
					Head::Meta(_) => unreachable!(),
					Head::Pat(_) | Head::Case(_) => {
						return Err(ElabError::new(
							"cannot solve a metavariable through a stuck match",
						));
					}
				};
				for e in sp {
					t = match e {
						Elim::App(a) => n(Term::App(t, self.rename(pr, a)?)),
						Elim::Fst => n(Term::Fst(t)),
						Elim::Snd => n(Term::Snd(t)),
					};
				}
				t
			}
		})
	}
}
