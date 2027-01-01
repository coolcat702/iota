//! Values, evaluation (normalization by evaluation), neutral terms and quoting.
//!
//! * Definitions unfold lazily, once saturated (arity = leading lambdas). A definition applied
//!   to neutral arguments that only gets stuck on a case stays folded; otherwise quoting a
//!   recursive function would diverge.
//! * Branches of `Case`/`Split` are never evaluated until selected (a thunk is an environment
//!   plus a term), so a zero-field branch does not run when another is taken and a recursive
//!   call in one branch does not loop.
//! * Every evaluation step costs fuel

use super::level::Level;
use super::term::{Branch, Lit, Name, Prim, Qty, T, Term};
use super::{Kernel, Res, err};
use im::Vector;
use num_bigint::BigUint;
use num_traits::{One, ToPrimitive, Zero};
use std::rc::Rc;

pub type V = Rc<Value>;

#[derive(Clone)]
pub struct Env {
	pub vals: Vector<V>,
	/// the values of the current definition's level parameters
	pub lvls: Rc<Vec<Level>>,
}

impl Env {
	pub fn new(lvls: Vec<Level>) -> Env {
		Env {
			vals: Vector::new(),
			lvls: Rc::new(lvls),
		}
	}
	pub fn push(&self, v: V) -> Env {
		let mut vals = self.vals.clone();
		vals.push_back(v);
		Env {
			vals,
			lvls: self.lvls.clone(),
		}
	}
}

#[derive(Clone)]
pub struct Closure {
	pub env: Env,
	pub body: T,
}

#[derive(Clone)]
pub enum Value {
	Type(Level),
	Pi(Qty, V, Closure),
	Sigma(Qty, V, Closure),
	Lam(Qty, Closure),
	Pair(V, V),
	Lit(Lit),
	/// a (possibly partially applied) data type
	Data(Name, Vec<Level>, Vec<V>),
	/// a (possibly partially applied) constructor: parameters, then fields
	Con(Name, usize, Vec<Level>, Vec<V>),
	Neutral(Head, Vec<Elim>),
}

#[derive(Clone)]
pub enum Head {
	/// a variable, by de Bruijn *level*
	Var(usize),
	Global(Name, Vec<Level>),
	Meta(usize),
	Prim(Prim),
	/// a pattern variable of a hint
	Pat(usize),
	/// a case analysis that is stuck on its scrutinee
	Case(Rc<StuckCase>),
}

#[derive(Clone)]
pub enum Elim {
	App(V),
	Fst,
	Snd,
}

pub struct StuckCase {
	pub data: Name,
	pub scrut: V,
	pub branches: Vec<StuckBranch>,
}

pub struct StuckBranch {
	pub ctor: usize,
	pub env: Env,
	pub body: T,
}

pub fn var(level: usize) -> V {
	Rc::new(Value::Neutral(Head::Var(level), Vec::new()))
}

pub fn lit_nat(n: impl Into<BigUint>) -> V {
	Rc::new(Value::Lit(Lit::Nat(n.into())))
}

enum NatShape {
	Lit(BigUint),
	Succ(V),
	Other,
}

impl Kernel {
	pub fn tick(&mut self) -> Res<()> {
		if self.fuel == 0 {
			return err(
				"evaluation ran out of fuel (a non-terminating or very large computation in a type)",
			);
		}
		self.fuel -= 1;
		Ok(())
	}

	/// give a top-level operation a fresh budget
	pub fn refuel(&mut self) {
		self.fuel = self.fuel_limit;
	}

	pub fn eval(&mut self, env: &Env, t: &T) -> Res<V> {
		if self.depth >= Self::MAX_DEPTH {
			let what = if std::env::var_os("IOTA_DEBUG_DEEP").is_some() {
				format!(
					" at `{}`",
					t.to_string().chars().take(160).collect::<String>()
				)
			} else {
				String::new()
			};
			return err(format!(
				"evaluation is nested too deeply (a non-terminating computation in a type?){what}"
			));
		}
		self.depth += 1;
		let r = self.eval_inner(env, t);
		self.depth -= 1;
		r
	}

	/// the deepest nesting of evaluations, callers run the kernel on a stack big enough for it
	pub const MAX_DEPTH: usize = 6_000;

	fn eval_inner(&mut self, env: &Env, t: &T) -> Res<V> {
		self.tick()?;
		Ok(match &**t {
			Term::Var(i) => match env.vals.len().checked_sub(i + 1) {
				Some(k) => env.vals[k].clone(),
				None => return err(format!("kernel: unbound variable #{i}")),
			},
			Term::Global(n, lv) => {
				let lv: Vec<Level> = lv.iter().map(|l| l.subst_params(&env.lvls)).collect();
				self.global_value(n, lv)?
			}
			Term::Type(l) => Rc::new(Value::Type(l.subst_params(&env.lvls))),
			Term::Pi(q, _, a, b) => {
				let a = self.eval(env, a)?;
				Rc::new(Value::Pi(
					*q,
					a,
					Closure {
						env: env.clone(),
						body: b.clone(),
					},
				))
			}
			Term::Sigma(q, _, a, b) => {
				let a = self.eval(env, a)?;
				Rc::new(Value::Sigma(
					*q,
					a,
					Closure {
						env: env.clone(),
						body: b.clone(),
					},
				))
			}
			Term::Lam(q, _, b) => Rc::new(Value::Lam(
				*q,
				Closure {
					env: env.clone(),
					body: b.clone(),
				},
			)),
			Term::App(f, a) => {
				let f = self.eval(env, f)?;
				let a = self.eval(env, a)?;
				self.apply(&f, a)?
			}
			Term::Pair(a, b) => {
				let a = self.eval(env, a)?;
				let b = self.eval(env, b)?;
				Rc::new(Value::Pair(a, b))
			}
			Term::Fst(p) => {
				let p = self.eval(env, p)?;
				self.fst(&p)?
			}
			Term::Snd(p) => {
				let p = self.eval(env, p)?;
				self.snd(&p)?
			}
			Term::Lit(l) => Rc::new(Value::Lit(l.clone())),
			Term::Data(n, lv) => {
				let lv = lv.iter().map(|l| l.subst_params(&env.lvls)).collect();
				Rc::new(Value::Data(n.clone(), lv, Vec::new()))
			}
			Term::Con(n, i, lv) => {
				let lv = lv.iter().map(|l| l.subst_params(&env.lvls)).collect();
				self.mk_con(n, *i, lv, Vec::new())?
			}
			Term::Prim(p) => Rc::new(Value::Neutral(Head::Prim(*p), Vec::new())),
			Term::Case {
				data,
				scrut,
				branches,
				..
			} => {
				let s = self.eval(env, scrut)?;
				self.run_case(data, s, branches, env)?
			}
			Term::Split {
				data,
				var,
				branches,
			} => {
				let s = match env.vals.len().checked_sub(var + 1) {
					Some(k) => env.vals[k].clone(),
					None => return err(format!("kernel: unbound split variable #{var}")),
				};
				self.run_case(data, s, branches, env)?
			}
			Term::Let(_, _, v, b) => {
				let v = self.eval(env, v)?;
				self.eval(&env.push(v), b)?
			}
			Term::Using(e, _) => self.eval(env, e)?,
			Term::Meta(m) => self.meta_value(*m),
			Term::Stuck(s) => {
				return err(format!("kernel: cannot evaluate a stuck placeholder ({s})"));
			}
		})
	}

	/// does the body of this closure mention its bound variable? When it does not, the
	/// argument's value is not needed to instantiate it, and evaluating it eagerly would only
	/// risk running a diverging computation that nothing observes.
	pub fn closure_uses_arg(&self, c: &Closure) -> bool {
		self.uses_var(&c.body, 0)
	}

	pub fn uses_var(&self, t: &T, i: usize) -> bool {
		match &**t {
			Term::Var(j) => *j == i,
			Term::Global(..)
			| Term::Type(_)
			| Term::Lit(_)
			| Term::Data(..)
			| Term::Con(..)
			| Term::Prim(_)
			| Term::Stuck(_) => false,
			Term::Pi(_, _, a, b) | Term::Sigma(_, _, a, b) => {
				self.uses_var(a, i) || self.uses_var(b, i + 1)
			}
			Term::Lam(_, _, b) => self.uses_var(b, i + 1),
			Term::App(a, b) | Term::Pair(a, b) => self.uses_var(a, i) || self.uses_var(b, i),
			Term::Fst(a) | Term::Snd(a) => self.uses_var(a, i),
			Term::Let(_, a, v, b) => {
				self.uses_var(a, i) || self.uses_var(v, i) || self.uses_var(b, i + 1)
			}
			Term::Using(e, hs) => self.uses_var(e, i) || hs.iter().any(|h| self.uses_var(h, i)),
			Term::Split {
				data,
				var,
				branches,
			} => {
				*var == i
					|| branches
						.iter()
						.any(|b| self.uses_var(&b.body, i + self.field_count(data, b.ctor)))
			}
			// a motive binds indices we do not count here: be conservative
			Term::Case { .. } | Term::Meta(_) => true,
		}
	}

	pub fn inst(&mut self, c: &Closure, a: V) -> Res<V> {
		let env = c.env.push(a);
		self.eval(&env, &c.body)
	}

	fn meta_value(&self, m: usize) -> V {
		match self.metas.get(m).and_then(|e| e.sol.clone()) {
			Some(v) => v,
			None => Rc::new(Value::Neutral(Head::Meta(m), Vec::new())),
		}
	}

	fn global_value(&mut self, n: &Name, lv: Vec<Level>) -> Res<V> {
		let Some(def) = self.globals.get(n) else {
			return err(format!("kernel: unknown definition `{n}`"));
		};
		if def.arity == 0 && !def.opaque {
			if let Some(body) = def.body.clone() {
				return self.eval(&Env::new(lv), &body);
			}
		}
		Ok(Rc::new(Value::Neutral(
			Head::Global(n.clone(), lv),
			Vec::new(),
		)))
	}

	/// evaluate a saturated definition (all of `spine`), without folding the result back
	pub fn unfold_raw(&mut self, n: &Name, lv: &[Level], spine: &[Elim]) -> Res<Option<V>> {
		let Some(def) = self.globals.get(n) else {
			return Ok(None);
		};
		let Some(body) = def.body.clone() else {
			return Ok(None);
		};
		if def.opaque {
			return Ok(None);
		}
		let apps = spine.iter().filter(|e| matches!(e, Elim::App(_))).count();
		if apps < def.arity {
			return Ok(None);
		}
		// A recursive call that cannot make progress: some active call of the same definition
		// has arguments that are, position by position, the very same values or both stuck.
		// Unfolding it would only run the body again; a body that passes the recursive call as
		// an (eagerly evaluated) argument would never finish. Keep it folded.
		let args: Vec<V> = spine
			.iter()
			.filter_map(|e| {
				if let Elim::App(a) = e {
					Some(a.clone())
				} else {
					None
				}
			})
			.collect();
		if self.active.iter().any(|(m, prev)| {
			m == n
				&& prev.len() == args.len()
				&& prev
					.iter()
					.zip(&args)
					.all(|(p, a)| Self::same_shape(p, a, 8))
		}) {
			return Ok(None);
		}
		self.active.push((n.clone(), args));
		let r = self
			.eval(&Env::new(lv.to_vec()), &body)
			.and_then(|f| self.apply_spine(f, spine));
		self.active.pop();
		Ok(Some(r?))
	}

	/// does `outer` hold `inner` itself as a part (the same shared value somewhere inside)?
	/// An accumulator that is rebuilt as `Cons (x, acc)` contains the previous accumulator.
	fn contains(outer: &V, inner: &V, depth: usize) -> bool {
		if Rc::ptr_eq(outer, inner) {
			return true;
		}
		if depth == 0 {
			return false;
		}
		match &**outer {
			Value::Pair(x, y) => Self::contains(x, inner, depth - 1) || Self::contains(y, inner, depth - 1),
			Value::Con(_, _, _, xs) | Value::Data(_, _, xs) => {
				xs.iter().any(|x| Self::contains(x, inner, depth - 1))
			}
			Value::Neutral(_, sp) => sp.iter().any(|e| match e {
				Elim::App(x) => Self::contains(x, inner, depth - 1),
				_ => false,
			}),
			_ => false,
		}
	}

	/// Two argument values that a recursive call cannot tell apart: the very same value, both
	/// stuck, a value rebuilt around the previous one (an accumulator passed along as
	/// `Cons (x, acc)`), or pairs / constructor applications of the same shape whose parts
	/// are the same (a record passed along and rebuilt from stuck fields, such as a
	/// product-typed state).
	fn same_shape(p: &V, a: &V, depth: usize) -> bool {
		if Rc::ptr_eq(p, a) {
			return true;
		}
		match (&**p, &**a) {
			(Value::Neutral(..), Value::Neutral(..)) => true,
			_ if Self::contains(a, p, 32) => true,
			(Value::Pair(p1, p2), Value::Pair(a1, a2)) if depth > 0 => {
				Self::same_shape(p1, a1, depth - 1) && Self::same_shape(p2, a2, depth - 1)
			}
			(Value::Con(n1, i1, _, xs), Value::Con(n2, i2, _, ys)) if depth > 0 => {
				n1 == n2
					&& i1 == i2
					&& xs.len() == ys.len()
					&& xs
						.iter()
						.zip(ys)
						.all(|(x, y)| Self::same_shape(x, y, depth - 1))
			}
			_ => false,
		}
	}

	/// If `v` is an instance dictionary applied to its arguments, its definition: the one place
	/// a dictionary is unfolded is when a selection scrutinizes it.
	pub fn dict_view(&mut self, v: &V) -> Res<V> {
		if let Value::Neutral(Head::Global(n, lv), sp) = &**v {
			if let Some(def) = self.globals.get(n) {
				if def.dict {
					if let Some(body) = def.body.clone() {
						let apps = sp.iter().filter(|e| matches!(e, Elim::App(_))).count();
						if apps >= def.arity {
							let f = self.eval(&Env::new(lv.to_vec()), &body)?;
							let u = self.apply_spine(f, sp)?;
							return self.force(&u);
						}
					}
				}
			}
		}
		Ok(v.clone())
	}

	/// Whether the result of unfolding a definition should be kept folded: it is stuck on a
	/// case, or it is a function that still awaits arguments (a selector returns the method, a
	/// lambda: applying it later must not lose that it came from the definition, or a recursive
	/// call through a dictionary expands forever when it is quoted or compared).
	fn keep_folded(v: &V) -> bool {
		matches!(&**v, Value::Neutral(Head::Case(_), _) | Value::Lam(..))
	}

	pub fn apply_spine(&mut self, mut f: V, spine: &[Elim]) -> Res<V> {
		for e in spine {
			f = match e {
				Elim::App(a) => self.apply(&f, a.clone())?,
				Elim::Fst => self.fst(&f)?,
				Elim::Snd => self.snd(&f)?,
			};
		}
		Ok(f)
	}

	pub fn apply(&mut self, f: &V, a: V) -> Res<V> {
		self.tick()?;
		let f = self.force(f)?;
		match &*f {
			Value::Lam(_, c) => self.inst(c, a),
			Value::Neutral(h, sp) => {
				let mut sp = sp.clone();
				sp.push(Elim::App(a));
				self.neutral_step(h.clone(), sp)
			}
			Value::Con(n, i, lv, args) => {
				let mut args = args.clone();
				args.push(a);
				self.mk_con(n, *i, lv.clone(), args)
			}
			Value::Data(n, lv, args) => {
				let mut args = args.clone();
				args.push(a);
				Ok(Rc::new(Value::Data(n.clone(), lv.clone(), args)))
			}
			_ => err("kernel: applying something that is not a function"),
		}
	}

	pub fn fst(&mut self, p: &V) -> Res<V> {
		let p = self.force(p)?;
		match &*p {
			Value::Pair(a, _) => Ok(a.clone()),
			Value::Neutral(h, sp) => {
				let mut sp = sp.clone();
				sp.push(Elim::Fst);
				Ok(Rc::new(Value::Neutral(h.clone(), sp)))
			}
			_ => err("kernel: `fst` of something that is not a pair"),
		}
	}

	pub fn snd(&mut self, p: &V) -> Res<V> {
		let p = self.force(p)?;
		match &*p {
			Value::Pair(_, b) => Ok(b.clone()),
			Value::Neutral(h, sp) => {
				let mut sp = sp.clone();
				sp.push(Elim::Snd);
				Ok(Rc::new(Value::Neutral(h.clone(), sp)))
			}
			_ => err("kernel: `snd` of something that is not a pair"),
		}
	}

	/// a neutral head gained an argument: run primitives, unfold saturated definitions
	fn neutral_step(&mut self, h: Head, sp: Vec<Elim>) -> Res<V> {
		match &h {
			Head::Prim(p) if sp.len() == 2 => {
				if let (Elim::App(a), Elim::App(b)) = (&sp[0], &sp[1]) {
					return self.prim(*p, a.clone(), b.clone());
				}
			}
			Head::Global(n, lv) => {
				if let Some(r) = self.unfold_raw(n, lv, &sp)? {
					if !Self::keep_folded(&r) {
						return Ok(r);
					}
				}
			}
			_ => {}
		}
		Ok(Rc::new(Value::Neutral(h, sp)))
	}

	pub fn mk_con(&mut self, n: &Name, i: usize, lv: Vec<Level>, args: Vec<V>) -> Res<V> {
		let Some(d) = self.datas.get(n) else {
			return err(format!("kernel: unknown data type `{n}`"));
		};
		let arity = d.ctors[i].nparams + d.ctors[i].nfields;
		if args.len() > arity {
			return err(format!(
				"kernel: constructor `{}` applied to too many arguments",
				d.ctors[i].name
			));
		}
		if &**n == "Nat" {
			if i == 0 {
				return Ok(lit_nat(0u32));
			}
			if i == 1 && args.len() == 1 {
				let a = self.force(&args[0])?;
				if let Value::Lit(Lit::Nat(k)) = &*a {
					return Ok(lit_nat(k + 1u32));
				}
			}
		}
		Ok(Rc::new(Value::Con(n.clone(), i, lv, args)))
	}

	/// the constructor a value is built with and its fields, if it is built with one
	pub fn constructor_view(&self, v: &V) -> Option<(usize, Vec<V>)> {
		match &**v {
			Value::Con(n, i, _, args) => {
				let np = self.datas.get(n)?.ctors[*i].nparams;
				Some((*i, args[np.min(args.len())..].to_vec()))
			}
			Value::Lit(Lit::Nat(n)) => {
				if n.is_zero() {
					Some((0, Vec::new()))
				} else {
					Some((1, vec![lit_nat(n - 1u32)]))
				}
			}
			Value::Pair(a, b) => Some((0, vec![a.clone(), b.clone()])),
			_ => None,
		}
	}

	pub fn run_case(&mut self, data: &Name, scrut: V, branches: &[Branch], env: &Env) -> Res<V> {
		let s = self.force(&scrut)?;
		let s = self.dict_view(&s)?;
		if let Some((i, fields)) = self.constructor_view(&s) {
			let Some(b) = branches.iter().find(|b| b.ctor == i) else {
				return err("kernel: no branch for the constructor a case reduced to");
			};
			let mut e = env.clone();
			for f in fields {
				e = e.push(f);
			}
			return self.eval(&e, &b.body);
		}
		let branches = branches
			.iter()
			.map(|b| StuckBranch {
				ctor: b.ctor,
				env: env.clone(),
				body: b.body.clone(),
			})
			.collect();
		Ok(Rc::new(Value::Neutral(
			Head::Case(Rc::new(StuckCase {
				data: data.clone(),
				scrut: s,
				branches,
			})),
			Vec::new(),
		)))
	}

	pub fn field_count(&self, data: &Name, ctor: usize) -> usize {
		if data.is_empty() {
			return 2;
		}
		self.datas.get(data).map_or(0, |d| d.ctors[ctor].nfields)
	}

	// ------------------------------------------------------------ force

	pub fn refinement(&self, level: usize) -> Option<V> {
		self.refinements
			.iter()
			.rev()
			.find(|(l, _)| *l == level)
			.map(|(_, v)| v.clone())
	}

	/// Look through refinements, solved metas and stuck cases that can now run. A refined
	/// variable is still a variable for anything that inspects spines as written.
	pub fn force(&mut self, v: &V) -> Res<V> {
		let mut v = v.clone();
		loop {
			let next = match &*v {
				Value::Neutral(Head::Var(l), sp) => match self.refinement(*l) {
					Some(r) => Some((r, sp.clone())),
					None => None,
				},
				Value::Neutral(Head::Meta(m), sp) => self
					.metas
					.get(*m)
					.and_then(|e| e.sol.clone())
					.map(|s| (s, sp.clone())),
				// a primitive or a folded definition whose arguments were refined can run now
				Value::Neutral(Head::Prim(p), sp) if sp.len() == 2 => match (&sp[0], &sp[1]) {
					(Elim::App(a), Elim::App(b)) => {
						let r = self.prim(*p, a.clone(), b.clone())?;
						let same = matches!(&*r, Value::Neutral(Head::Prim(q), s2) if q == p && s2.len() == 2);
						if same { None } else { Some((r, Vec::new())) }
					}
					_ => None,
				},
				Value::Neutral(Head::Global(n, lv), sp) if !self.refinements.is_empty() => {
					match self.unfold_raw(n, lv, sp)? {
						Some(r) if !Self::keep_folded(&r) => Some((r, Vec::new())),
						_ => None,
					}
				}
				Value::Neutral(Head::Case(sc), sp) => {
					let s = self.force(&sc.scrut)?;
					let s = self.dict_view(&s)?;
					match self.constructor_view(&s) {
						Some((i, fields)) => {
							let Some(b) = sc.branches.iter().find(|b| b.ctor == i) else {
								return err(
									"kernel: no branch for the constructor a case reduced to",
								);
							};
							let mut e = b.env.clone();
							for f in fields {
								e = e.push(f);
							}
							let body = b.body.clone();
							let r = self.eval(&e, &body)?;
							Some((r, sp.clone()))
						}
						None => None,
					}
				}
				_ => None,
			};
			match next {
				Some((r, sp)) => v = self.apply_spine(r, &sp)?,
				None => return Ok(v),
			}
		}
	}

	// ------------------------------------------------------------ primitives

	fn nat_shape(&mut self, v: &V) -> Res<NatShape> {
		let v = self.force(v)?;
		Ok(match &*v {
			Value::Lit(Lit::Nat(n)) => NatShape::Lit(n.clone()),
			Value::Con(n, 1, _, args) if &**n == "Nat" && args.len() == 1 => {
				NatShape::Succ(args[0].clone())
			}
			_ => NatShape::Other,
		})
	}

	fn succ(&mut self, v: V) -> Res<V> {
		self.mk_con(&"Nat".into(), 1, Vec::new(), vec![v])
	}

	fn bool_val(&self, b: bool) -> V {
		Rc::new(Value::Con(
			"Bool".into(),
			b as usize,
			Vec::new(),
			Vec::new(),
		))
	}

	fn stuck_prim(p: Prim, a: V, b: V) -> V {
		Rc::new(Value::Neutral(
			Head::Prim(p),
			vec![Elim::App(a), Elim::App(b)],
		))
	}

	/// how far an addition or multiplication by a literal is unrolled into successors
	const UNROLL: u32 = 32;

	pub fn prim(&mut self, p: Prim, a: V, b: V) -> Res<V> {
		self.tick()?;
		match p {
			Prim::NatAdd => self.nat_add(a, b),
			Prim::NatMul => self.nat_mul(a, b),
			Prim::NatSub => {
				let (sa, sb) = (self.nat_shape(&a)?, self.nat_shape(&b)?);
				Ok(match (sa, sb) {
					(NatShape::Lit(x), NatShape::Lit(y)) => {
						lit_nat(if x > y { x - y } else { BigUint::zero() })
					}
					(_, NatShape::Lit(y)) if y.is_zero() => a,
					_ => Self::stuck_prim(p, a, b),
				})
			}
			Prim::NatDiv | Prim::NatMod => {
				let (sa, sb) = (self.nat_shape(&a)?, self.nat_shape(&b)?);
				Ok(match (sa, sb) {
					(NatShape::Lit(x), NatShape::Lit(y)) => {
						// total: x / 0 = 0 and x % 0 = x
						if p == Prim::NatDiv {
							lit_nat(if y.is_zero() { BigUint::zero() } else { x / y })
						} else {
							lit_nat(if y.is_zero() { x } else { x % y })
						}
					}
					_ => Self::stuck_prim(p, a, b),
				})
			}
			Prim::IntEq | Prim::FloatEq | Prim::CharEq => {
				let (x, y) = (self.force(&a)?, self.force(&b)?);
				Ok(match (&*x, &*y) {
					(Value::Lit(Lit::Int(i)), Value::Lit(Lit::Int(j))) => self.bool_val(i == j),
					(Value::Lit(Lit::Float(i)), Value::Lit(Lit::Float(j))) => self.bool_val(i == j),
					(Value::Lit(Lit::Char(i)), Value::Lit(Lit::Char(j))) => self.bool_val(i == j),
					_ => Self::stuck_prim(p, a, b),
				})
			}
		}
	}

	fn nat_add(&mut self, a: V, b: V) -> Res<V> {
		let (sa, sb) = (self.nat_shape(&a)?, self.nat_shape(&b)?);
		match (sa, sb) {
			(NatShape::Lit(x), NatShape::Lit(y)) => Ok(lit_nat(x + y)),
			(NatShape::Lit(x), _) if x.is_zero() => Ok(b),
			(_, NatShape::Lit(y)) if y.is_zero() => Ok(a),
			(NatShape::Lit(x), _) if x <= BigUint::from(Self::UNROLL) => {
				let r = self.nat_add(lit_nat(x - 1u32), b)?;
				self.succ(r)
			}
			(NatShape::Succ(a1), _) => {
				let r = self.nat_add(a1, b)?;
				self.succ(r)
			}
			_ => Ok(Self::stuck_prim(Prim::NatAdd, a, b)),
		}
	}

	fn nat_mul(&mut self, a: V, b: V) -> Res<V> {
		let (sa, sb) = (self.nat_shape(&a)?, self.nat_shape(&b)?);
		match (sa, sb) {
			(NatShape::Lit(x), NatShape::Lit(y)) => Ok(lit_nat(x * y)),
			(NatShape::Lit(x), _) if x.is_zero() => Ok(a),
			(_, NatShape::Lit(y)) if y.is_zero() => Ok(b),
			(NatShape::Lit(x), _) if x.is_one() => Ok(b),
			(_, NatShape::Lit(y)) if y.is_one() => Ok(a),
			(NatShape::Lit(x), _) if x <= BigUint::from(Self::UNROLL) => {
				let r = self.nat_mul(lit_nat(x - 1u32), b.clone())?;
				self.nat_add(b, r)
			}
			(NatShape::Succ(a1), _) => {
				let r = self.nat_mul(a1, b.clone())?;
				self.nat_add(b, r)
			}
			_ => Ok(Self::stuck_prim(Prim::NatMul, a, b)),
		}
	}

	// ------------------------------------------------------------ quoting

	/// Read a value back as a term, at `depth` bound variables.
	pub fn quote(&mut self, depth: usize, v: &V) -> Res<T> {
		self.tick()?;
		let v = self.force(v)?;
		Ok(match &*v {
			Value::Type(l) => Rc::new(Term::Type(l.clone())),
			Value::Pi(q, a, c) => {
				let qa = self.quote(depth, a)?;
				let body = self.inst(c, var(depth))?;
				Rc::new(Term::Pi(*q, "x".into(), qa, self.quote(depth + 1, &body)?))
			}
			Value::Sigma(q, a, c) => {
				let qa = self.quote(depth, a)?;
				let body = self.inst(c, var(depth))?;
				Rc::new(Term::Sigma(
					*q,
					"x".into(),
					qa,
					self.quote(depth + 1, &body)?,
				))
			}
			Value::Lam(q, c) => {
				let body = self.inst(c, var(depth))?;
				Rc::new(Term::Lam(*q, "x".into(), self.quote(depth + 1, &body)?))
			}
			Value::Pair(a, b) => Rc::new(Term::Pair(self.quote(depth, a)?, self.quote(depth, b)?)),
			Value::Lit(l) => Rc::new(Term::Lit(l.clone())),
			Value::Data(n, lv, args) => {
				let mut t: T = Rc::new(Term::Data(n.clone(), lv.clone()));
				for a in args {
					t = Rc::new(Term::App(t, self.quote(depth, a)?));
				}
				t
			}
			Value::Con(n, i, lv, args) => {
				let mut t: T = Rc::new(Term::Con(n.clone(), *i, lv.clone()));
				for a in args {
					t = Rc::new(Term::App(t, self.quote(depth, a)?));
				}
				t
			}
			Value::Neutral(h, sp) => {
				let mut t = self.quote_head(depth, h)?;
				for e in sp {
					t = match e {
						Elim::App(a) => Rc::new(Term::App(t, self.quote(depth, a)?)),
						Elim::Fst => Rc::new(Term::Fst(t)),
						Elim::Snd => Rc::new(Term::Snd(t)),
					};
				}
				t
			}
		})
	}

	fn quote_head(&mut self, depth: usize, h: &Head) -> Res<T> {
		Ok(match h {
			Head::Var(l) => match depth.checked_sub(l + 1) {
				Some(i) => Rc::new(Term::Var(i)),
				None => return err("kernel: a variable escaped its scope while quoting"),
			},
			Head::Global(n, lv) => Rc::new(Term::Global(n.clone(), lv.clone())),
			Head::Meta(m) => Rc::new(Term::Meta(*m)),
			Head::Prim(p) => Rc::new(Term::Prim(*p)),
			Head::Pat(_) => Rc::new(Term::Stuck("pattern variable".into())),
			Head::Case(sc) => {
				let scrut = self.force(&sc.scrut)?;
				let lvl = match &*scrut {
					Value::Neutral(Head::Var(l), sp) if sp.is_empty() => Some(*l),
					_ => None,
				};
				let (Some(l), Some(i)) = (lvl, lvl.and_then(|l| depth.checked_sub(l + 1))) else {
					return Ok(Rc::new(Term::Stuck("match on a non-variable".into())));
				};
				let _ = l;
				let mut branches = Vec::new();
				for b in &sc.branches {
					let n = self.field_count(&sc.data, b.ctor);
					let mut env = b.env.clone();
					for k in 0..n {
						env = env.push(var(depth + k));
					}
					let body = self.eval(&env, &b.body)?;
					branches.push(Branch {
						ctor: b.ctor,
						body: self.quote(depth + n, &body)?,
					});
				}
				Rc::new(Term::Split {
					data: sc.data.clone(),
					var: i,
					branches,
				})
			}
		})
	}

	/// a printable form of a value (for error messages)
	pub fn show(&mut self, depth: usize, v: &V, names: &[String]) -> String {
		match self.quote(depth, v) {
			Ok(t) => {
				let mut ns: Vec<String> = names.to_vec();
				while ns.len() < depth {
					ns.push(format!("x{}", ns.len()));
				}
				super::term::show(&t, &mut ns)
			}
			Err(e) => format!("<{e}>"),
		}
	}

	pub fn nat_to_u64(v: &V) -> Option<u64> {
		match &**v {
			Value::Lit(Lit::Nat(n)) => n.to_u64(),
			_ => None,
		}
	}
}
