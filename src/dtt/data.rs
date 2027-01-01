//! Data type declarations and the built-ins.
//!
//! One entry per family, with a per-position mask (parameter or index, in any order).
//! Constructors take the parameters first. Checks made when a family is declared:
//!   * strict positivity of every field,
//!   * every field's universe is at most the family's,
//!   * every constructor result passes the parameters unchanged.

use super::check::Ctx;
use super::level::Level;
use super::nbe::{Env, Head, Value, var};
use super::term::{Name, Prim, T, Term};
use super::{CtorDecl, DataDecl, GlobalDef, Kernel, Res, err};
use std::collections::HashMap;

/// what a positivity check looks for: a data family by name, or a bound variable (the index is
/// relative to the term's own depth, so a parameter of an enclosing data declaration)
#[derive(Clone, Copy)]
enum Tgt<'a> {
	Fam(&'a str),
	Var(usize),
}

/// does the target occur anywhere in `t`, which sits under `d` binders inside the term the
/// target was named in? Forms that bind in ways not tracked here count any variable at or beyond
/// the target as an occurrence, which only makes the check stricter
fn occurs(t: &Term, tgt: Tgt, d: usize) -> bool {
	match t {
		Term::Data(n, _) => matches!(tgt, Tgt::Fam(f) if &**n == f),
		Term::Var(i) => matches!(tgt, Tgt::Var(v) if *i == v + d),
		Term::Pi(_, _, a, b) | Term::Sigma(_, _, a, b) => {
			occurs(a, tgt, d) || occurs(b, tgt, d + 1)
		}
		Term::App(a, b) | Term::Pair(a, b) => occurs(a, tgt, d) || occurs(b, tgt, d),
		Term::Lam(_, _, b) => occurs(b, tgt, d + 1),
		Term::Fst(b) | Term::Snd(b) => occurs(b, tgt, d),
		Term::Let(_, a, v, b) => occurs(a, tgt, d) || occurs(v, tgt, d) || occurs(b, tgt, d + 1),
		Term::Using(e, hs) => occurs(e, tgt, d) || hs.iter().any(|h| occurs(h, tgt, d)),
		Term::Case {
			scrut,
			motive,
			branches,
			..
		} => {
			occurs(scrut, tgt, d)
				|| occurs(motive, tgt, d)
				|| branches.iter().any(|b| occurs_loose(&b.body, tgt, d))
		}
		Term::Split { branches, .. } => branches.iter().any(|b| occurs_loose(&b.body, tgt, d)),
		_ => false,
	}
}

/// an over-approximation for a term under an unknown number of extra binders
fn occurs_loose(t: &Term, tgt: Tgt, d: usize) -> bool {
	match tgt {
		Tgt::Fam(_) => occurs(t, tgt, d),
		Tgt::Var(v) => max_var(t).is_some_and(|m| m >= v + d),
	}
}

/// the largest free-looking variable index in a term (binders aren't subtracted)
fn max_var(t: &Term) -> Option<usize> {
	let m = |a: Option<usize>, b: Option<usize>| match (a, b) {
		(Some(x), Some(y)) => Some(x.max(y)),
		(x, None) => x,
		(None, y) => y,
	};
	match t {
		Term::Var(i) => Some(*i),
		Term::Pi(_, _, a, b) | Term::Sigma(_, _, a, b) | Term::App(a, b) | Term::Pair(a, b) => {
			m(max_var(a), max_var(b))
		}
		Term::Lam(_, _, b) | Term::Fst(b) | Term::Snd(b) => max_var(b),
		Term::Let(_, a, v, b) => m(m(max_var(a), max_var(v)), max_var(b)),
		Term::Using(e, hs) => hs.iter().fold(max_var(e), |acc, h| m(acc, max_var(h))),
		Term::Case {
			scrut,
			motive,
			branches,
			..
		} => branches
			.iter()
			.fold(m(max_var(scrut), max_var(motive)), |acc, b| {
				m(acc, max_var(&b.body))
			}),
		Term::Split { branches, .. } => branches
			.iter()
			.fold(None, |acc, b| m(acc, max_var(&b.body))),
		_ => None,
	}
}

/// application spine: head and arguments
fn spine(t: &T) -> (&T, Vec<&T>) {
	let mut args = Vec::new();
	let mut h = t;
	while let Term::App(f, a) = &**h {
		args.push(a);
		h = f;
	}
	args.reverse();
	(h, args)
}

/// Strict positivity of the target in a type that sits under `d` binders. The target may be the
/// head of the type (its own arguments must not mention it), the codomain of a function, a
/// component of a pair, or an argument of another data type at a parameter position that type
/// itself uses strictly positively (`List Json`, `Tree (Maybe Tree)`). Anywhere else (a
/// function's domain, an index, a computation) it is rejected.
fn strictly_positive(
	t: &T,
	tgt: Tgt,
	d: usize,
	datas: &HashMap<Name, DataDecl>,
	visiting: &mut Vec<(Name, usize)>,
) -> bool {
	if !occurs(t, tgt, d) {
		return true;
	}
	match &**t {
		Term::Pi(_, _, dom, cod) => {
			!occurs(dom, tgt, d) && strictly_positive(cod, tgt, d + 1, datas, visiting)
		}
		Term::Sigma(_, _, a, b) => {
			strictly_positive(a, tgt, d, datas, visiting)
				&& strictly_positive(b, tgt, d + 1, datas, visiting)
		}
		Term::Var(_) => true,
		Term::App(..) | Term::Data(..) => {
			let (head, args) = spine(t);
			match &**head {
				// the head is the target itself (a family applied, or a variable of higher kind)
				Term::Data(n, _) if matches!(tgt, Tgt::Fam(f) if &**n == f) => {
					args.iter().all(|a| !occurs(a, tgt, d))
				}
				Term::Var(i) if matches!(tgt, Tgt::Var(v) if *i == v + d) => {
					args.iter().all(|a| !occurs(a, tgt, d))
				}
				Term::Data(n, _) if &**n != "Equal" => {
					let Some(decl) = datas.get(n) else {
						return false;
					};
					let params: Vec<usize> = decl
						.mask
						.iter()
						.enumerate()
						.filter(|(_, p)| **p)
						.map(|(i, _)| i)
						.collect();
					args.iter().enumerate().all(|(i, a)| {
						if !occurs(a, tgt, d) {
							return true;
						}
						match params.iter().position(|p| *p == i) {
							Some(j) => {
								param_positive(decl, j, datas, visiting)
									&& strictly_positive(a, tgt, d, datas, visiting)
							}
							None => false,
						}
					})
				}
				_ => false,
			}
		}
		_ => false,
	}
}

/// Is the `j`-th parameter of a declared data type used strictly positively by all of its
/// constructors? A recursive question (`List` inside its own fields) is answered by assuming
/// the best while it is being asked.
fn param_positive(
	decl: &DataDecl,
	j: usize,
	datas: &HashMap<Name, DataDecl>,
	visiting: &mut Vec<(Name, usize)>,
) -> bool {
	let key = (decl.name.clone(), j);
	if visiting.contains(&key) {
		return true;
	}
	visiting.push(key);
	let nparams = decl.nparams();
	let ok = decl.ctors.iter().all(|c| {
		let mut t = &c.ty;
		let mut k = 0;
		while let Term::Pi(_, _, a, b) = &**t {
			if k >= nparams {
				// the parameter `j` is bound k binders out; the field sits under k binders
				if !strictly_positive(a, Tgt::Var(k - 1 - j), 0, datas, visiting) {
					return false;
				}
			}
			t = b;
			k += 1;
		}
		true
	});
	visiting.pop();
	ok
}

impl Kernel {
	pub fn new() -> Kernel {
		let mut k = Kernel {
			globals: HashMap::new(),
			datas: HashMap::new(),
			metas: Vec::new(),
			refinements: Vec::new(),
			fuel: 2_000_000,
			fuel_limit: 2_000_000,
			depth: 0,
			open_levels: false,
			constraints: Vec::new(),
			constraint_seen: Default::default(),
			active: Vec::new(),
			hints: Vec::new(),
		};
		k.install_builtins()
			.expect("the built-in declarations are well formed");
		k
	}

	fn install_builtins(&mut self) -> Res<()> {
		let z = Level::zero();
		let u0 = Level::param(0);
		let ty0 = || Term::ty(Level::zero());
		let nat = || Term::data("Nat", vec![]);
		let boolean = || Term::data("Bool", vec![]);

		self.add_data(
			"Nat",
			0,
			ty0(),
			vec![],
			vec![
				("Zero".into(), nat()),
				("Succ".into(), Term::pi("_", nat(), nat())),
			],
		)?;
		self.add_data(
			"Bool",
			0,
			ty0(),
			vec![],
			vec![("False".into(), boolean()), ("True".into(), boolean())],
		)?;
		self.add_data(
			"Unit",
			0,
			ty0(),
			vec![],
			vec![("tt".into(), Term::data("Unit", vec![]))],
		)?;
		self.add_data("Void", 0, ty0(), vec![], vec![])?;

		// Equal A a b, with constructor Refl : (A : Type) -> (a : A) -> Equal A a a.
		// A and a are parameters, b is an index.
		let eq = |args: Vec<T>| Term::app(Term::data("Equal", vec![u0.clone()]), args);
		self.add_data(
			"Equal",
			1,
			Term::pi(
				"A",
				Term::ty(u0.clone()),
				Term::pi(
					"a",
					Term::var(0),
					Term::pi("b", Term::var(1), Term::ty(u0.clone())),
				),
			),
			vec![true, true, false],
			vec![(
				"Refl".into(),
				Term::pi(
					"A",
					Term::ty(u0.clone()),
					Term::pi(
						"a",
						Term::var(0),
						eq(vec![Term::var(1), Term::var(0), Term::var(0)]),
					),
				),
			)],
		)?;

		// Sum A B, with Left and Right
		let sum = |a: T, b: T| Term::app(Term::data("Sum", vec![u0.clone()]), vec![a, b]);
		let tyu = || Term::ty(u0.clone());
		self.add_data(
			"Sum",
			1,
			Term::pi("A", tyu(), Term::pi("B", tyu(), tyu())),
			vec![true, true],
			vec![
				(
					"Left".into(),
					Term::pi(
						"A",
						tyu(),
						Term::pi(
							"B",
							tyu(),
							Term::pi("x", Term::var(1), sum(Term::var(2), Term::var(1))),
						),
					),
				),
				(
					"Right".into(),
					Term::pi(
						"A",
						tyu(),
						Term::pi(
							"B",
							tyu(),
							Term::pi("x", Term::var(0), sum(Term::var(2), Term::var(1))),
						),
					),
				),
			],
		)?;

		// opaque primitive types
		for n in ["Int", "Float", "Char"] {
			self.add_axiom(n, 0, ty0(), true)?;
		}
		self.add_axiom(
			"IO",
			1,
			Term::pi("_", Term::ty(u0.clone()), Term::ty(u0.clone())),
			true,
		)?;
		let _ = z;
		Ok(())
	}

	/// the type of a primitive operation
	pub fn prim_type(&mut self, p: Prim) -> Res<super::nbe::V> {
		let nat = || Term::data("Nat", vec![]);
		let g = |n: &str| Term::global(n, vec![]);
		let t = match p {
			Prim::NatAdd | Prim::NatMul | Prim::NatSub | Prim::NatDiv | Prim::NatMod => {
				Term::pi("_", nat(), Term::pi("_", nat(), nat()))
			}
			Prim::IntEq => Term::pi(
				"_",
				g("Int"),
				Term::pi("_", g("Int"), Term::data("Bool", vec![])),
			),
			Prim::FloatEq => Term::pi(
				"_",
				g("Float"),
				Term::pi("_", g("Float"), Term::data("Bool", vec![])),
			),
			Prim::CharEq => Term::pi(
				"_",
				g("Char"),
				Term::pi("_", g("Char"), Term::data("Bool", vec![])),
			),
		};
		self.eval(&Env::new(vec![]), &t)
	}

	pub fn add_axiom(&mut self, name: &str, nlevels: u32, ty: T, opaque: bool) -> Res<()> {
		let ctx = Ctx::new(level_params(nlevels));
		self.infer_sort(&ctx, &ty)
			.map_err(|e| ctx_err(&format!("type of `{name}`"), e))?;
		let name: Name = name.into();
		self.globals.insert(
			name,
			GlobalDef {
				nlevels,
				ty,
				body: None,
				arity: 0,
				opaque,
				dict: false,
			},
		);
		Ok(())
	}

	pub fn add_def(&mut self, name: &str, nlevels: u32, ty: T, body: T) -> Res<()> {
		self.add_def_with(name, nlevels, ty, body, false)
	}

	/// An instance dictionary is added with `dict`: it is opaque, except to selection.
	pub fn add_def_with(
		&mut self,
		name: &str,
		nlevels: u32,
		ty: T,
		body: T,
		dict: bool,
	) -> Res<()> {
		self.refuel();
		let ctx = Ctx::new(level_params(nlevels));
		self.infer_sort(&ctx, &ty)
			.map_err(|e| ctx_err(&format!("type of `{name}`"), e))?;
		let nm: Name = name.into();
		let mut arity = 0;
		let mut b = &body;
		while let Term::Lam(_, _, inner) = &**b {
			arity += 1;
			b = inner;
		}
		self.globals.insert(
			nm.clone(),
			GlobalDef {
				nlevels,
				ty: ty.clone(),
				body: None,
				arity,
				opaque: dict,
				dict,
			},
		);
		let tv = self.eval(&ctx.env, &ty)?;
		let checked = self.check(&ctx, &body, &tv);
		if let Err(e) = checked {
			self.globals.remove(&nm);
			return Err(ctx_err(&format!("definition `{name}`"), e));
		}
		if !self.open_levels {
			if let Err(e) = self.solve_levels() {
				self.globals.remove(&nm);
				return Err(e);
			}
		}
		self.globals.get_mut(&nm).unwrap().body = Some(body);
		Ok(())
	}

	/// Add an already checked definition: the caller (the elaborator) has already run the
	/// kernel's sort check and body check with the levels open and solved them, so this only
	/// records the final definition. Do not call this for unchecked terms.
	pub fn add_def_final(
		&mut self,
		name: &str,
		nlevels: u32,
		ty: T,
		body: T,
		dict: bool,
	) -> Res<()> {
		let nm: Name = name.into();
		let mut arity = 0;
		let mut b = &body;
		while let Term::Lam(_, _, inner) = &**b {
			arity += 1;
			b = inner;
		}
		self.globals.insert(
			nm,
			GlobalDef {
				nlevels,
				ty,
				body: Some(body),
				arity,
				opaque: dict,
				dict,
			},
		);
		Ok(())
	}

	/// Add an already checked axiom (see `add_def_final`).
	pub fn add_axiom_final(&mut self, name: &str, nlevels: u32, ty: T, opaque: bool) -> Res<()> {
		let name: Name = name.into();
		self.globals.insert(
			name,
			GlobalDef {
				nlevels,
				ty,
				body: None,
				arity: 0,
				opaque,
				dict: false,
			},
		);
		Ok(())
	}

	pub fn add_data(
		&mut self,
		name: &str,
		nlevels: u32,
		sig: T,
		mask: Vec<bool>,
		ctors: Vec<(Name, T)>,
	) -> Res<()> {
		self.refuel();
		let nm: Name = name.into();
		if self.datas.contains_key(&nm) {
			return err(format!("data type `{name}` is already declared"));
		}
		let ctx0 = Ctx::new(level_params(nlevels));
		self.infer_sort(&ctx0, &sig)
			.map_err(|e| ctx_err(&format!("signature of `{name}`"), e))?;

		// the signature is exactly `mask.len()` Πs ending in `Type l`
		let mut t = &sig;
		for _ in 0..mask.len() {
			match &**t {
				Term::Pi(_, _, _, b) => t = b,
				_ => {
					return err(format!(
						"the signature of `{name}` has fewer positions than its parameter/index mask"
					));
				}
			}
		}
		let Term::Type(level) = &**t else {
			return err(format!(
				"the signature of `{name}` must end in `Type l` after {} positions",
				mask.len()
			));
		};
		let level = level.clone();

		self.datas.insert(
			nm.clone(),
			DataDecl {
				name: nm.clone(),
				nlevels,
				sig: sig.clone(),
				mask: mask.clone(),
				ctors: Vec::new(),
				level: level.clone(),
			},
		);
		let mut decls = Vec::new();
		for (cname, cty) in ctors {
			match self.check_ctor(&ctx0, &nm, nlevels, &mask, &level, &cname, &cty) {
				Ok(d) => decls.push(d),
				Err(e) => {
					self.datas.remove(&nm);
					return Err(ctx_err(&format!("constructor `{cname}` of `{name}`"), e));
				}
			}
		}
		if !self.open_levels {
			if let Err(e) = self.solve_levels() {
				self.datas.remove(&nm);
				return Err(e);
			}
		}
		self.datas.get_mut(&nm).unwrap().ctors = decls;
		Ok(())
	}

	#[allow(clippy::too_many_arguments)]
	fn check_ctor(
		&mut self,
		ctx0: &Ctx,
		family: &Name,
		nlevels: u32,
		mask: &[bool],
		level: &Level,
		cname: &Name,
		cty: &T,
	) -> Res<CtorDecl> {
		let nparams = mask.iter().filter(|p| **p).count();
		self.infer_sort(ctx0, cty)?;

		let mut cx = ctx0.clone();
		let mut t = cty;
		let mut npis = 0;
		let mut param_levels = Vec::new();
		let mut field_types: Vec<&T> = Vec::new();
		while let Term::Pi(q, x, a, b) = &**t {
			let la = self.infer_sort(&cx, a)?;
			if npis >= nparams {
				// the field's universe is at most the family's
				self.level_leq(
					&la,
					level,
					&format!("a field of `{cname}` lives in a universe above `{family}`"),
				)?;
				field_types.push(a);
				if !strictly_positive(a, Tgt::Fam(family), 0, &self.datas, &mut Vec::new()) {
					return err(format!(
						"`{family}` occurs in a position that is not strictly positive (a field of `{cname}`)"
					));
				}
			} else {
				param_levels.push(cx.depth());
			}
			let av = self.eval(&cx.env, a)?;
			cx = cx.bind(x, av, *q);
			t = b;
			npis += 1;
		}
		if npis < nparams {
			return err(format!(
				"`{cname}` must take the {nparams} parameter(s) of `{family}` first"
			));
		}

		// result: `family` applied to the parameters, unchanged, and to arbitrary indices
		let res = self.eval(&cx.env, t)?;
		let res = self.force(&res)?;
		let Value::Data(rn, lv, args) = &*res else {
			return err(format!(
				"the result of `{cname}` must be `{family}` applied to its arguments"
			));
		};
		if rn != family || args.len() != mask.len() {
			return err(format!(
				"the result of `{cname}` must be `{family}` applied to {} argument(s)",
				mask.len()
			));
		}
		for (i, l) in lv.iter().enumerate() {
			if *l != Level::param(i as u32) || lv.len() != nlevels as usize {
				return err(format!(
					"the result of `{cname}` must use the universe parameters of `{family}` unchanged"
				));
			}
		}
		let mut pk = 0;
		for (pos, a) in args.iter().enumerate() {
			if !mask[pos] {
				continue;
			}
			let a = self.force(a)?;
			let ok = matches!(&*a, Value::Neutral(Head::Var(l), sp) if sp.is_empty() && *l == param_levels[pk]);
			if !ok {
				return err(format!(
					"the result of `{cname}` must pass the parameters of `{family}` unchanged (position {pos}); a refined position must be an index"
				));
			}
			pk += 1;
		}
		let _ = var(0);
		Ok(CtorDecl {
			name: cname.clone(),
			ty: cty.clone(),
			nparams,
			nfields: npis - nparams,
		})
	}
}

pub fn level_params(n: u32) -> Vec<Level> {
	(0..n).map(Level::param).collect()
}

pub fn ctx_err(what: &str, e: super::KernelError) -> super::KernelError {
	super::KernelError(format!("in {what}: {}", e.0))
}
