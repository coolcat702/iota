//! Bidirectional checking of kernel terms, inc. `Case` (motive-based) and `Split`
//! (case analysis on a variable, checked against the expected type).
//!
//! The context is a list of variables whose values are read by *level*, so extending the
//! context never invalidates a value already computed: a branch of a `Split` refines
//! variables by pushing `(level, value)` on `Kernel::refinements`, which `force` follows.

use super::conv::Unif;
use super::level::{Level, solve};
use super::nbe::{Env, V, Value, var};
use super::term::{Branch, Lit, Qty, T, Term};
use super::{DataDecl, Kernel, KernelError, Res, err};
use std::collections::HashMap;
use std::rc::Rc;

#[derive(Clone)]
pub struct Ctx {
	pub env: Env,
	pub types: Vec<V>,
	pub names: Vec<String>,
	pub qtys: Vec<Qty>,
}

impl Ctx {
	pub fn new(lvls: Vec<Level>) -> Ctx {
		Ctx {
			env: Env::new(lvls),
			types: Vec::new(),
			names: Vec::new(),
			qtys: Vec::new(),
		}
	}

	pub fn depth(&self) -> usize {
		self.env.vals.len()
	}

	/// bind a fresh variable of type `ty`
	pub fn bind(&self, name: &str, ty: V, q: Qty) -> Ctx {
		let mut c = self.clone();
		let v = var(c.depth());
		c.env = c.env.push(v);
		c.types.push(ty);
		c.names.push(name.to_string());
		c.qtys.push(q);
		c
	}

	/// bind a variable with a known value (a `let`)
	pub fn define(&self, name: &str, ty: V, val: V) -> Ctx {
		let mut c = self.clone();
		c.env = c.env.push(val);
		c.types.push(ty);
		c.names.push(name.to_string());
		c.qtys.push(Qty::Many);
		c
	}

	pub fn lookup(&self, i: usize) -> Option<V> {
		self.types
			.len()
			.checked_sub(i + 1)
			.map(|k| self.types[k].clone())
	}
}

fn in_ctx(kernel: &mut Kernel, ctx: &Ctx, what: &str, e: KernelError) -> KernelError {
	let _ = (kernel, ctx);
	KernelError(format!("{what}: {}", e.0))
}

impl Kernel {
	pub fn solve_levels(&mut self) -> Res<HashMap<u32, Level>> {
		let cs = std::mem::take(&mut self.constraints);
		solve(&cs).map_err(KernelError)
	}

	fn show_in(&mut self, ctx: &Ctx, v: &V) -> String {
		self.show(ctx.depth(), v, &ctx.names)
	}

	/// `t` is a type: its universe level
	pub fn infer_sort(&mut self, ctx: &Ctx, t: &T) -> Res<Level> {
		let ty = self.infer(ctx, t)?;
		let ty = self.force(&ty)?;
		match &*ty {
			Value::Type(l) => Ok(l.clone()),
			_ => {
				let s = self.show_in(ctx, &ty);
				err(format!(
					"`{}` is not a type (it has type `{s}`)",
					super::term::show(t, &mut ctx.names.clone())
				))
			}
		}
	}

	pub fn eval_in(&mut self, ctx: &Ctx, t: &T) -> Res<V> {
		self.eval(&ctx.env, t)
	}

	pub fn infer(&mut self, ctx: &Ctx, t: &T) -> Res<V> {
		self.tick()?;
		match &**t {
			Term::Var(i) => match ctx.lookup(*i) {
				Some(ty) => Ok(ty),
				None => err(format!("unbound variable #{i}")),
			},
			Term::Global(n, lv) => {
				let Some(def) = self.globals.get(n) else {
					return err(format!("unknown definition `{n}`"));
				};
				if def.nlevels as usize != lv.len() {
					return err(format!(
						"`{n}` takes {} universe level argument(s), given {}",
						def.nlevels,
						lv.len()
					));
				}
				let ty = def.ty.clone();
				let lv: Vec<Level> = lv.iter().map(|l| l.subst_params(&ctx.env.lvls)).collect();
				self.eval(&Env::new(lv), &ty)
			}
			Term::Type(l) => Ok(Rc::new(Value::Type(l.subst_params(&ctx.env.lvls).succ()))),
			Term::Pi(_, x, a, b) | Term::Sigma(_, x, a, b) => {
				let la = self.infer_sort(ctx, a)?;
				let av = self.eval(&ctx.env, a)?;
				let cx = ctx.bind(x, av, Qty::Many);
				let lb = self.infer_sort(&cx, b)?;
				Ok(Rc::new(Value::Type(la.max(&lb))))
			}
			Term::Lam(..) => err("cannot infer the type of a lambda (it needs an expected type)"),
			Term::Pair(..) => err("cannot infer the type of a pair (it needs an expected type)"),
			Term::Split { .. } => {
				err("cannot infer the type of a split (it needs an expected type)")
			}
			Term::App(f, a) => {
				let fty = self.infer(ctx, f)?;
				let fty = self.force(&fty)?;
				match &*fty {
					Value::Pi(_, dom, c) => {
						self.check(ctx, a, dom)?;
						let av = if self.closure_uses_arg(c) {
							self.eval(&ctx.env, a)?
						} else {
							var(ctx.depth())
						};
						self.inst(c, av)
					}
					_ => {
						let s = self.show_in(ctx, &fty);
						err(format!(
							"`{}` is applied to an argument but has type `{s}`, not a function type",
							super::term::show(f, &mut ctx.names.clone())
						))
					}
				}
			}
			Term::Fst(p) => {
				let pty = self.infer(ctx, p)?;
				let pty = self.force(&pty)?;
				match &*pty {
					Value::Sigma(_, a, _) => Ok(a.clone()),
					_ => err("`fst` of something that is not a pair"),
				}
			}
			Term::Snd(p) => {
				let pty = self.infer(ctx, p)?;
				let pty = self.force(&pty)?;
				match &*pty {
					Value::Sigma(_, _, c) => {
						let pv = self.eval(&ctx.env, p)?;
						let f = self.fst(&pv)?;
						self.inst(c, f)
					}
					_ => err("`snd` of something that is not a pair"),
				}
			}
			Term::Lit(l) => {
				let name = match l {
					Lit::Nat(_) => return self.eval(&ctx.env, &Term::data("Nat", vec![])),
					Lit::Int(_) => "Int",
					Lit::Float(_) => "Float",
					Lit::Char(_) => "Char",
				};
				self.eval(&ctx.env, &Term::global(name, vec![]))
			}
			Term::Data(n, lv) => {
				let Some(d) = self.datas.get(n) else {
					return err(format!("unknown data type `{n}`"));
				};
				if d.nlevels as usize != lv.len() {
					return err(format!(
						"`{n}` takes {} universe level argument(s), given {}",
						d.nlevels,
						lv.len()
					));
				}
				let sig = d.sig.clone();
				let lv: Vec<Level> = lv.iter().map(|l| l.subst_params(&ctx.env.lvls)).collect();
				self.eval(&Env::new(lv), &sig)
			}
			Term::Con(n, i, lv) => {
				let Some(d) = self.datas.get(n) else {
					return err(format!("unknown data type `{n}`"));
				};
				if d.nlevels as usize != lv.len() {
					return err(format!(
						"`{n}` takes {} universe level argument(s), given {}",
						d.nlevels,
						lv.len()
					));
				}
				let Some(c) = d.ctors.get(*i) else {
					return err(format!("`{n}` has no constructor number {i}"));
				};
				let cty = c.ty.clone();
				let lv: Vec<Level> = lv.iter().map(|l| l.subst_params(&ctx.env.lvls)).collect();
				self.eval(&Env::new(lv), &cty)
			}
			Term::Prim(p) => self.prim_type(*p),
			Term::Case {
				data,
				scrut,
				motive,
				branches,
			} => self.infer_case(ctx, data, scrut, motive, branches),
			Term::Let(x, a, v, b) => {
				self.infer_sort(ctx, a)?;
				let av = self.eval(&ctx.env, a)?;
				self.check(ctx, v, &av)?;
				let vv = self.eval(&ctx.env, v)?;
				self.infer(&ctx.define(x, av, vv), b)
			}
			Term::Using(e, hints) => {
				let mark = self.hints.len();
				let r = self.with_hints(ctx, hints).and_then(|_| self.infer(ctx, e));
				self.hints.truncate(mark);
				r
			}
			Term::Meta(m) => match self.metas.get(*m) {
				Some(e) => Ok(e.ty.clone()),
				None => err(format!("unknown metavariable ?{m}")),
			},
			Term::Stuck(s) => err(format!("a stuck placeholder ({s}) is not a term")),
		}
	}

	fn with_hints(&mut self, ctx: &Ctx, hints: &[T]) -> Res<()> {
		for h in hints {
			let ty = self.infer(ctx, h)?;
			let hint = self.make_hint(ctx.depth(), &ty)?;
			self.hints.push(hint);
		}
		Ok(())
	}

	pub fn check(&mut self, ctx: &Ctx, t: &T, expected: &V) -> Res<()> {
		self.tick()?;
		match &**t {
			Term::Lam(q, x, body) => {
				let exp = self.force(expected)?;
				match &*exp {
					Value::Pi(q2, dom, c) => {
						if (*q == Qty::Zero) != (*q2 == Qty::Zero) {
							return err(format!(
								"the binder `{x}` has a different quantity than the function type expects"
							));
						}
						let cx = ctx.bind(x, dom.clone(), *q2);
						let ret = self.inst(c, var(ctx.depth()))?;
						self.check(&cx, body, &ret)
					}
					_ => {
						let s = self.show_in(ctx, &exp);
						err(format!("a lambda cannot have type `{s}`"))
					}
				}
			}
			Term::Pair(a, b) => {
				let exp = self.force(expected)?;
				match &*exp {
					Value::Sigma(_, dom, c) => {
						self.check(ctx, a, dom)?;
						let av = self.eval(&ctx.env, a)?;
						let bt = self.inst(c, av)?;
						self.check(ctx, b, &bt)
					}
					_ => {
						let s = self.show_in(ctx, &exp);
						err(format!("a pair cannot have type `{s}`"))
					}
				}
			}
			Term::Split {
				data,
				var: x,
				branches,
			} => self.check_split(ctx, data, *x, branches, expected),
			Term::Using(e, hints) => {
				let mark = self.hints.len();
				let r = self
					.with_hints(ctx, hints)
					.and_then(|_| self.check(ctx, e, expected));
				self.hints.truncate(mark);
				r
			}
			Term::Let(x, a, v, b) => {
				self.infer_sort(ctx, a)?;
				let av = self.eval(&ctx.env, a)?;
				self.check(ctx, v, &av)?;
				let vv = self.eval(&ctx.env, v)?;
				self.check(&ctx.define(x, av, vv), b, expected)
			}
			_ => {
				let actual = self.infer(ctx, t)?;
				match self.subtype(ctx.depth(), &actual, expected) {
					Ok(()) => Ok(()),
					Err(e) => {
						let (sa, se) = (self.show_in(ctx, &actual), self.show_in(ctx, expected));
						let what = super::term::show(t, &mut ctx.names.clone());
						Err(KernelError(format!(
							"type mismatch for `{what}`: it has type `{sa}` but `{se}` is expected ({})",
							e.0
						)))
					}
				}
			}
		}
	}

	/// Open ctor `ci` of `d` for a scrutinee whose parameters are `params`: bind one
	/// fresh variable per field. Returns the extended context, the field variables, and
	/// the arguments of the constructor's result type.
	pub fn open_ctor(
		&mut self,
		ctx: &Ctx,
		d: &DataDecl,
		ci: usize,
		lv: &[Level],
		params: &[V],
	) -> Res<(Ctx, Vec<V>, Vec<V>)> {
		let c = &d.ctors[ci];
		let mut cty = self.eval(&Env::new(lv.to_vec()), &c.ty)?;
		for p in params {
			let f = self.force(&cty)?;
			let Value::Pi(_, _, cl) = &*f else {
				return err("malformed constructor type");
			};
			cty = self.inst(cl, p.clone())?;
		}
		let mut cx = ctx.clone();
		let mut ys = Vec::new();
		for _ in 0..c.nfields {
			let f = self.force(&cty)?;
			let Value::Pi(q, dom, cl) = &*f else {
				return err("malformed constructor type");
			};
			let y = var(cx.depth());
			cx = cx.bind("y", dom.clone(), *q);
			cty = self.inst(cl, y.clone())?;
			ys.push(y);
		}
		let res = self.force(&cty)?;
		let Value::Data(_, _, args) = &*res else {
			return err("malformed constructor result");
		};
		Ok((cx, ys, args.clone()))
	}

	pub fn split_args(d: &DataDecl, args: &[V]) -> (Vec<V>, Vec<V>) {
		let mut params = Vec::new();
		let mut idx = Vec::new();
		for (i, a) in args.iter().enumerate() {
			if d.mask.get(i).copied().unwrap_or(false) {
				params.push(a.clone());
			} else {
				idx.push(a.clone());
			}
		}
		(params, idx)
	}

	/// A motive written as lambdas: bind each index (typed by the signature, with earlier
	/// indices as the motives own variables), then the scrutinee, and check the body is a type.
	fn check_motive_lams(
		&mut self,
		ctx: &Ctx,
		d: &DataDecl,
		lv: &[Level],
		args: &[V],
		motive: &T,
	) -> Res<()> {
		let mut cx = ctx.clone();
		let mut t = motive.clone();
		let mut sigv = self.eval(&Env::new(lv.to_vec()), &d.sig)?;
		let mut cur: Vec<V> = Vec::new();
		for pos in 0..d.mask.len() {
			let sf = self.force(&sigv)?;
			let Value::Pi(_, sdom, sc) = &*sf else {
				return err("malformed data signature");
			};
			if d.mask[pos] {
				cur.push(args[pos].clone());
				sigv = self.inst(sc, args[pos].clone())?;
			} else {
				let Term::Lam(q, x, b) = (*t).clone() else {
					return err(
						"the motive of a case must bind each index of the scrutinee's type",
					);
				};
				let y = var(cx.depth());
				cx = cx.bind(&x, sdom.clone(), q);
				cur.push(y.clone());
				sigv = self.inst(sc, y)?;
				t = b;
			}
		}
		let Term::Lam(q, x, b) = (*t).clone() else {
			return err("the motive of a case must bind the scrutinee after the indices");
		};
		let scrut_ty = Rc::new(Value::Data(d.name.clone(), lv.to_vec(), cur));
		cx = cx.bind(&x, scrut_ty, q);
		self.infer_sort(&cx, &b).map_err(|e| {
			KernelError(format!("the motive of a case must return a type: {}", e.0))
		})?;
		Ok(())
	}

	fn infer_case(
		&mut self,
		ctx: &Ctx,
		data: &Rc<str>,
		scrut: &T,
		motive: &T,
		branches: &[Branch],
	) -> Res<V> {
		let sty = self.infer(ctx, scrut)?;
		let sty = self.force(&sty)?;
		let Value::Data(n, lv, args) = &*sty else {
			let s = self.show_in(ctx, &sty);
			return err(format!(
				"cannot case on a value of type `{s}`: it is not a data type"
			));
		};
		if n != data {
			return err(format!(
				"the case is on `{data}` but the scrutinee has type `{n}`"
			));
		}
		let d = self
			.datas
			.get(n)
			.cloned()
			.ok_or_else(|| KernelError(format!("unknown data type `{n}`")))?;
		let (params, indices) = Self::split_args(&d, args);
		let scrut_v = self.eval(&ctx.env, scrut)?;

		// the motive: (indices) -> (x : D params indices) -> Type
		if matches!(&**motive, Term::Lam(..)) {
			self.check_motive_lams(ctx, &d, lv, args, motive)?;
		} else {
			let mty = self.infer(ctx, motive)?;
			let mut mty = mty;
			let mut sigv = self.eval(&Env::new(lv.clone()), &d.sig)?;
			for (pos, a) in args.iter().enumerate() {
				let sf = self.force(&sigv)?;
				let Value::Pi(_, sdom, sc) = &*sf else {
					return err("malformed data signature");
				};
				if !d.mask[pos] {
					let mf = self.force(&mty)?;
					let Value::Pi(_, mdom, mc) = &*mf else {
						return err("the motive of a case must take the indices and the scrutinee");
					};
					self.conv(ctx.depth(), mdom, sdom).map_err(|e| {
						KernelError(format!(
							"the motive's index argument has the wrong type: {}",
							e.0
						))
					})?;
					mty = self.inst(mc, a.clone())?;
				}
				sigv = self.inst(sc, a.clone())?;
			}
			let mf = self.force(&mty)?;
			let Value::Pi(_, mdom, mc) = &*mf else {
				return err("the motive of a case must take the scrutinee after the indices");
			};
			self.conv(ctx.depth(), mdom, &sty).map_err(|e| {
				KernelError(format!(
					"the motive's scrutinee argument has the wrong type: {}",
					e.0
				))
			})?;
			let after = self.inst(mc, scrut_v.clone())?;
			let after = self.force(&after)?;
			if !matches!(&*after, Value::Type(_)) {
				return err("the motive of a case must return a type");
			}
		}
		let motive_v = self.eval(&ctx.env, motive)?;

		// one branch per constructor
		for b in branches {
			if b.ctor >= d.ctors.len() {
				return err(format!("`{n}` has no constructor number {}", b.ctor));
			}
		}
		for ci in 0..d.ctors.len() {
			let matching: Vec<&Branch> = branches.iter().filter(|b| b.ctor == ci).collect();
			if matching.len() != 1 {
				return err(format!(
					"a case on `{n}` must have exactly one branch for constructor `{}` (found {})",
					d.ctors[ci].name,
					matching.len()
				));
			}
			let (cx, ys, res_args) = self.open_ctor(ctx, &d, ci, lv, &params)?;
			let (_, cidx) = Self::split_args(&d, &res_args);
			let mut con_args = params.clone();
			con_args.extend(ys);
			let con = self.mk_con(n, ci, lv.clone(), con_args)?;
			let mut expected = motive_v.clone();
			for i in cidx {
				expected = self.apply(&expected, i)?;
			}
			expected = self.apply(&expected, con)?;
			self.check(&cx, &matching[0].body, &expected).map_err(|e| {
				KernelError(format!("in the branch for `{}`: {}", d.ctors[ci].name, e.0))
			})?;
		}

		let mut result = motive_v;
		for i in indices {
			result = self.apply(&result, i)?;
		}
		self.apply(&result, scrut_v)
	}

	fn check_split(
		&mut self,
		ctx: &Ctx,
		data: &Rc<str>,
		x: usize,
		branches: &[Branch],
		expected: &V,
	) -> Res<()> {
		let Some(k) = ctx.depth().checked_sub(x + 1) else {
			return err("unbound variable in a split");
		};
		let xty = self.force(&ctx.types[k].clone())?;
		// the variable's current value: refinements from enclosing splits apply
		let xval = self.force(&var(k))?;
		let mark = self.refinements.len();
		let r = match &*xty {
			Value::Sigma(q, dom, c) => {
				if !data.is_empty() {
					return err(format!(
						"the split names `{data}` but the variable is a pair"
					));
				}
				let (a, b) = (var(ctx.depth()), var(ctx.depth() + 1));
				let bt = self.inst(c, a.clone())?;
				let cx = ctx.bind("fst", dom.clone(), *q).bind("snd", bt, *q);
				let pair = Rc::new(Value::Pair(a, b));
				match branches {
					[b] if b.ctor == 0 => match self.unify(cx.depth(), &xval, &pair)? {
						Unif::Ok => self.check(&cx, &b.body, expected),
						Unif::Clash => err("a pair split is never impossible"),
						Unif::Stuck(m) => err(m),
					},
					_ => err("splitting a pair needs exactly one branch"),
				}
			}
			Value::Data(n, lv, args) => {
				if n != data {
					return err(format!(
						"the split names `{data}` but the variable has type `{n}`"
					));
				}
				let d = self
					.datas
					.get(n)
					.cloned()
					.ok_or_else(|| KernelError(format!("unknown data type `{n}`")))?;
				for b in branches {
					if b.ctor >= d.ctors.len() {
						return err(format!("`{n}` has no constructor number {}", b.ctor));
					}
				}
				let (params, idx) = Self::split_args(&d, args);
				let mut result = Ok(());
				for ci in 0..d.ctors.len() {
					let branch: Vec<&Branch> = branches.iter().filter(|b| b.ctor == ci).collect();
					if branch.len() > 1 {
						return err(format!(
							"two branches for constructor `{}`",
							d.ctors[ci].name
						));
					}
					let cname = d.ctors[ci].name.clone();
					let (cx, ys, res_args) = self.open_ctor(ctx, &d, ci, lv, &params)?;
					let (_, cidx) = Self::split_args(&d, &res_args);
					let mut con_args = params.clone();
					con_args.extend(ys);
					let con = self.mk_con(n, ci, lv.clone(), con_args)?;

					let before = self.refinements.len();
					// the constructor's result indices must equal the scrutinee's, and x = c ps ys
					let mut u = self.unify_all(cx.depth(), &cidx, &idx)?;
					if u == Unif::Ok {
						u = self.unify(cx.depth(), &xval, &con)?;
					}
					let r = match (u, branch.first()) {
						(Unif::Ok, Some(b)) => self.check(&cx, &b.body, expected).map_err(|e| {
							KernelError(format!("in the branch for `{cname}`: {}", e.0))
						}),
						(Unif::Ok, None) => err(format!(
							"missing case: constructor `{cname}` is possible here but has no branch"
						)),
						(Unif::Clash, None) => Ok(()),
						(Unif::Clash, Some(_)) => err(format!(
							"the case for `{cname}` is impossible here and must be left out"
						)),
						(Unif::Stuck(m), _) => err(format!(
							"cannot decide whether constructor `{cname}` is possible: {m}. Generalize the index (make it a variable) before matching"
						)),
					};
					self.refinements.truncate(before);
					if r.is_err() {
						result = r;
						break;
					}
				}
				result
			}
			_ => {
				let s = self.show_in(ctx, &xty);
				err(format!(
					"cannot split a variable of type `{s}`: it is not a data type or a pair"
				))
			}
		};
		self.refinements.truncate(mark);
		let _ = in_ctx;
		r
	}
}
