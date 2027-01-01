//! Erasure: the elaborated kernel program, lowered to the existing typed ANF IR.
//!
//! * types, proofs and 0-quantity arguments are dropped; type variables stay as `Ty::Var`
//!   (the specializer monomorphizes on them as before), indices become `Ty::Lit(0)`
//! * dictionaries are specialized away: a function with dictionary binders is instantiated
//!   once per distinct *closed* dictionary argument, and a method selection from a known
//!   dictionary becomes a direct call of the instance's method
//! * `Nat` is a machine integer at run time; `Bool`, `Sum`, user data keep their constructors
//! * a constructor has one runtime payload: its runtime fields, right-nested as pairs
//! * every type is computed by the kernel (evaluation of the signature at the arguments);
//!   `tr` only reads the resulting value back as an IR `Ty`

use crate::diag::Diagnostic;
use crate::dtt::level::Level;
use crate::dtt::nbe::{Elim, Env, Head, V, Value, var};
use crate::dtt::term::{Branch, Lit, Name, Prim, Qty, T, Term};
use crate::elab::Elab;
use crate::ir::{
	Arm, Atom, CasePat, Expr, Extern, Function, IrProgram, Side, Value as IrValue, count_arrows,
	fn_chain,
};
use crate::lang::{Lang, LangItem};
use crate::parser::{Literal, Span};
use crate::types::{Ty, TypeInfo};
use num_traits::ToPrimitive;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

type R<X> = Result<X, String>;

pub struct Erased {
	pub program: IrProgram,
	pub ti: TypeInfo,
}

/// a closed dictionary: an instance applied to closed dictionaries
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
struct Dict {
	inst: Name,
	args: Vec<Dict>,
}

impl Dict {
	fn key(&self) -> String {
		if self.args.is_empty() {
			self.inst.to_string()
		} else {
			format!(
				"{}({})",
				self.inst,
				self.args
					.iter()
					.map(Dict::key)
					.collect::<Vec<_>>()
					.join(",")
			)
		}
	}
}

#[derive(Clone)]
enum Base {
	Global(Name),
	/// method `j` of an instance
	Method(Name, usize),
}

#[derive(Clone)]
struct Inst {
	base: Base,
	dicts: Vec<Dict>,
	ir: String,
}

#[derive(Clone)]
enum Ent {
	Rt(String),
	Erased,
	Dict(Dict),
}

#[derive(Clone)]
struct Local {
	ent: Ent,
	ty: V,
	/// a type (or type constructor): translates to `Ty::Var(level)`
	type_kinded: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Bk {
	Erased,
	Dict,
	Rt,
}

type Binds = Vec<(String, Ty, IrValue)>;

struct Walk {
	atoms: Vec<Atom>,
	doms: Vec<Ty>,
	dicts: Vec<Dict>,
	res: V,
}

struct Er<'a> {
	e: &'a mut Elab,
	lang: &'a Lang,
	locs: Vec<Local>,
	env: Env,
	fresh: usize,
	queue: Vec<Inst>,
	seen: HashSet<String>,
	functions: Vec<Function>,
	externs: Vec<Extern>,
	extern_names: HashSet<String>,
	span: Span,
	class_datas: HashSet<Name>,
	/// selector -> (class, method index)
	selectors: HashMap<Name, (Name, usize)>,
	/// superclass selector -> (class, index of the superclass's field in its record)
	super_selectors: HashMap<Name, (Name, usize)>,
}

fn spine_t(t: &T) -> (&T, Vec<&T>) {
	let mut args = Vec::new();
	let mut h = t;
	while let Term::App(f, a) = &**h {
		args.push(a);
		h = f;
	}
	args.reverse();
	(h, args)
}

fn sort_like_t(t: &Term) -> bool {
	match t {
		Term::Type(_) => true,
		Term::Pi(_, _, _, c) => sort_like_t(c),
		_ => false,
	}
}

fn wrap_lets(binds: Binds, tail: Expr) -> Expr {
	binds
		.into_iter()
		.rev()
		.fold(tail, |acc, (x, t, v)| Expr::Let(x, t, v, Box::new(acc)))
}

fn k2s<X>(r: Result<X, crate::dtt::KernelError>) -> R<X> {
	r.map_err(|e| e.to_string())
}

const NLVLS: usize = 64;

impl<'a> Er<'a> {
	fn new(e: &'a mut Elab, lang: &'a Lang, span: Span) -> Er<'a> {
		let class_datas = e.classes.keys().cloned().collect();
		let mut selectors = HashMap::new();
		let mut super_selectors = HashMap::new();
		for (c, info) in &e.classes {
			for (j, m) in info.methods.iter().enumerate() {
				selectors.insert(m.selector.clone(), (c.clone(), j));
			}
			for s in &info.supers {
				super_selectors.insert(s.selector.clone(), (c.clone(), s.field));
			}
		}
		Er {
			e,
			lang,
			locs: Vec::new(),
			env: Env::new(vec![Level::zero(); NLVLS]),
			fresh: 0,
			queue: Vec::new(),
			seen: HashSet::new(),
			functions: Vec::new(),
			externs: Vec::new(),
			extern_names: HashSet::new(),
			span,
			class_datas,
			selectors,
			super_selectors,
		}
	}

	fn fresh(&mut self, base: &str) -> String {
		self.fresh += 1;
		format!("{}_{}", base, self.fresh)
	}

	// ------------------------------------------------------------ context

	fn push_local(&mut self, l: Local, val: V) {
		self.locs.push(l);
		self.env = self.env.push(val);
	}

	fn push_var(&mut self, ent: Ent, ty: V) -> R<()> {
		let tk = self.is_sort(&ty)?;
		let d = self.locs.len();
		self.push_local(
			Local {
				ent,
				ty,
				type_kinded: tk,
			},
			var(d),
		);
		Ok(())
	}

	fn pop_locals(&mut self, n: usize) {
		for _ in 0..n {
			self.locs.pop();
			self.env.vals.pop_back();
		}
	}

	fn ev(&mut self, t: &T) -> R<V> {
		let env = self.env.clone();
		k2s(self.e.k.eval(&env, t))
	}

	/// the value of an argument, only when the codomain depends on it
	fn ev_for(&mut self, cl: &crate::dtt::nbe::Closure, a: &T) -> R<V> {
		if self.e.k.closure_uses_arg(cl) {
			self.ev(a)
		} else {
			Ok(var(self.locs.len()))
		}
	}

	fn fo(&mut self, v: &V) -> R<V> {
		k2s(self.e.k.force(v))
	}

	fn inst(&mut self, cl: &crate::dtt::nbe::Closure, a: V) -> R<V> {
		k2s(self.e.k.inst(cl, a))
	}

	fn data_v(name: &str) -> V {
		Rc::new(Value::Data(name.into(), vec![], vec![]))
	}

	fn glob_v(name: &str) -> V {
		Rc::new(Value::Neutral(Head::Global(name.into(), vec![]), vec![]))
	}

	// ------------------------------------------------------------ kinds of things

	fn is_sort(&mut self, v: &V) -> R<bool> {
		let v = self.fo(v)?;
		Ok(match &*v {
			Value::Type(_) => true,
			Value::Pi(_, _, cl) => {
				let d = self.locs.len();
				let b = self.inst(cl, var(d))?;
				self.is_sort(&b)?
			}
			_ => false,
		})
	}

	fn data_head(&mut self, v: &V) -> R<Option<Name>> {
		let v = self.fo(v)?;
		Ok(match &*v {
			Value::Data(n, _, _) => Some(n.clone()),
			_ => None,
		})
	}

	fn is_proof_ty(&mut self, v: &V) -> R<bool> {
		Ok(match self.data_head(v)? {
			Some(n) => &*n == "Equal" || &*n == "Void" || self.e.k.is_proof_family(&n),
			None => false,
		})
	}

	fn is_dict_ty(&mut self, v: &V) -> R<bool> {
		Ok(match self.data_head(v)? {
			Some(n) => self.class_datas.contains(&n),
			None => false,
		})
	}

	fn bk(&mut self, q: Qty, dom: &V) -> R<Bk> {
		if q == Qty::Zero {
			return Ok(Bk::Erased);
		}
		if self.is_dict_ty(dom)? {
			return Ok(Bk::Dict);
		}
		if self.is_proof_ty(dom)? || self.is_sort(dom)? {
			return Ok(Bk::Erased);
		}
		Ok(Bk::Rt)
	}

	fn data_pos(&self, n: &str) -> Vec<bool> {
		let Some(d) = self.e.k.datas.get(n) else {
			return vec![];
		};
		let mut out = Vec::new();
		let mut t = &d.sig;
		while let Term::Pi(_, _, a, b) = &**t {
			out.push(sort_like_t(a));
			t = b;
		}
		out
	}

	// ------------------------------------------------------------ types

	fn tr(&mut self, v: &V) -> R<Ty> {
		let v = self.fo(v)?;
		Ok(match &*v {
			Value::Type(_) => Ty::Unit,
			Value::Lit(Lit::Nat(n)) => Ty::Lit(n.to_u64().unwrap_or(0)),
			Value::Lit(_) => Ty::Lit(0),
			Value::Pi(q, a, cl) => {
				let kind = self.bk(*q, a)?;
				let dom = if kind == Bk::Rt {
					Some(self.tr(a)?)
				} else {
					None
				};
				let d = self.locs.len();
				self.push_var(Ent::Erased, a.clone())?;
				let body = self.inst(cl, var(d))?;
				let cod = self.tr(&body);
				self.pop_locals(1);
				let cod = cod?;
				match dom {
					Some(da) => Ty::Fn(Box::new(da), Box::new(cod)),
					None => cod,
				}
			}
			Value::Sigma(q, a, cl) => {
				let erased = *q == Qty::Zero || self.is_proof_ty(a)? || self.is_sort(a)?;
				let da = if erased { None } else { Some(self.tr(a)?) };
				let d = self.locs.len();
				self.push_var(Ent::Erased, a.clone())?;
				let body = self.inst(cl, var(d))?;
				let cod = self.tr(&body);
				self.pop_locals(1);
				let cod = cod?;
				match da {
					Some(da) => Ty::Product(Box::new(da), Box::new(cod)),
					None => cod,
				}
			}
			Value::Data(n, _, args) => match &**n {
				"Nat" => Ty::Int,
				"Unit" | "Equal" => Ty::Unit,
				"Bool" | "Void" => Ty::Named(n.to_string()),
				"Sum" if args.len() == 2 => {
					Ty::Sum(Box::new(self.tr(&args[0])?), Box::new(self.tr(&args[1])?))
				}
				_ if self.class_datas.contains(n) => Ty::Unit,
				_ => {
					let pos = self.data_pos(n);
					let mask = self
						.e
						.k
						.datas
						.get(n)
						.map(|d| d.mask.clone())
						.unwrap_or_default();
					let mut t = Ty::Named(n.to_string());
					for (i, a) in args.iter().enumerate() {
						// a type-valued position is kept even when it is an index (`Expr Int` against
						// `Expr Bool`): the specializer drops the arms that cannot produce the type
						let _ = &mask;
						let keep = pos.get(i).copied().unwrap_or(true);
						let arg = if keep { self.tr(a)? } else { Ty::Lit(0) };
						t = Ty::App(Box::new(t), Box::new(arg));
					}
					t
				}
			},
			Value::Neutral(Head::Var(l), sp) => {
				let mut t = match self.locs.get(*l) {
					Some(loc) if loc.type_kinded => Ty::Var(*l as u32),
					_ => return Ok(Ty::Lit(0)),
				};
				for el in sp {
					if let Elim::App(a) = el {
						let ta = self.tr(a)?;
						t = Ty::App(Box::new(t), Box::new(ta));
					}
				}
				t
			}
			Value::Neutral(Head::Global(n, _), sp) => {
				let mut t = match &**n {
					"Int" => Ty::Int,
					"Float" => Ty::Float,
					"Char" => Ty::Char,
					"IO" => Ty::Named("IO".into()),
					_ => return Ok(Ty::Unit),
				};
				for el in sp {
					if let Elim::App(a) = el {
						let ta = self.tr(a)?;
						t = Ty::App(Box::new(t), Box::new(ta));
					}
				}
				t
			}
			_ => Ty::Lit(0),
		})
	}

	// ------------------------------------------------------------ names and requests

	fn ir_name(&self, k: &str) -> String {
		let k = k.replace(' ', "_");
		if k.contains(':') || k.contains('@') || k.contains('#') {
			k
		} else {
			format!("Prelude:{k}")
		}
	}

	/// the name an extern has for the lang manifest (`Addable@Int:add` is `Int:add`)
	fn extern_name(&self, k: &str) -> String {
		if let Some((_, rest)) = k.split_once('@') {
			if let Some((head, m)) = rest.rsplit_once(':') {
				let alt = format!("{head}:{m}");
				if self.lang.intrinsic(&alt).is_some() {
					return alt;
				}
			}
		}
		self.ir_name(k)
	}

	fn request(&mut self, base: Base, dicts: Vec<Dict>) -> R<String> {
		let (mut ir, axiom) = match &base {
			Base::Global(n) => {
				let g = self
					.e
					.k
					.globals
					.get(n)
					.ok_or_else(|| format!("unknown definition `{n}`"))?;
				if g.body.is_none() {
					(self.extern_name(n), true)
				} else {
					(self.ir_name(n), false)
				}
			}
			Base::Method(i, j) => {
				let class = self.instance_class(i)?;
				let m = self.e.classes[&class].methods[*j].name.clone();
				(format!("{}#{}", self.ir_name(i), m), false)
			}
		};
		if !dicts.is_empty() {
			ir = format!(
				"{}{{{}}}",
				ir,
				dicts
					.iter()
					.map(Dict::key)
					.collect::<Vec<_>>()
					.join(",")
					.replace(' ', "_")
			);
		}
		if axiom {
			if self.extern_names.insert(ir.clone()) {
				let Base::Global(n) = &base else {
					unreachable!()
				};
				let n = n.clone();
				let sig = self.global_sig(&n)?;
				let ty = self.tr(&sig)?;
				self.externs.push(Extern {
					name: ir.clone(),
					arity: count_arrows(&ty),
					ty,
					intrinsic: self.lang.intrinsic(&ir),
					span: self.span,
				});
			}
			return Ok(ir);
		}
		if self.seen.insert(ir.clone()) {
			self.queue.push(Inst {
				base,
				dicts,
				ir: ir.clone(),
			});
		}
		Ok(ir)
	}

	fn instance_class(&self, inst: &Name) -> R<Name> {
		for (c, v) in &self.e.instances {
			if v.contains(inst) {
				return Ok(c.clone());
			}
		}
		Err(format!("`{inst}` is not an instance"))
	}

	fn global_sig(&mut self, n: &Name) -> R<V> {
		let g = self
			.e
			.k
			.globals
			.get(n)
			.ok_or_else(|| format!("unknown definition `{n}`"))?;
		let ty = g.ty.clone();
		self.e.k.refuel();
		let env = Env::new(vec![Level::zero(); NLVLS]);
		k2s(self.e.k.eval(&env, &ty))
	}

	fn builtin_extern(&mut self, name: &str, ty: Ty) -> Atom {
		if self.extern_names.insert(name.to_string()) {
			self.externs.push(Extern {
				name: name.to_string(),
				arity: count_arrows(&ty),
				ty: ty.clone(),
				intrinsic: self.lang.intrinsic(name),
				span: self.span,
			});
		}
		Atom::Global(name.to_string(), ty)
	}

	// ------------------------------------------------------------ dictionaries

	fn close_dict(&mut self, t: &T) -> R<Dict> {
		let (h, args) = spine_t(t);
		match &**h {
			Term::Var(i) => {
				let l = self
					.locs
					.len()
					.checked_sub(i + 1)
					.ok_or("bad dictionary variable")?;
				match &self.locs[l].ent {
					Ent::Dict(d) if args.is_empty() => Ok(d.clone()),
					_ => Err("a dictionary variable is not bound to a known instance here".into()),
				}
			}
			Term::Global(n, _) => {
				// a superclass of a dictionary: the field the dictionary's instance holds for it
				if let Some((_, field)) = self.super_selectors.get(n).cloned() {
					let inner = args
						.last()
						.ok_or("a superclass selector without a dictionary")?;
					let d0 = self.close_dict(inner)?;
					return self.super_field(&d0, field);
				}
				let mut sig = self.global_sig(n)?;
				let mut dargs = Vec::new();
				for a in args {
					let s = self.fo(&sig)?;
					let Value::Pi(q, dom, cl) = &*s else {
						return Err(format!("dictionary `{n}` applied to too many arguments"));
					};
					if self.bk(*q, dom)? == Bk::Dict {
						dargs.push(self.close_dict(a)?);
					}
					let av = self.ev_for(&cl, a)?;
					sig = self.inst(cl, av)?;
				}
				Ok(Dict {
					inst: n.clone(),
					args: dargs,
				})
			}
			_ => Err("unsupported dictionary expression".into()),
		}
	}

	/// The superclass dictionary stored in field `field` of the closed dictionary `d0`: the
	/// instance's own binders are entered (types erased, dictionaries as `d0` has them) and the
	/// field's term closed there.
	fn super_field(&mut self, d0: &Dict, field: usize) -> R<Dict> {
		let mark = self.locs.len();
		let r = self.super_field_in(d0, field);
		while self.locs.len() > mark {
			self.pop_locals(1);
		}
		r
	}

	fn super_field_in(&mut self, d0: &Dict, field: usize) -> R<Dict> {
		let class = self.instance_class(&d0.inst)?;
		let np = self.e.classes[&class].nparams;
		let mut term = self
			.e
			.k
			.globals
			.get(&d0.inst)
			.and_then(|g| g.body.clone())
			.ok_or("an instance without a body")?;
		let mut ty = self.global_sig(&d0.inst)?;
		let mut dicts = d0.args.iter();
		while let Term::Lam(q, _, body) = &*term.clone() {
			let f = self.fo(&ty)?;
			let Value::Pi(_, dom, cl) = &*f else {
				return Err("a lambda against a non-function type".into());
			};
			let d = self.locs.len();
			let ent = match self.bk(*q, dom)? {
				Bk::Erased => Ent::Erased,
				Bk::Dict => Ent::Dict(
					dicts
						.next()
						.ok_or("a dictionary argument is missing")?
						.clone(),
				),
				Bk::Rt => return Err("an instance with a run-time argument".into()),
			};
			self.push_var(ent, dom.clone())?;
			ty = self.inst(cl, var(d))?;
			term = body.clone();
		}
		let (_, args) = spine_t(&term);
		let field_t = args
			.get(np + field)
			.map(|a| (*a).clone())
			.ok_or("a superclass field is missing")?;
		self.close_dict(&field_t)
	}

	// ------------------------------------------------------------ applications

	/// walk the arguments against a function type: lower the runtime ones, close the
	/// dictionaries, drop the erased; the result is the type after the last argument
	fn walk(&mut self, mut fty: V, args: &[&T], binds: &mut Binds) -> R<Walk> {
		let mut w = Walk {
			atoms: vec![],
			doms: vec![],
			dicts: vec![],
			res: fty.clone(),
		};
		for a in args {
			let f = self.fo(&fty)?;
			let Value::Pi(q, dom, cl) = &*f else {
				return Err("an argument was applied to a non-function".into());
			};
			let av;
			match self.bk(*q, dom)? {
				Bk::Erased => av = self.ev_for(cl, a)?,
				Bk::Dict => {
					w.dicts.push(self.close_dict(a)?);
					av = self.ev_for(cl, a)?;
				}
				Bk::Rt => {
					let (atom, _) = self.lower_atom(a, Some(dom), binds)?;
					w.doms.push(self.tr(dom)?);
					w.atoms.push(atom);
					av = self.ev_for(cl, a)?;
				}
			}
			fty = self.inst(cl, av)?;
		}
		w.res = fty;
		Ok(w)
	}

	/// apply an atom to runtime arguments one at a time; `ty` is the type of the function
	fn apply_chain(
		&mut self,
		f: Atom,
		doms_and_res: (Vec<Ty>, V),
		atoms: Vec<Atom>,
		binds: &mut Binds,
		fty: Ty,
	) -> R<Atom> {
		let (_doms, res) = doms_and_res;
		if atoms.is_empty() {
			return Ok(f);
		}
		let mut cur = f;
		let mut cur_ty = fty;
		let n = atoms.len();
		for (k, a) in atoms.into_iter().enumerate() {
			let next_ty = match &cur_ty {
				Ty::Fn(_, r) => (**r).clone(),
				_ => {
					if k + 1 == n {
						self.tr(&res)?
					} else {
						return Err("applied a non-function".into());
					}
				}
			};
			let x = self.fresh("r");
			binds.push((x.clone(), next_ty.clone(), IrValue::App(cur, a)));
			cur = Atom::Var(x);
			cur_ty = next_ty;
		}
		Ok(cur)
	}

	fn nat_atom(&mut self, n: &num_bigint::BigUint) -> R<Atom> {
		let v = n
			.to_i64()
			.filter(|v| *v <= i32::MAX as i64)
			.ok_or("a natural number constant does not fit in a machine integer")?;
		Ok(Atom::Lit(Literal::Int(v as i32)))
	}

	fn unit_atom(&mut self) -> R<Atom> {
		// A global named `unit` stands for every `Unit` value (one shared constant), unless it
		// is itself just the unit constructor, which would make it refer to itself.
		let user_unit = self.e.k.globals.get("unit").is_some_and(|g| {
			!matches!(g.body.as_deref(), Some(Term::Con(n, _, _)) if &**n == "Unit")
		});
		if user_unit {
			let ir = self.request(Base::Global("unit".into()), vec![])?;
			return Ok(Atom::Global(ir, Ty::Unit));
		}
		Ok(Atom::Unit)
	}

	// ------------------------------------------------------------ expressions

	fn lower_body(&mut self, t: &T, exp: Option<&V>) -> R<Expr> {
		let mut binds = Vec::new();
		let tail = self.lower_tail(t, exp, &mut binds)?;
		Ok(wrap_lets(binds, tail))
	}

	fn lower_tail(&mut self, t: &T, exp: Option<&V>, binds: &mut Binds) -> R<Expr> {
		match &**t {
			Term::Using(e, _) => self.lower_tail(e, exp, binds),
			Term::Let(_, ty, val, body) => {
				let tyv = self.ev(ty)?;
				let (atom, _) = self.lower_atom(val, Some(&tyv), binds)?;
				let vv = self.ev(val)?;
				let tk = self.is_sort(&tyv)?;
				let kind = self.bk(Qty::Many, &tyv)?;
				let ent = match (&atom, kind) {
					(Atom::Var(n), Bk::Rt) => Ent::Rt(n.clone()),
					(a, Bk::Rt) => {
						let x = self.fresh("l");
						let ty = self.tr(&tyv)?;
						binds.push((x.clone(), ty, IrValue::Atom(a.clone())));
						Ent::Rt(x)
					}
					_ => Ent::Erased,
				};
				self.push_local(
					Local {
						ent,
						ty: tyv,
						type_kinded: tk,
					},
					vv,
				);
				let r = self.lower_tail(body, exp, binds);
				self.pop_locals(1);
				r
			}
			Term::Split {
				data,
				var: v,
				branches,
			} => {
				let l = self
					.locs
					.len()
					.checked_sub(v + 1)
					.ok_or("bad split variable")?;
				let loc = self.locs[l].clone();
				let atom = match &loc.ent {
					Ent::Rt(n) => Atom::Var(n.clone()),
					_ => Atom::Lit(Literal::Int(0)),
				};
				self.lower_branches(data, atom, loc.ty.clone(), Some(l), branches, exp, binds)
			}
			Term::Case {
				data,
				scrut,
				branches,
				..
			} => {
				let (atom, sty) = self.lower_atom(scrut, None, binds)?;
				self.lower_branches(data, atom, sty, None, branches, exp, binds)
			}
			_ => {
				let (a, _) = self.lower_atom(t, exp, binds)?;
				Ok(Expr::Halt(a))
			}
		}
	}

	fn fail_expr(&mut self, exp: Option<&V>, msg: &str) -> R<Expr> {
		let ty = match exp {
			Some(e) => self.tr(e)?,
			None => Ty::Unit,
		};
		let x = self.fresh("fail");
		Ok(Expr::Let(
			x.clone(),
			ty,
			IrValue::Fail(msg.into()),
			Box::new(Expr::Halt(Atom::Var(x))),
		))
	}

	/// the types of a constructor's fields, opened at the next levels of the context
	fn ctor_fields(&mut self, data: &Name, ci: usize, params: &[V]) -> R<Vec<(Qty, V)>> {
		Ok(self.ctor_fields_res(data, ci, params)?.0)
	}

	/// the fields, and the arguments of the constructor's result type (over the same levels)
	fn ctor_fields_res(
		&mut self,
		data: &Name,
		ci: usize,
		params: &[V],
	) -> R<(Vec<(Qty, V)>, Vec<V>)> {
		let d = self
			.e
			.k
			.datas
			.get(data)
			.ok_or_else(|| format!("unknown data type `{data}`"))?;
		let c = d.ctors[ci].clone();
		let nparams = c.nparams;
		let env = Env::new(vec![Level::zero(); NLVLS]);
		let mut ty = k2s(self.e.k.eval(&env, &c.ty))?;
		let base = self.locs.len();
		let mut out = Vec::new();
		for k in 0..(nparams + c.nfields) {
			let t = self.fo(&ty)?;
			let Value::Pi(q, dom, cl) = &*t else {
				return Err("malformed constructor type".into());
			};
			if k < nparams {
				ty = self.inst(cl, params.get(k).cloned().unwrap_or_else(|| var(base + k)))?;
			} else {
				out.push((*q, dom.clone()));
				ty = self.inst(cl, var(base + (k - nparams)))?;
			}
		}
		let res = self.fo(&ty)?;
		let res_args = match &*res {
			Value::Data(_, _, a) => a.clone(),
			_ => Vec::new(),
		};
		Ok((out, res_args))
	}

	fn lower_branches(
		&mut self,
		data: &Name,
		scrut: Atom,
		sty: V,
		xlevel: Option<usize>,
		branches: &[Branch],
		exp: Option<&V>,
		binds: &mut Binds,
	) -> R<Expr> {
		let _ = binds;
		let sty = self.fo(&sty)?;
		let dname: &str = data;
		// a split on a proof, a unit or a class dictionary: one branch, no runtime test
		let trivial = matches!(dname, "Unit" | "Equal")
			|| self.class_datas.contains(data)
			|| self.e.k.is_proof_family(data);
		if dname == "Void" || (branches.is_empty() && !dname.is_empty()) {
			return self.fail_expr(exp, "an impossible case was reached");
		}
		if dname.is_empty() {
			// a Σ: one branch, two fields
			let Value::Sigma(q, a, cl) = &*sty else {
				return Err("a pair split on a non-pair".into());
			};
			let b = &branches[0];
			let depth = self.locs.len();
			let bty = self.inst(cl, var(depth))?;
			let first_rt = *q != Qty::Zero && !self.is_proof_ty(a)? && !self.is_sort(a)?;
			let mut pre: Binds = Vec::new();
			let fst_ent = if first_rt {
				let x = self.fresh("fst");
				let ty = self.tr(a)?;
				pre.push((x.clone(), ty, IrValue::Proj(scrut.clone(), Side::Fst)));
				Ent::Rt(x)
			} else {
				Ent::Erased
			};
			self.push_var(fst_ent, a.clone())?;
			let snd_ent = {
				let x = self.fresh("snd");
				let ty = self.tr(&bty)?;
				let kind = self.bk(Qty::Many, &bty)?;
				if kind == Bk::Rt {
					let side = if first_rt { Side::Rst } else { Side::Fst };
					let src = if first_rt {
						scrut.clone()
					} else {
						scrut.clone()
					};
					let _ = side;
					pre.push((
						x.clone(),
						ty,
						if first_rt {
							IrValue::Proj(src, Side::Rst)
						} else {
							IrValue::Atom(src)
						},
					));
					Ent::Rt(x)
				} else {
					Ent::Erased
				}
			};
			self.push_var(snd_ent, bty)?;
			let body = self.lower_body(&b.body, exp);
			self.pop_locals(2);
			return Ok(wrap_lets(pre, body?));
		}
		let args = match &*sty {
			Value::Data(_, _, args) => args.clone(),
			_ => return Err(format!("a split on `{dname}` whose type is not known")),
		};
		let params: Vec<V> = {
			let d = &self.e.k.datas[data];
			crate::dtt::Kernel::split_args(d, &args).0
		};
		if trivial {
			let b = branches.first().ok_or("an empty split")?;
			let fields = self.ctor_fields(data, b.ctor, &params)?;
			let n = fields.len();
			for (_, dom) in fields {
				self.push_var(Ent::Erased, dom)?;
			}
			let r = self.lower_body(&b.body, exp);
			self.pop_locals(n);
			return r;
		}
		let ctors: Vec<Name> = self.e.k.datas[data]
			.ctors
			.iter()
			.map(|c| c.name.clone())
			.collect();
		let mut arms: Vec<Arm> = Vec::new();
		let mut covered: HashSet<usize> = HashSet::new();
		let lv: Vec<Level> = match &*sty {
			Value::Data(_, lv, _) => lv.clone(),
			_ => Vec::new(),
		};
		for b in branches {
			covered.insert(b.ctor);
			let base = self.locs.len();
			let (fields, res_args) = self.ctor_fields_res(data, b.ctor, &params)?;
			let nf = fields.len();
			// GADT refinement: the constructor's result indices equal the scrutinee's, and the
			// scrutinee is this constructor. Solving a variable refines it for the branch, so the
			// types below (and `tr`) see the types the branch is checked at.
			let mark = self.e.k.refinements.len();
			// erased fields that a relevant index pins down (`Succ n'` against a runtime `n`):
			// (field, runtime Nat variable, predecessors to take)
			let mut forced: Vec<(usize, String, usize)> = Vec::new();
			let possible = {
				let d = self.e.k.datas[data].clone();
				let (_, cidx) = crate::dtt::Kernel::split_args(&d, &res_args);
				let (_, sidx) = crate::dtt::Kernel::split_args(&d, &args);
				for (c, s) in cidx.iter().zip(sidx.iter()) {
					let mut depth = 0;
					let mut c = self.fo(c)?;
					let s = self.fo(s)?;
					while let Value::Con(n, 1, _, a) = &*c.clone() {
						if &**n != "Nat" || a.len() != 1 {
							break;
						}
						depth += 1;
						c = self.fo(&a[0])?;
					}
					if let (Value::Neutral(Head::Var(f), e1), Value::Neutral(Head::Var(sl), e2)) =
						(&*c, &*s)
					{
						if e1.is_empty() && e2.is_empty() && *f >= base && *f < base + nf {
							if let Some(Ent::Rt(x)) = self.locs.get(*sl).map(|l| l.ent.clone()) {
								if depth > 0 {
									forced.push((*f - base, x, depth));
								}
							}
						}
					}
				}
				let mut u = k2s(self.e.k.unify_all(base + nf, &cidx, &sidx))?;
				if matches!(u, crate::dtt::conv::Unif::Ok) {
					if let Some(xl) = xlevel {
						let mut con_args = params.clone();
						con_args.extend((0..nf).map(|i| var(base + i)));
						let con = k2s(self.e.k.mk_con(data, b.ctor, lv.clone(), con_args))?;
						let xv = self.fo(&var(xl))?;
						u = k2s(self.e.k.unify(base + nf, &xv, &con))?;
					}
				}
				!matches!(u, crate::dtt::conv::Unif::Clash)
			};
			if !possible {
				self.e.k.refinements.truncate(mark);
				continue;
			}
			for (_, dom) in &fields {
				self.push_var(Ent::Erased, dom.clone())?;
			}
			let mut pre: Binds = Vec::new();
			let mut kinds = Vec::new();
			for (q, dom) in &fields {
				kinds.push(self.bk(*q, dom)?);
			}
			let rt: Vec<usize> = (0..fields.len()).filter(|i| kinds[*i] == Bk::Rt).collect();
			// the payload and the projections of the runtime fields
			let mut names: HashMap<usize, String> = HashMap::new();
			if dname == "Nat" {
				// Succ n: n = x - 1
				let int = Ty::Int;
				let sub = self.builtin_extern(
					"Int:sub",
					Ty::Fn(
						Box::new(int.clone()),
						Box::new(Ty::Fn(Box::new(int.clone()), Box::new(int.clone()))),
					),
				);
				let t1 = self.fresh("pred_f");
				pre.push((
					t1.clone(),
					Ty::Fn(Box::new(int.clone()), Box::new(int.clone())),
					IrValue::App(sub, scrut.clone()),
				));
				let p = self.fresh("pred");
				pre.push((
					p.clone(),
					int,
					IrValue::App(Atom::Var(t1), Atom::Lit(Literal::Int(1))),
				));
				names.insert(0, p);
			} else if !rt.is_empty() {
				let payload_tys: Vec<Ty> = {
					let mut v = Vec::new();
					for i in &rt {
						v.push(self.tr(&fields[*i].1)?);
					}
					v
				};
				let nested = |tys: &[Ty]| -> Ty {
					tys.iter()
						.rev()
						.skip(1)
						.fold(tys.last().unwrap().clone(), |acc, t| {
							Ty::Product(Box::new(t.clone()), Box::new(acc))
						})
				};
				let u = self.fresh("payload");
				pre.push((
					u.clone(),
					nested(&payload_tys),
					IrValue::Unwrap(scrut.clone()),
				));
				if rt.len() == 1 {
					names.insert(rt[0], u);
				} else {
					let mut cur = u;
					for (k, i) in rt.iter().enumerate() {
						if k + 1 == rt.len() {
							names.insert(*i, cur.clone());
						} else {
							let f = self.fresh("fld");
							pre.push((
								f.clone(),
								payload_tys[k].clone(),
								IrValue::Proj(Atom::Var(cur.clone()), Side::Fst),
							));
							let rest = self.fresh("rest");
							pre.push((
								rest.clone(),
								nested(&payload_tys[k + 1..]),
								IrValue::Proj(Atom::Var(cur.clone()), Side::Rst),
							));
							names.insert(*i, f);
							cur = rest;
						}
					}
				}
			}
			for i in 0..nf {
				if let Some(x) = names.get(&i) {
					if kinds[i] == Bk::Rt {
						self.locs[base + i].ent = Ent::Rt(x.clone());
					}
				}
			}
			// recover an erased index field from the relevant index it is forced by
			for (fi, x, depth) in &forced {
				if kinds[*fi] == Bk::Rt {
					continue;
				}
				let int = Ty::Int;
				let sub = self.builtin_extern(
					"Int:sub",
					Ty::Fn(
						Box::new(int.clone()),
						Box::new(Ty::Fn(Box::new(int.clone()), Box::new(int.clone()))),
					),
				);
				let t1 = self.fresh("pred_f");
				pre.push((
					t1.clone(),
					Ty::Fn(Box::new(int.clone()), Box::new(int.clone())),
					IrValue::App(sub, Atom::Var(x.clone())),
				));
				let p = self.fresh("forced");
				pre.push((
					p.clone(),
					int,
					IrValue::App(Atom::Var(t1), Atom::Lit(Literal::Int(*depth as i32))),
				));
				self.locs[base + *fi].ent = Ent::Rt(p);
			}
			let body = self.lower_body(&b.body, exp);
			self.pop_locals(nf);
			self.e.k.refinements.truncate(mark);
			let body = wrap_lets(pre, body?);
			let pat = match dname {
				"Nat" => {
					if b.ctor == 0 {
						CasePat::Lit(Literal::Int(0))
					} else {
						CasePat::Wild
					}
				}
				"Sum" => CasePat::Ctor(
					if b.ctor == 0 {
						self.lang.item(LangItem::SumLeft)
					} else {
						self.lang.item(LangItem::SumRight)
					}
					.to_string(),
				),
				_ => CasePat::Ctor(format!("{}:{}", dname, ctors[b.ctor])),
			};
			arms.push(Arm { pat, body });
		}
		let total = ctors.len();
		if covered.len() < total {
			let body = self.fail_expr(exp, "an impossible case was reached")?;
			arms.push(Arm {
				pat: CasePat::Wild,
				body,
			});
		}
		// the Nat zero arm must come first
		arms.sort_by_key(|a| matches!(a.pat, CasePat::Wild));
		Ok(Expr::Case(scrut, arms))
	}

	/// a `Split`/`Case` where an atom is needed: a one-shot lambda applied to a dummy
	fn thunk_atom(&mut self, t: &T, exp: Option<&V>, binds: &mut Binds) -> R<(Atom, V)> {
		let e = exp
			.ok_or("cannot lower a match here without its type")?
			.clone();
		let ty = self.tr(&e)?;
		let body = self.lower_body(t, Some(&e))?;
		let u = self.fresh("u");
		let lam = self.fresh("thunk");
		let fty = Ty::Fn(Box::new(Ty::Int), Box::new(ty.clone()));
		binds.push((
			lam.clone(),
			fty,
			IrValue::Lambda(u, Ty::Int, Box::new(body)),
		));
		let r = self.fresh("r");
		binds.push((
			r.clone(),
			ty,
			IrValue::App(Atom::Var(lam), Atom::Lit(Literal::Int(0))),
		));
		Ok((Atom::Var(r), e))
	}

	fn lower_atom(&mut self, t: &T, exp: Option<&V>, binds: &mut Binds) -> R<(Atom, V)> {
		match &**t {
			Term::Var(i) => {
				let l = self
					.locs
					.len()
					.checked_sub(i + 1)
					.ok_or("variable out of scope")?;
				let loc = self.locs[l].clone();
				match loc.ent {
					Ent::Rt(n) => Ok((Atom::Var(n), loc.ty)),
					Ent::Erased => Err("an erased variable is used at run time: it exists only in types, like the index of a \
						 pattern. A `[x : K]` parameter that is passed it here is passed at run time; write `[0 x : K]` \
						 to erase it"
					.into()),
					Ent::Dict(_) => Err("a dictionary is used as a value".into()),
				}
			}
			Term::Lit(l) => Ok(match l {
				Lit::Nat(n) => (self.nat_atom(n)?, Self::data_v("Nat")),
				Lit::Int(i) => (
					Atom::Lit(Literal::Int(
						i32::try_from(*i)
							.map_err(|_| "an Int constant does not fit".to_string())?,
					)),
					Self::glob_v("Int"),
				),
				Lit::Float(f) => (Atom::Lit(Literal::Float(*f)), Self::glob_v("Float")),
				Lit::Char(c) => (Atom::Lit(Literal::Char(*c)), Self::glob_v("Char")),
			}),
			Term::Using(e, _) => self.lower_atom(e, exp, binds),
			Term::Let(..) | Term::Split { .. } | Term::Case { .. } => {
				if let Term::Let(_, ty, val, body) = &**t {
					let tyv = self.ev(ty)?;
					let (atom, _) = self.lower_atom(val, Some(&tyv), binds)?;
					let vv = self.ev(val)?;
					let tk = self.is_sort(&tyv)?;
					let kind = self.bk(Qty::Many, &tyv)?;
					let ent = match (&atom, kind) {
						(Atom::Var(n), Bk::Rt) => Ent::Rt(n.clone()),
						(a, Bk::Rt) => {
							let x = self.fresh("l");
							let ty = self.tr(&tyv)?;
							binds.push((x.clone(), ty, IrValue::Atom(a.clone())));
							Ent::Rt(x)
						}
						_ => Ent::Erased,
					};
					self.push_local(
						Local {
							ent,
							ty: tyv,
							type_kinded: tk,
						},
						vv,
					);
					let r = self.lower_atom(body, exp, binds);
					self.pop_locals(1);
					return r;
				}
				self.thunk_atom(t, exp, binds)
			}
			Term::Lam(q, _, body) => {
				let e = exp.ok_or("cannot lower a lambda without its type")?.clone();
				let ef = self.fo(&e)?;
				let Value::Pi(_, dom, cl) = &*ef else {
					return Err("a lambda against a non-function type".into());
				};
				let kind = self.bk(*q, dom)?;
				let d = self.locs.len();
				let cod = self.inst(cl, var(d))?;
				match kind {
					Bk::Erased => {
						self.push_var(Ent::Erased, dom.clone())?;
						let r = self.lower_atom(body, Some(&cod), binds);
						self.pop_locals(1);
						let (a, _) = r?;
						Ok((a, e))
					}
					// A dictionary is static: applications drop it, so the lambda is the body. A use
					// of the dictionary inside (a method call on it) is not bound to a known instance
					// and is reported where it happens.
					Bk::Dict => {
						self.push_var(Ent::Erased, dom.clone())?;
						let r = self.lower_atom(body, Some(&cod), binds);
						self.pop_locals(1);
						let (a, _) = r?;
						Ok((a, e))
					}
					Bk::Rt => {
						let p = self.fresh("p");
						let pty = self.tr(dom)?;
						self.push_var(Ent::Rt(p.clone()), dom.clone())?;
						let b = self.lower_body(body, Some(&cod));
						self.pop_locals(1);
						let b = b?;
						let x = self.fresh("clo");
						let ty = self.tr(&e)?;
						binds.push((x.clone(), ty, IrValue::Lambda(p, pty, Box::new(b))));
						Ok((Atom::Var(x), e))
					}
				}
			}
			Term::Pair(a, b) => {
				let e = exp.ok_or("cannot lower a pair without its type")?.clone();
				let ef = self.fo(&e)?;
				let Value::Sigma(q, ta, cl) = &*ef else {
					return Err("a pair against a non-pair type".into());
				};
				let erased = *q == Qty::Zero || self.is_proof_ty(ta)? || self.is_sort(ta)?;
				let av = self.ev_for(cl, a)?;
				let tb = self.inst(cl, av)?;
				if erased {
					return self.lower_atom(b, Some(&tb), binds).map(|(x, _)| (x, e));
				}
				let (aa, _) = self.lower_atom(a, Some(ta), binds)?;
				let (ba, _) = self.lower_atom(b, Some(&tb), binds)?;
				let x = self.fresh("pair");
				let ty = self.tr(&e)?;
				binds.push((x.clone(), ty, IrValue::Pair(aa, ba)));
				Ok((Atom::Var(x), e))
			}
			Term::Fst(p) | Term::Snd(p) => {
				let is_fst = matches!(&**t, Term::Fst(_));
				let (pa, pty) = self.lower_atom(p, None, binds)?;
				let pf = self.fo(&pty)?;
				let Value::Sigma(q, ta, cl) = &*pf else {
					return Err("a projection of a non-pair".into());
				};
				let erased = *q == Qty::Zero || self.is_proof_ty(ta)? || self.is_sort(ta)?;
				let (side, rty) = if is_fst {
					(Side::Fst, ta.clone())
				} else {
					let pv = self.ev(p)?;
					let f = k2s(self.e.k.fst(&pv))?;
					(Side::Rst, self.inst(cl, f)?)
				};
				if erased {
					return Ok((pa, rty));
				}
				let x = self.fresh("proj");
				let ty = self.tr(&rty)?;
				binds.push((x.clone(), ty, IrValue::Proj(pa, side)));
				Ok((Atom::Var(x), rty))
			}
			Term::Global(..) | Term::App(..) | Term::Con(..) | Term::Prim(_) => {
				self.lower_app(t, exp, binds)
			}
			Term::Meta(_) => Err("an unsolved metavariable reached erasure".into()),
			Term::Type(_) | Term::Pi(..) | Term::Sigma(..) | Term::Data(..) => {
				Err("a type was used at run time".into())
			}
			Term::Stuck(m) => Err(format!("stuck term: {m}")),
		}
	}

	fn lower_app(&mut self, t: &T, exp: Option<&V>, binds: &mut Binds) -> R<(Atom, V)> {
		let (h, args) = spine_t(t);
		match &**h {
			Term::Global(n, _) => self.lower_global_app(n, &args, binds),
			Term::Con(d, ci, _) => self.lower_con(t, d, *ci, &args, exp, binds),
			Term::Prim(p) => self.lower_prim(*p, &args, binds),
			_ => {
				let (fa, fty) = self.lower_atom(h, None, binds)?;
				let w = self.walk(fty.clone(), &args, binds)?;
				let fty_ir = self.tr(&fty)?;
				let r =
					self.apply_chain(fa, (w.doms.clone(), w.res.clone()), w.atoms, binds, fty_ir)?;
				Ok((r, w.res))
			}
		}
	}

	fn lower_global_app(&mut self, n: &Name, args: &[&T], binds: &mut Binds) -> R<(Atom, V)> {
		let sig = self.global_sig(n)?;
		let w = self.walk(sig, args, binds)?;
		let use_ty = {
			let mut t = self.tr(&w.res)?;
			for d in w.doms.iter().rev() {
				t = Ty::Fn(Box::new(d.clone()), Box::new(t));
			}
			t
		};
		let ir = if let Some((class, j)) = self.selectors.get(n).cloned() {
			// a method of a known dictionary: call the instance's method directly
			let Some(d0) = w.dicts.first().cloned() else {
				return Err(format!("method `{n}` without a dictionary"));
			};
			let _ = class;
			let mut dicts = d0.args.clone();
			dicts.extend(w.dicts[1..].iter().cloned());
			// a method that is an axiom is that axiom
			match self.method_axiom(&d0.inst, j)? {
				Some(ax) if dicts.is_empty() => self.request(Base::Global(ax), vec![])?,
				_ => self.request(Base::Method(d0.inst.clone(), j), dicts)?,
			}
		} else {
			self.request(Base::Global(n.clone()), w.dicts.clone())?
		};
		let f = Atom::Global(ir, use_ty.clone());
		let r = self.apply_chain(f, (w.doms.clone(), w.res.clone()), w.atoms, binds, use_ty)?;
		Ok((r, w.res))
	}

	/// the field of an instance when it is directly an axiom
	fn method_axiom(&mut self, inst: &Name, j: usize) -> R<Option<Name>> {
		let class = self.instance_class(inst)?;
		let np = self.e.classes[&class].nparams;
		let body = self.e.k.globals[inst]
			.body
			.clone()
			.ok_or("an instance without a body")?;
		let mut t = &body;
		while let Term::Lam(_, _, b) = &**t {
			t = b;
		}
		let (_, args) = spine_t(t);
		match args.get(np + j).map(|a| &***a) {
			Some(Term::Global(n, _))
				if self.e.k.globals.get(n).is_some_and(|g| g.body.is_none()) =>
			{
				Ok(Some(n.clone()))
			}
			_ => Ok(None),
		}
	}

	fn lower_prim(&mut self, p: Prim, args: &[&T], binds: &mut Binds) -> R<(Atom, V)> {
		if args.len() != 2 {
			return Err("a partially applied primitive is not supported".into());
		}
		let (name, arg_ty, res_ty, res_v): (&str, Ty, Ty, V) = match p {
			Prim::NatAdd => ("Int:add", Ty::Int, Ty::Int, Self::data_v("Nat")),
			Prim::NatMul => ("Int:mul", Ty::Int, Ty::Int, Self::data_v("Nat")),
			Prim::NatSub => ("Nat:sub", Ty::Int, Ty::Int, Self::data_v("Nat")),
			Prim::NatDiv => ("Int:div", Ty::Int, Ty::Int, Self::data_v("Nat")),
			Prim::NatMod => ("Prelude:mod", Ty::Int, Ty::Int, Self::data_v("Nat")),
			Prim::IntEq => (
				"Int:eq",
				Ty::Int,
				Ty::Named("Bool".into()),
				Self::data_v("Bool"),
			),
			Prim::FloatEq => (
				"Float:eq",
				Ty::Float,
				Ty::Named("Bool".into()),
				Self::data_v("Bool"),
			),
			Prim::CharEq => (
				"Char:eq",
				Ty::Char,
				Ty::Named("Bool".into()),
				Self::data_v("Bool"),
			),
		};
		let argv = match p {
			Prim::IntEq => Self::glob_v("Int"),
			Prim::FloatEq => Self::glob_v("Float"),
			Prim::CharEq => Self::glob_v("Char"),
			_ => Self::data_v("Nat"),
		};
		let a = self.lower_atom(args[0], Some(&argv), binds)?.0;
		let b = self.lower_atom(args[1], Some(&argv), binds)?.0;
		let f2 = Ty::Fn(Box::new(arg_ty.clone()), Box::new(res_ty.clone()));
		let fty = Ty::Fn(Box::new(arg_ty.clone()), Box::new(f2.clone()));
		let g = self.builtin_extern(name, fty);
		let x = self.fresh("pf");
		binds.push((x.clone(), f2, IrValue::App(g, a)));
		let r = self.fresh("pr");
		binds.push((r.clone(), res_ty, IrValue::App(Atom::Var(x), b)));
		Ok((Atom::Var(r), res_v))
	}

	fn lower_con(
		&mut self,
		whole: &T,
		data: &Name,
		ci: usize,
		args: &[&T],
		exp: Option<&V>,
		binds: &mut Binds,
	) -> R<(Atom, V)> {
		let c = self.e.k.datas.get(data).ok_or("unknown constructor")?.ctors[ci].clone();
		let full = c.nparams + c.nfields;
		let env = Env::new(vec![Level::zero(); NLVLS]);
		let mut ty = k2s(self.e.k.eval(&env, &c.ty))?;
		if args.len() < full {
			// eta-expand: \missing -> C args missing
			let e = exp
				.ok_or("a partially applied constructor needs its type")?
				.clone();
			let missing = full - args.len();
			let _ = whole;
			let mut shifted: Vec<T> = Vec::new();
			let ar = self.e.arity_table();
			let fc = move |d: &Name, c: usize| {
				if d.is_empty() {
					2
				} else {
					ar.get(d).and_then(|v| v.get(c)).copied().unwrap_or(0)
				}
			};
			for a in args {
				shifted.push(crate::elab::termutil::shift(a, missing, 0, &fc));
			}
			// the quantities of the missing binders, from the constructor type
			let mut tv = ty.clone();
			for a in args {
				let f = self.fo(&tv)?;
				let Value::Pi(_, _, cl) = &*f else {
					return Err("malformed constructor type".into());
				};
				let av = self.ev_for(cl, a)?;
				tv = self.inst(cl, av)?;
			}
			let mut qs = Vec::new();
			let mut cur = tv;
			let d0 = self.locs.len();
			for k in 0..missing {
				let f = self.fo(&cur)?;
				let Value::Pi(q, _, cl) = &*f else {
					return Err("malformed constructor type".into());
				};
				qs.push(*q);
				cur = self.inst(cl, var(d0 + k))?;
			}
			let mut body: T = Rc::new(Term::Con(data.clone(), ci, vec![]));
			for a in shifted {
				body = Rc::new(Term::App(body, a));
			}
			for k in 0..missing {
				body = Rc::new(Term::App(body, Term::var(missing - 1 - k)));
			}
			for q in qs.iter().rev() {
				body = Rc::new(Term::Lam(*q, "c".into(), body));
			}
			return self.lower_atom(&body, Some(&e), binds);
		}
		let mut kinds: Vec<(Bk, Option<Atom>)> = Vec::new();
		for (k, a) in args.iter().enumerate() {
			let f = self.fo(&ty)?;
			let Value::Pi(q, dom, cl) = &*f else {
				return Err("malformed constructor type".into());
			};
			let bk = if k < c.nparams {
				Bk::Erased
			} else {
				self.bk(*q, dom)?
			};
			let atom = if bk == Bk::Rt {
				Some(self.lower_atom(a, Some(dom), binds)?.0)
			} else {
				None
			};
			let av = self.ev_for(cl, a)?;
			kinds.push((bk, atom));
			ty = self.inst(cl, av)?;
		}
		let res = ty;
		let rty = self.tr(&res)?;
		let rt: Vec<Atom> = kinds.into_iter().filter_map(|(_, a)| a).collect();
		let dname: &str = data;
		let atom = match dname {
			"Nat" if ci == 0 => Atom::Lit(Literal::Int(0)),
			"Nat" => {
				let int = Ty::Int;
				let add = self.builtin_extern(
					"Int:add",
					Ty::Fn(
						Box::new(int.clone()),
						Box::new(Ty::Fn(Box::new(int.clone()), Box::new(int.clone()))),
					),
				);
				let f = self.fresh("succ_f");
				binds.push((
					f.clone(),
					Ty::Fn(Box::new(int.clone()), Box::new(int.clone())),
					IrValue::App(add, rt[0].clone()),
				));
				let r = self.fresh("succ");
				binds.push((
					r.clone(),
					int,
					IrValue::App(Atom::Var(f), Atom::Lit(Literal::Int(1))),
				));
				Atom::Var(r)
			}
			"Unit" => self.unit_atom()?,
			"Equal" => self.unit_atom()?,
			_ if self.e.k.is_proof_family(data) || self.class_datas.contains(data) => {
				self.unit_atom()?
			}
			_ => {
				let cname = match dname {
					"Sum" => if ci == 0 {
						self.lang.item(LangItem::SumLeft)
					} else {
						self.lang.item(LangItem::SumRight)
					}
					.to_string(),
					_ => format!("{}:{}", dname, c.name),
				};
				let payload = match rt.len() {
					0 => None,
					1 => Some(rt[0].clone()),
					_ => {
						// right-nested pairs, built from the back
						let mut tys: Vec<Ty> = Vec::new();
						let _ = &mut tys;
						let mut cur = rt.last().unwrap().clone();
						for a in rt[..rt.len() - 1].iter().rev() {
							let x = self.fresh("cpair");
							binds.push((x.clone(), Ty::Unit, IrValue::Pair(a.clone(), cur)));
							cur = Atom::Var(x);
						}
						Some(cur)
					}
				};
				let x = self.fresh("ctor");
				binds.push((x.clone(), rty, IrValue::Ctor(cname, payload)));
				return Ok((Atom::Var(x), res));
			}
		};
		Ok((atom, res))
	}

	// ------------------------------------------------------------ functions

	fn gen_function(&mut self, inst: &Inst) -> R<Function> {
		self.locs.clear();
		self.e.k.refinements.clear();
		self.env = Env::new(vec![Level::zero(); NLVLS]);
		let mut dicts = inst.dicts.clone().into_iter();
		let (mut term, mut ty, field): (T, V, Option<(Name, usize)>) = match &inst.base {
			Base::Global(n) => {
				let g = self
					.e
					.k
					.globals
					.get(n)
					.cloned()
					.ok_or("unknown definition")?;
				let sig = self.global_sig(n)?;
				(g.body.clone().ok_or("an axiom has no body")?, sig, None)
			}
			Base::Method(i, j) => {
				let g = self.e.k.globals.get(i).cloned().ok_or("unknown instance")?;
				let sig = self.global_sig(i)?;
				(
					g.body.clone().ok_or("an instance without a body")?,
					sig,
					Some((i.clone(), *j)),
				)
			}
		};
		let mut params: Vec<(String, Ty)> = Vec::new();
		let mut phase_field = field.clone();
		loop {
			if let Term::Lam(q, _, body) = &*term.clone() {
				let f = self.fo(&ty)?;
				let Value::Pi(_, dom, cl) = &*f else {
					return Err("a lambda against a non-function type".into());
				};
				let d = self.locs.len();
				let kind = self.bk(*q, dom)?;
				let ent = match kind {
					Bk::Erased => Ent::Erased,
					Bk::Dict => Ent::Dict(dicts.next().ok_or("a dictionary argument is missing")?),
					Bk::Rt => {
						let p = self.fresh("a");
						let pty = self.tr(dom)?;
						params.push((p.clone(), pty));
						Ent::Rt(p)
					}
				};
				self.push_var(ent, dom.clone())?;
				ty = self.inst(cl, var(d))?;
				term = body.clone();
			} else if let Some((i, j)) = phase_field.take() {
				// past the instance's own binders: continue into the method's field
				let class = self.instance_class(&i)?;
				let (np, m) = {
					let c = &self.e.classes[&class];
					(c.nparams, c.methods[j].clone())
				};
				let (_, args) = spine_t(&term);
				let ft = args
					.get(np + j)
					.map(|a| (*a).clone())
					.ok_or("a method field is missing")?;
				let tf = self.fo(&ty)?;
				let Value::Data(_, lv, dargs) = &*tf else {
					return Err("an instance whose type is not a class".into());
				};
				let mut env = Env::new(lv.clone());
				for a in dargs.iter() {
					env = env.push(a.clone());
				}
				ty = k2s(self.e.k.eval(&env, &m.field))?;
				term = ft;
			} else {
				break;
			}
		}
		let ret = self.tr(&ty)?;
		let body = self.lower_body(&term, Some(&ty))?;
		let fty = fn_chain(&params, &ret);
		Ok(Function {
			name: inst.ir.clone(),
			params,
			ret,
			ty: fty,
			body,
			span: self.span,
		})
	}

	fn run(&mut self) -> R<()> {
		while let Some(inst) = self.queue.pop() {
			let f = self
				.gen_function(&inst)
				.map_err(|m| format!("in `{}`: {}", inst.ir, m))?;
			self.functions.push(f);
		}
		Ok(())
	}

	// ------------------------------------------------------------ TypeInfo

	fn type_info(&mut self) -> R<TypeInfo> {
		let mut ti = TypeInfo {
			ctor_ty: HashMap::new(),
			type_ctors: HashMap::new(),
			type_arity: Default::default(),
			aliases: Default::default(),
		};
		let names: Vec<Name> = self.e.k.datas.keys().cloned().collect();
		for n in names {
			let s: &str = &n;
			if matches!(s, "Nat" | "Unit" | "Equal" | "Sum")
				|| self.class_datas.contains(&n)
				|| self.e.k.is_proof_family(&n)
			{
				continue;
			}
			let d = self.e.k.datas[&n].clone();
			ti.type_arity.insert(n.to_string(), d.mask.len());
			let mut cs = Vec::new();
			for (ci, c) in d.ctors.iter().enumerate() {
				cs.push(c.name.to_string());
				self.locs.clear();
				self.env = Env::new(vec![Level::zero(); NLVLS]);
				let env = Env::new(vec![Level::zero(); NLVLS]);
				let mut ty = k2s(self.e.k.eval(&env, &c.ty))?;
				let mut tys: Vec<Ty> = Vec::new();
				for k in 0..(c.nparams + c.nfields) {
					let f = self.fo(&ty)?;
					let Value::Pi(q, dom, cl) = &*f else {
						return Err("malformed constructor type".into());
					};
					let d0 = self.locs.len();
					if k >= c.nparams && self.bk(*q, dom)? == Bk::Rt {
						tys.push(self.tr(dom)?);
					}
					self.push_var(Ent::Erased, dom.clone())?;
					ty = self.inst(cl, var(d0))?;
				}
				let res = self.tr(&ty)?;
				let payload = tys
					.iter()
					.rev()
					.skip(1)
					.fold(tys.last().cloned(), |acc, t| {
						Some(match acc {
							Some(a) => Ty::Product(Box::new(t.clone()), Box::new(a)),
							None => t.clone(),
						})
					});
				let sty = match (tys.len(), payload) {
					(0, _) | (_, None) => res,
					(_, Some(p)) => Ty::Fn(Box::new(p), Box::new(res)),
				};
				ti.ctor_ty.insert(format!("{}:{}", n, c.name), sty);
				let _ = ci;
			}
			cs.sort();
			cs.dedup();
			ti.type_ctors.insert(n.to_string(), cs);
		}
		self.locs.clear();
		self.env = Env::new(vec![Level::zero(); NLVLS]);
		Ok(ti)
	}
}

/// lower everything reachable from `entry` (and the extra roots)
pub fn erase(
	e: &mut Elab,
	lang: &Lang,
	entry: &str,
	roots: &[&str],
	span: Span,
) -> Result<Erased, Vec<Diagnostic>> {
	let diag = |m: String| {
		vec![Diagnostic::error(
			format!("could not lower to IR: {m}"),
			Some(span),
		)]
	};
	if !e.k.globals.contains_key(entry) {
		return Err(vec![Diagnostic::error(
			format!("the entry point `{entry}` is not defined"),
			None,
		)]);
	}
	let mut er = Er::new(e, lang, span);
	er.e.k.refuel();
	let mut all = vec![entry];
	all.extend_from_slice(roots);
	for r in all {
		if er.e.k.globals.contains_key(r) {
			er.request(Base::Global(r.into()), vec![]).map_err(diag)?;
		}
	}
	er.run().map_err(diag)?;
	let ti = er.type_info().map_err(diag)?;
	let program = IrProgram {
		functions: std::mem::take(&mut er.functions),
		externs: std::mem::take(&mut er.externs),
	};
	Ok(Erased { program, ti })
}
