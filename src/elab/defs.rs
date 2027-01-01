//! Definitions, `type` declarations and the module driver.
//!
//! * A definition is elaborated with itself bound as a variable (monomorphic recursion), that
//!   variable is then replaced by the global applied to the type parameters.
//! * Type parameters become implicit binders of quantity 0, their kinds inferred by closed
//!   kind metavariables (defaulted to `Type l`).
//! * A `type` declaration is a *data type* when its body is a sum of constructors, and an
//!   *alias* when it resolves to existing names. Header positions are classified as
//!   parameters or indices by uniformity over the constructor results. Free names in a
//!   constructor are bound as erased implicit fields, and a constructor has one explicit field.
//! * To finish an item: replace solved metavariables (beta-reducing), run the kernel once
//!   with the level variables open so that the constraints the elaborator could not know
//!   (implicit arguments carry no types) are generated, solve the levels, generalize the
//!   levels left free in the signature into level parameters, and re-check strictly.
//! * Module items that fail are retried until no progress, so forward references and
//!   instances are order-independent.

use super::expr::S;
use super::termutil::{Arity, map_children, map_levels, shift, subst};
use super::trace;
use super::{Binder, ER, Elab, ElabError, GEntry, eerr};
use crate::dtt::GlobalDef;
use crate::dtt::check::Ctx;
use crate::dtt::level::{Level, LevelConstraint, solve_open, solve_open_progress};
use crate::dtt::nbe::{Head, V, Value};
use crate::dtt::term::{Name, Qty, T, Term};
use crate::parser::{
	Binding, Constraint, Expr, KindAst, Program, Quantity, Span, Spanned, TopLevel, Type,
	TypeHeader,
};
use std::collections::HashMap;
use std::rc::Rc;

pub(super) struct BinderInfo {
	pub name: String,
	pub q: Qty,
	pub dom_t: T,
	pub kind: Binder,
}

pub(super) fn pi_chain(infos: &[BinderInfo], inner: T) -> T {
	infos.iter().rev().fold(inner, |acc, b| {
		Rc::new(Term::Pi(b.q, b.name.as_str().into(), b.dom_t.clone(), acc))
	})
}

pub(super) fn lam_chain(infos: &[BinderInfo], inner: T) -> T {
	infos.iter().rev().fold(inner, |acc, b| {
		Rc::new(Term::Lam(b.q, b.name.as_str().into(), acc))
	})
}

fn spine_t(t: &T) -> (T, Vec<T>) {
	let mut args = Vec::new();
	let mut h = t.clone();
	while let Term::App(f, a) = &*h.clone() {
		args.push(a.clone());
		h = f.clone();
	}
	args.reverse();
	(h, args)
}

pub(super) fn count_lams(t: &T) -> usize {
	let mut n = 0;
	let mut b = t;
	while let Term::Lam(_, _, inner) = &**b {
		n += 1;
		b = inner;
	}
	n
}

pub(super) fn arity_fn(ar: &HashMap<Name, Vec<usize>>) -> impl Fn(&Name, usize) -> usize + '_ {
	move |d: &Name, c: usize| {
		if d.is_empty() {
			2
		} else {
			ar.get(d).and_then(|v| v.get(c)).copied().unwrap_or(0)
		}
	}
}

/// replace `Global(name, [])` / `Data(name, [])` (an in-progress reference) by one that
/// carries the level parameters
pub(super) fn fix_self(
	t: &T,
	name: &Name,
	params: &[Level],
	fc: &dyn Fn(&Name, usize) -> usize,
) -> T {
	match &**t {
		Term::Global(n, lv) if n == name && lv.is_empty() => {
			Rc::new(Term::Global(n.clone(), params.to_vec()))
		}
		Term::Data(n, lv) if n == name && lv.is_empty() => {
			Rc::new(Term::Data(n.clone(), params.to_vec()))
		}
		Term::Con(n, i, lv) if n == name && lv.is_empty() => {
			Rc::new(Term::Con(n.clone(), *i, params.to_vec()))
		}
		_ => map_children(t, 0, fc, &mut |c, _| fix_self(c, name, params, fc)),
	}
}

fn qty_of(q: Quantity) -> Qty {
	match q {
		Quantity::Zero => Qty::Zero,
		Quantity::One => Qty::One,
		Quantity::Omega => Qty::Many,
	}
}

fn kind_is_type_like(k: &KindAst) -> bool {
	match k {
		KindAst::Type => true,
		KindAst::Data(_) => false,
		KindAst::Arrow(_, b) => kind_is_type_like(b),
		// `(l : List Int)`: a value, whatever the type is
		KindAst::Term(_) => false,
	}
}

fn spine_syn(t: &Spanned<Type>) -> (&Spanned<Type>, Vec<&Spanned<Type>>) {
	let mut args = Vec::new();
	let mut h = t;
	while let Type::App(f, a) = &h.item {
		args.push(&**a);
		h = f;
	}
	args.reverse();
	(h, args)
}

fn sum_arms<'a>(t: &'a Spanned<Type>, out: &mut Vec<&'a Spanned<Type>>) {
	match &t.item {
		Type::Sum(a, b) => {
			sum_arms(a, out);
			sum_arms(b, out);
		}
		_ => out.push(t),
	}
}

pub(super) fn free_names_ty(t: &Spanned<Type>, bound: &mut Vec<String>, out: &mut Vec<String>) {
	match &t.item {
		Type::Var(n) => {
			if !n.contains(':') && !bound.contains(n) && !out.contains(n) {
				out.push(n.clone());
			}
		}
		Type::Fn(a, b)
		| Type::Sum(a, b)
		| Type::Product(a, b)
		| Type::App(a, b)
		| Type::Annot(a, b) => {
			free_names_ty(a, bound, out);
			free_names_ty(b, bound, out);
		}
		Type::Pi(_, x, a, b) | Type::Sigma(_, x, a, b) => {
			free_names_ty(a, bound, out);
			bound.push(x.clone());
			free_names_ty(b, bound, out);
			bound.pop();
		}
		Type::Term(e) => free_names_expr(e, bound, out),
		_ => {}
	}
}

fn free_names_expr(e: &Spanned<Expr>, bound: &mut Vec<String>, out: &mut Vec<String>) {
	match &e.item {
		Expr::Qualified(q) => {
			if let [n] = q.0.as_slice() {
				if !bound.contains(n) && !out.contains(n) {
					out.push(n.clone());
				}
			}
		}
		Expr::App(a, b) | Expr::Product(a, b) => {
			free_names_expr(a, bound, out);
			free_names_expr(b, bound, out);
		}
		Expr::Fn(x, b) => {
			bound.push(x.item.clone());
			free_names_expr(b, bound, out);
			bound.pop();
		}
		Expr::Let(x, ann, v, b) => {
			if let Some(t) = ann {
				free_names_ty(t, bound, out);
			}
			free_names_expr(v, bound, out);
			bound.push(x.item.clone());
			free_names_expr(b, bound, out);
			bound.pop();
		}
		Expr::Type(t) => free_names_ty(t, bound, out),
		Expr::Named(_, v) => free_names_expr(v, bound, out),
		_ => {}
	}
}

/// a definition in a recursive group is declared before its body is elaborated, so its type
/// cannot be left for the body to determine
fn untyped_recursive(b: &Binding, what: &str) -> ElabError {
	ElabError::new(format!(
		"`{}` has no type annotation, but it is part of a group of mutually recursive definitions ({what})",
		b.name.item
	))
	.at(b.name.span)
	.help("write its type: `let name : Type = ...`")
}

/// a member of a group of mutually recursive definitions: the module it is elaborated in, its
/// binding, its span, and its global name where that is not the binding's name in the module
type GroupMember<'a> = (String, &'a Binding, Span, Option<String>);

/// the names a binding's value mentions (shadowing by lambdas and pattern variables is
/// respected), including those inside its own `&` definitions
fn binding_refs(b: &Binding, out: &mut Vec<String>) {
	if let Some(v) = &b.value {
		expr_refs(v, &mut Vec::new(), out);
	}
	for w in &b.with_clauses {
		binding_refs(&w.item, out);
	}
}

fn pattern_vars(p: &Spanned<crate::parser::Pattern>, out: &mut Vec<String>) {
	use crate::parser::Pattern;
	match &p.item {
		Pattern::Variable(n) => out.push(n.clone()),
		Pattern::Constructor(_, s) | Pattern::Left(s) | Pattern::Right(s) => pattern_vars(s, out),
		Pattern::Product(a, b) => {
			pattern_vars(a, out);
			pattern_vars(b, out);
		}
		Pattern::And(ps) => {
			for p in ps {
				pattern_vars(p, out);
			}
		}
		Pattern::Hole | Pattern::Literal(_) => {}
	}
}

fn expr_refs(e: &Spanned<Expr>, bound: &mut Vec<String>, out: &mut Vec<String>) {
	match &e.item {
		Expr::Qualified(q) => {
			if let [n] = q.0.as_slice() {
				if !bound.contains(n) {
					out.push(n.clone());
				}
			} else if q.0.len() > 1 {
				out.push(q.0.join(":"));
			}
		}
		Expr::App(a, b) | Expr::Product(a, b) => {
			expr_refs(a, bound, out);
			expr_refs(b, bound, out);
		}
		Expr::Fn(x, b) => {
			bound.push(x.item.clone());
			expr_refs(b, bound, out);
			bound.pop();
		}
		Expr::Let(x, _, v, b) => {
			expr_refs(v, bound, out);
			bound.push(x.item.clone());
			expr_refs(b, bound, out);
			bound.pop();
		}
		Expr::Match(clauses) => {
			for (pats, rhs) in clauses {
				let mark = bound.len();
				for p in pats {
					pattern_vars(p, bound);
				}
				expr_refs(rhs, bound, out);
				bound.truncate(mark);
			}
		}
		Expr::Named(_, v) => expr_refs(v, bound, out),
		Expr::Type(_) | Expr::Hole | Expr::Literal(_) => {}
	}
}

pub(super) struct FinData {
	pub sig: T,
	pub ctors: Vec<(Name, T)>,
	pub extra: Vec<T>,
	pub np: u32,
	pub levels: Vec<Level>,
}

struct Arm<'a> {
	name: String,
	field: Option<&'a Spanned<Type>>,
	result: Option<&'a Spanned<Type>>,
	span: Span,
}

impl Elab {
	// why did they call this zonking lmfao

	pub fn arity_table(&self) -> HashMap<Name, Vec<usize>> {
		self.k
			.datas
			.iter()
			.map(|(n, d)| (n.clone(), d.ctors.iter().map(|c| c.nfields).collect()))
			.collect()
	}

	/// The unsolved metavariables in `t`, once each, in order of appearance (solved ones are
	/// looked through): with the number of binders it sits under in `t` and its arguments (as
	/// variable indices) at its first occurrence, `None` if they are not all variables.
	fn unsolved_in(
		&mut self,
		t: &T,
		out: &mut Vec<(usize, Option<(usize, Vec<usize>)>)>,
		inner: usize,
		depth: u32,
	) {
		if depth > 200 {
			return;
		}
		let (head, args) = spine_t(t);
		if let Term::Meta(m) = &*head {
			match self.k.metas[*m].sol.clone() {
				Some(sol) => {
					if let Ok(st) = self.k.quote(0, &sol) {
						self.unsolved_in(&st, out, inner, depth + 1);
					}
				}
				None => {
					if !out.iter().any(|(x, _)| x == m) {
						let vars: Option<Vec<usize>> = args
							.iter()
							.map(|a| match &**a {
								Term::Var(i) => Some(*i),
								_ => None,
							})
							.collect();
						out.push((*m, vars.map(|v| (inner, v))));
					}
				}
			}
			for a in &args {
				self.unsolved_in(a, out, inner, depth);
			}
			return;
		}
		let ar = self.arity_table();
		let fc = arity_fn(&ar);
		map_children(t, inner, &fc, &mut |c, d| {
			self.unsolved_in(c, out, d, depth);
			c.clone()
		});
	}

	fn unsolved(&self, m: usize) -> ElabError {
		let mut e = ElabError::new("cannot infer this: a metavariable is left unsolved")
			.help("add a type annotation, or an explicit argument");
		e.span = self.meta_spans.get(m).copied().flatten();
		e
	}

	/// Replace solved metavariables by their solutions, beta-reducing the application of a
	/// solution to its arguments. Fails on a metavariable that is still unsolved.
	pub fn zonk(&mut self, t: &T) -> ER<T> {
		let ar = self.arity_table();
		self.zonk_rec(t, &ar, 0)
	}

	/// `lift n as f dict b g x1 .. xm` with a known telescope `as = [a1, .., ak]` is
	/// `\g x1..xk. apply (.. (map g x1) ..) xk`, applied to what follows `b`. The definition
	/// of `lift` recurses on `as`, which has no run-time form, so a call that leaves `as` open
	/// cannot be lowered; with `as` written out the recursion is finished here, by evaluating
	/// `lift` at its first five arguments and quoting what comes out. The result is bound by a
	/// `let` that states its type, because the kernel checks a lambda against a known type and
	/// cannot infer one. A `lift` whose telescope is not written out is left alone.
	fn unroll_lift(&mut self, head: &T, zargs: &[T], fc: Arity) -> ER<Option<T>> {
		use crate::dtt::nbe::{var, Env, Value};
		let Some(tys) = telescope_items(&zargs[1]) else {
			return Ok(None);
		};
		if tys.len() > 32 {
			return Ok(None);
		}
		let Term::Global(name, lv) = &**head else {
			return Ok(None);
		};
		let Some(gty) = self.k.globals.get(name).map(|g| g.ty.clone()) else {
			return Ok(None);
		};
		// the variables the arguments mention are held as neutral values, so the result
		// quotes back to terms over the same binders
		let mut d = 0;
		for a in &zargs[..5] {
			free_depth(a, 0, fc, &mut d);
		}
		let mut env = Env::new(vec![]);
		for i in 0..d {
			env = env.push(var(i));
		}
		// `lift` unfolds once `g` is there too: apply it to a variable standing for `g`
		let app = Term::app(head.clone(), zargs[..5].iter().cloned());
		let v = self.k.eval(&env, &app)?;
		let v = self.k.apply(&v, var(d))?;
		let inner = self.unroll_nf(d + 1, &v)?;
		if matches!(&*spine_t(&inner).0, Term::Global(n, _) if &**n == "lift" || n.starts_with("lift&")) {
			// still a call of the recursion: it did not finish
			return Ok(None);
		}
		let body: T = Rc::new(Term::Lam(Qty::Many, "g".into(), inner));
		let mut tyv = self.k.eval(&Env::new(lv.clone()), &gty)?;
		for a in &zargs[..5] {
			let av = self.k.eval(&env, a)?;
			tyv = match &*tyv {
				Value::Pi(_, _, cl) => self.k.inst(cl, av)?,
				_ => return Ok(None),
			};
		}
		let ty = self.k.quote(d, &tyv)?;
		let bound: T = Rc::new(Term::Let("lift".into(), ty, body, Term::var(0)));
		Ok(Some(
			zargs[5..]
				.iter()
				.fold(bound, |f, a| Rc::new(Term::App(f, a.clone()))),
		))
	}

	/// `v` as a term, with the definitions of the `lift` group unfolded wherever they are
	/// saturated, also when the result is a function (a plain quote leaves those folded).
	fn unroll_nf(&mut self, depth: usize, v: &V) -> ER<T> {
		use crate::dtt::nbe::{var, Head, Value};
		let mut v = self.k.force(v)?;
		for _ in 0..10_000 {
			let next = match &*v {
				Value::Neutral(Head::Global(n, lv), sp) if &**n == "lift" || n.starts_with("lift&") => {
					self.k.unfold_raw(n, lv, sp)?
				}
				_ => None,
			};
			match next {
				Some(r) => v = self.k.force(&r)?,
				None => break,
			}
		}
		match &*v {
			Value::Lam(q, c) => {
				let body = self.k.inst(c, var(depth))?;
				Ok(Rc::new(Term::Lam(*q, "x".into(), self.unroll_nf(depth + 1, &body)?)))
			}
			_ => Ok(self.k.quote(depth, &v)?),
		}
	}

	fn zonk_rec(&mut self, t: &T, ar: &HashMap<Name, Vec<usize>>, depth: u32) -> ER<T> {
		let fc = arity_fn(ar);
		let (head, args) = spine_t(t);
		if let Term::Meta(m) = &*head {
			return match self.k.metas[*m].sol.clone() {
				Some(sol) => {
					if depth > 500 {
						return Err(ElabError::new("a metavariable solution refers to itself"));
					}
					let st = self.k.quote(0, &sol)?;
					let st = self.zonk_rec(&st, ar, depth + 1)?;
					let mut zargs = Vec::new();
					for a in &args {
						zargs.push(self.zonk_rec(a, ar, depth)?);
					}
					Ok(beta(&st, &zargs, &fc))
				}
				None if self.type_metas.contains(m) => {
					// unconstrained: the unit type, abstracted over the metavariable's spine
					let mut u: T = Term::data("Unit", vec![]);
					for _ in 0..args.len() {
						u = Rc::new(Term::Lam(Qty::Many, "_".into(), u));
					}
					let uv = self.k.eval(&crate::dtt::nbe::Env::new(vec![]), &u)?;
					self.set_solution(*m, uv);
					self.zonk_rec(t, ar, depth + 1)
				}
				None => Err(self.unsolved(*m)),
			};
		}
		// a composition: look at the whole spine, once its arguments are solved
		if let Term::Global(name, _) = &*head {
			if matches!(&**name, "B" | "comp") && args.len() >= 4 {
				let mut zargs = Vec::new();
				for a in &args {
					zargs.push(self.zonk_rec(a, ar, depth)?);
				}
				// `B n as b c f g`: the arity `n` only exists to be given by name
				if let Some(r) = unroll_compose(&zargs[1..], &fc) {
					return Ok(r);
				}
				return Ok(zargs
					.iter()
					.fold(head.clone(), |f, a| Rc::new(Term::App(f, a.clone()))));
			}
			// `lift n as f dict b g x1 .. xm`: the same for the variadic lift
			if &**name == "lift" && args.len() >= 5 {
				let mut zargs = Vec::new();
				for a in &args {
					zargs.push(self.zonk_rec(a, ar, depth)?);
				}
				if let Some(r) = self.unroll_lift(&head, &zargs, &fc)? {
					return Ok(r);
				}
				return Ok(zargs
					.iter()
					.fold(head.clone(), |f, a| Rc::new(Term::App(f, a.clone()))));
			}
		}
		let mut error: Option<ElabError> = None;
		let r = map_children(t, 0, &fc, &mut |c, _| {
			if error.is_some() {
				return c.clone();
			}
			match self.zonk_rec(c, ar, depth) {
				Ok(x) => x,
				Err(e) => {
					error = Some(e);
					c.clone()
				}
			}
		});
		match error {
			Some(e) => Err(e),
			None => Ok(r),
		}
	}

	/// a closed kind metavariable (for the positions of a data type)
	pub(super) fn fresh_kind(&mut self, kinds: &mut Vec<V>) -> (T, V) {
		let (t, v) = self.fresh_meta(&Ctx::new(vec![]));
		kinds.push(v.clone());
		(t, v)
	}

	/// a kind metavariable for a binder: it may depend on the binders before it (`x : a`)
	pub(super) fn fresh_kind_in(&mut self, cx: &Ctx, kinds: &mut Vec<V>) -> (T, V) {
		let (t, v) = self.fresh_meta(cx);
		kinds.push(v.clone());
		(t, v)
	}

	/// a kind written out: its term, and the value that is the binder's type
	fn kind_type(&mut self, cx: &Ctx, k: &KindAst, span: Span) -> ER<(T, V)> {
		match k {
			KindAst::Type => {
				let l = self.fresh_level();
				let t = Rc::new(Term::Type(l));
				let v = self.eval_closed(&t)?;
				Ok((t, v))
			}
			KindAst::Data(n) => self.data_kind(n, span),
			// `(l : List Int)`, `(xs : Vec n a)`: elaborated where the binder stands, so it may
			// use the binders before it
			KindAst::Term(ann) => {
				let (t, _) = self.infer_sort(cx, S::T(&ann.0))?;
				let v = self.k.eval(&cx.env, &t)?;
				Ok((t, v))
			}
			KindAst::Arrow(a, b) => {
				let (ta, _) = self.kind_type(cx, a, span)?;
				let (tb, _) = self.kind_type(cx, b, span)?;
				let t = Rc::new(Term::Pi(Qty::Many, "_".into(), ta, tb));
				let v = self.eval_closed(&t)?;
				Ok((t, v))
			}
		}
	}

	/// `(n : Nat)`: the kind is the data type `Nat`
	fn data_kind(&mut self, n: &str, span: Span) -> ER<(T, V)> {
		match self.lookup(n) {
			Some(e @ (GEntry::Data { .. } | GEntry::Def { .. } | GEntry::Pending { .. })) => {
				let cx = Ctx::new(vec![]);
				let (t, _) = self.infer_global_entry(&cx, e)?;
				let v = self.eval_closed(&t)?;
				Ok((t, v))
			}
			Some(_) => eerr(
				span,
				format!("`{n}` is not a type, so it cannot be the kind of a variable"),
			),
			None => Err(ElabError::new(format!("`{n}` is not a type or a class"))
				.at(span)
				.help("declare it as a `class`, or give a type as the kind")),
		}
	}

	pub(super) fn default_kinds(&mut self, kinds: &[V]) -> ER<()> {
		for k in kinds {
			let f = self.k.force(k)?;
			if let Value::Neutral(Head::Meta(_), sp) = &*f {
				// created in a context of `sp.len()` variables
				let l = self.fresh_level();
				self.unify(sp.len(), &f, &Rc::new(Value::Type(l)))?;
			}
		}
		Ok(())
	}

	pub(super) fn no_postponed(&mut self, span: Span) -> ER<()> {
		// solving a dictionary can decide a type, and the other way round
		for _ in 0..4 {
			self.retry_postponed().map_err(|e| e.at(span))?;
			self.solve_goals(false).map_err(|e| e.at(span))?;
			// an arity that only a computed type mentions (`Fn ?as b`)
			if self.narrow_postponed(false, 0).map_err(|e| e.at(span))? {
				self.retry_postponed().map_err(|e| e.at(span))?;
			}
		}
		self.retry_postponed().map_err(|e| e.at(span))?;
		self.tie_solved_telescopes().map_err(|e| e.at(span))?;
		// nothing more will be learned: an arity that the types leave open is one argument
		while !self.postponed.is_empty()
			&& self.narrow_postponed(true, 0).map_err(|e| e.at(span))?
		{
			self.retry_postponed().map_err(|e| e.at(span))?;
			self.solve_goals(false).map_err(|e| e.at(span))?;
		}
		self.tie_solved_telescopes().map_err(|e| e.at(span))?;
		if let Some(p) = self.postponed.first() {
			let (a, b) = (
				self.k.show(p.depth, &p.a, &[]),
				self.k.show(p.depth, &p.b, &[]),
			);
			return eerr(
				span,
				format!("cannot decide whether `{a}` and `{b}` are equal: add a type annotation"),
			);
		}
		self.solve_goals(true).map_err(|e| e.at(span))?;
		Ok(())
	}

	pub(super) fn elab_binders(
		&mut self,
		cs: &[Spanned<Constraint>],
		kinds: &mut Vec<V>,
	) -> ER<(Ctx, Vec<BinderInfo>)> {
		self.elab_binders_from(&Ctx::new(vec![]), cs, kinds, &[])
	}

	/// Binders after the context `cx0`. A binder `(a : C, D)` is a type variable followed by
	/// one dictionary binder per class; `extra` lists constraints that were inferred for
	/// variables of this definition (variable, class) and are added the same way.
	pub(super) fn elab_binders_from(
		&mut self,
		cx0: &Ctx,
		cs: &[Spanned<Constraint>],
		kinds: &mut Vec<V>,
		extra: &[(String, Name)],
	) -> ER<(Ctx, Vec<BinderInfo>)> {
		let mut cx = cx0.clone();
		let mut infos = Vec::new();
		for c in cs {
			let c = &c.item;
			let span = c.type_var.span;
			let var = &c.type_var.item;
			let mut classes: Vec<Name> = Vec::new();
			let mut data_kind: Option<&Spanned<String>> = None;
			for cn in &c.class_names {
				match self.lookup(&cn.item) {
					Some(GEntry::Class { kname }) => classes.push(kname),
					_ => {
						if data_kind.is_some() {
							return eerr(
								span,
								"a variable has one kind: several non-class names after `:`",
							);
						}
						data_kind = Some(cn);
					}
				}
			}
			if data_kind.is_some() && !classes.is_empty() {
				return eerr(
					span,
					"a variable cannot have both a kind and class constraints",
				);
			}
			let (dom_t, dom_v, q) = if let Some(k) = &c.kind {
				let (t, v) = self.kind_type(&cx, k, span)?;
				(
					t,
					v,
					if kind_is_type_like(k) {
						Qty::Zero
					} else {
						qty_of(c.quantity)
					},
				)
			} else if let Some(first) = data_kind {
				// `[x : a]` in a signature: a local type variable is not a global data type
				if self.lookup(&first.item).is_none()
					&& let Some(pos) = cx.names.iter().rposition(|n| n == &first.item)
				{
					let t = Rc::new(Term::Var(cx.depth() - 1 - pos));
					let v = cx.env.vals[pos].clone();
					(t, v, Qty::Zero)
				} else {
					let (t, v) = self.data_kind(&first.item, first.span)?;
					(t, v, qty_of(c.quantity))
				}
			} else {
				// an unannotated type parameter, or one with class constraints: erased, with an
				// inferred kind
				let (t, v) = self.fresh_kind_in(&cx, kinds);
				(t, v, Qty::Zero)
			};
			let var_level = cx.depth();
			cx = cx.bind(var, dom_v, q);
			infos.push(BinderInfo {
				name: var.clone(),
				q,
				dom_t,
				kind: Binder::Implicit,
			});
			for (_, k) in extra.iter().filter(|(v, _)| v == var) {
				if !classes.contains(k) {
					classes.push(k.clone());
				}
			}
			for class in classes {
				let (dt, dv) = self.dict_binder(&cx, var_level, &class, span)?;
				let short = class.rsplit(':').next().unwrap_or(&class).to_string();
				cx = cx.bind(&format!("§dict_{short}_{var}"), dv, Qty::Many);
				infos.push(BinderInfo {
					name: format!("§dict_{short}_{var}"),
					q: Qty::Many,
					dom_t: dt,
					kind: Binder::Instance,
				});
			}
		}
		Ok((cx, infos))
	}

	pub fn def_key(&self, name: &str) -> String {
		if self.module.is_empty() || self.module == "Prelude" {
			name.to_string()
		} else {
			format!("{}:{}", self.module, name)
		}
	}

	/// A definition is elaborated; if a dictionary it needs cannot be found for one of its own
	/// type variables, that constraint is inferred and the definition is elaborated again with
	/// it in its header (`flat_map` and `is_default` in the old Prelude rely on this).
	fn elab_binding(&mut self, b: &Binding, span: Span) -> ER<()> {
		let key = self.def_key(&b.name.item);
		self.elab_binding_keyed(b, key, span)
	}

	/// the definitions registered since `mark` are dropped (the item failed, or is retried)
	fn discard_created(&mut self, mark: usize) {
		for key in self.created.drain(mark..).collect::<Vec<_>>() {
			self.globals.remove(&key);
			self.k.globals.remove(key.as_str());
		}
	}

	fn elab_binding_keyed(&mut self, b: &Binding, key: String, span: Span) -> ER<()> {
		self.elab_binding_extra(b, key, span, Vec::new())
			.map(|_| ())
	}

	/// As `elab_binding_keyed`, starting from the constraints already known for the definition;
	/// returns the full list of inferred constraints it ended up with.
	fn elab_binding_extra(
		&mut self,
		b: &Binding,
		key: String,
		span: Span,
		init: Vec<(String, Name)>,
	) -> ER<Vec<(String, Name)>> {
		let mut extra: Vec<(String, Name)> = init;
		let cmark = self.created.len();
		let lmark = self.local_defs.len();
		let meta_mark = self.metas_mark();
		for attempt in 0..8 {
			self.tnote(|| {
				format!(
					"`{key}`: attempt {}/8, {} inferred constraint(s)",
					attempt + 1,
					extra.len()
				)
			});
			let r = self.elab_binding_with(b, &key, span, &extra);
			self.local_defs.truncate(lmark);
			match r {
				Err(e) if e.generalize.is_some() => {
					let n = e.generalize.unwrap_or(0);
					self.tlog(|| {
						format!(
							"  retry `{key}` (attempt {}): generalize over {n} type parameter(s)",
							attempt + 1
						)
					});
					self.generalize.insert(key.clone(), n);
					self.discard_created(cmark);
					self.reset_transient();
					self.truncate_metas(meta_mark);
				}
				Err(e) if !e.needs.is_empty() => {
					self.tlog(|| {
						format!(
							"  retry `{key}` (attempt {}): needs {:?}",
							attempt + 1,
							e.needs
						)
					});
					let mut added = false;
					for n in &e.needs {
						if !extra.contains(n) {
							extra.push(n.clone());
							added = true;
						}
					}
					self.discard_created(cmark);
					if !added {
						return Err(e);
					}
					self.reset_transient();
					self.truncate_metas(meta_mark);
				}
				Err(e) => {
					self.discard_created(cmark);
					self.reset_transient();
					self.truncate_metas(meta_mark);
					return Err(e);
				}
				Ok(()) => {
					self.generalize.remove(&key);
					return Ok(extra);
				}
			}
		}
		self.discard_created(cmark);
		self.reset_transient();
		self.truncate_metas(meta_mark);
		self.generalize.remove(&key);
		eerr(span, "too many inferred constraints")
	}

	/// The `&` definitions of a binding are closed: siblings of each other and of the value,
	/// capturing no variable (the parent's parameters are bound inside its value). So each is
	/// lifted to a global named `parent&clause`, elaborated before the things that use it, in
	/// dependency order, and visible by its own name in the parent's value, its siblings, and
	/// whatever they contain.
	///
	/// They may be recursive too: an `&` definition may call the definition it belongs to, and
	/// `&` definitions may call each other in a cycle. Those that are not part of any such
	/// recursion are elaborated first, as above. A cycle among `&` definitions is a group of
	/// mutually recursive definitions (`elab_group`). The `&` definitions that reach the parent
	/// (they call it, or call something that does) form one group with the parent itself; then
	/// the parent is elaborated here, as a member of that group, and the result is `true`, so
	/// the caller is done. Members of a recursive group need type annotations.
	fn elab_with_clauses(
		&mut self,
		b: &Binding,
		key: &str,
		span: Span,
		extra: &[(String, Name)],
	) -> ER<bool> {
		let cs = &b.with_clauses;
		if cs.is_empty() || self.clause_families.contains(key) {
			return Ok(false);
		}
		let names: Vec<&str> = cs.iter().map(|c| c.item.name.item.as_str()).collect();
		for (i, n) in names.iter().enumerate() {
			if names[..i].contains(n) {
				return eerr(
					cs[i].item.name.span,
					format!("the local definition `{n}` is defined twice"),
				);
			}
		}
		let n = cs.len();
		// what each `&` definition mentions: the siblings it uses, and whether it uses the parent
		let mut deps: Vec<Vec<usize>> = Vec::new();
		let mut calls_parent = vec![false; n];
		for (i, c) in cs.iter().enumerate() {
			let mut refs = Vec::new();
			binding_refs(&c.item, &mut refs);
			deps.push(
				(0..n)
					.filter(|&j| j != i && refs.iter().any(|r| r == names[j]))
					.collect(),
			);
			calls_parent[i] = refs.iter().any(|r| *r == b.name.item || r == key);
		}
		// reachability between siblings
		let mut reach = vec![vec![false; n]; n];
		for i in 0..n {
			for &j in &deps[i] {
				reach[i][j] = true;
			}
		}
		for k in 0..n {
			for i in 0..n {
				if reach[i][k] {
					for j in 0..n {
						if reach[k][j] {
							reach[i][j] = true;
						}
					}
				}
			}
		}
		// the ones that reach the parent
		let tied: Vec<bool> = (0..n)
			.map(|i| calls_parent[i] || (0..n).any(|j| reach[i][j] && calls_parent[j]))
			.collect();
		// the others, grouped: a cycle of siblings is one unit, any other sibling is its own
		let mut unit_of = vec![usize::MAX; n];
		let mut units: Vec<Vec<usize>> = Vec::new();
		for i in 0..n {
			if tied[i] || unit_of[i] != usize::MAX {
				continue;
			}
			let unit: Vec<usize> = (0..n)
				.filter(|&j| j == i || (reach[i][j] && reach[j][i]))
				.collect();
			for &j in &unit {
				unit_of[j] = units.len();
			}
			units.push(unit);
		}
		if self.trace.is_some() {
			let cyc = units.iter().filter(|u| u.len() > 1).count();
			let t = tied.iter().filter(|&&t| t).count();
			self.tlog(|| {
				format!(
					"& definitions of `{key}`: {n} total, {cyc} cycle(s) among themselves, {t} reaching the parent"
				)
			});
		}
		// every unit after the units it uses
		let mut state = vec![0u8; units.len()];
		for i in 0..n {
			if !tied[i] {
				self.elab_clause_unit(
					b, key, &names, &deps, &tied, &unit_of, &units, unit_of[i], &mut state,
				)?;
			}
		}
		if !tied.iter().any(|&t| t) {
			let _ = span;
			return Ok(false);
		}
		// the parent and what reaches it: one group
		let module = self.module.clone();
		let mut members: Vec<GroupMember> = Vec::new();
		for i in (0..n).filter(|&i| tied[i]) {
			if matches!(cs[i].item.typ.item, Type::Hole) {
				return Err(untyped_recursive(
					&cs[i].item,
					"`&` definitions that call their parent",
				));
			}
			members.push((
				module.clone(),
				&cs[i].item,
				cs[i].span,
				Some(format!("{key}&{}", names[i])),
			));
			self.local_defs
				.push((names[i].to_string(), format!("{key}&{}", names[i])));
		}
		if matches!(b.typ.item, Type::Hole) {
			return Err(untyped_recursive(b, "`&` definitions that call it"));
		}
		self.local_defs.push((b.name.item.clone(), key.to_string()));
		members.push((module, b, span, Some(key.to_string())));
		let parent = members.len() - 1;
		let mut extras0: Vec<Vec<(String, Name)>> = vec![Vec::new(); members.len()];
		extras0[parent] = extra.to_vec();
		let nested = self.group_depth > 0;
		self.clause_families.insert(key.to_string());
		let label = format!("group of `{key}` and its `&` definitions");
		if let Some(t) = &self.trace {
			t.enter(label.clone());
		}
		let r = self.elab_group(&members, extras0);
		if let Some(t) = &self.trace {
			let took = t.leave();
			t.line(format!(
				"{} {:>9}  {label}",
				if r.is_ok() { "ok  " } else { "FAIL" },
				trace::ms(took)
			));
		}
		self.clause_families.remove(key);
		let learned = r?;
		// An enclosing group declared this definition's signature without what was inferred for
		// it here, so its other members would call it with the wrong arguments.
		if nested && learned[parent].len() > extra.len() {
			return eerr(
				b.name.span,
				format!(
					"`{}` needs class constraints that were inferred while it was elaborated with its `&` definitions, inside a group of mutually recursive definitions",
					b.name.item
				),
			)
			.map_err(|e: ElabError| e.help("write the constraints in its signature"));
		}
		Ok(true)
	}

	/// One independent unit of `&` definitions (a definition on its own, or a cycle of them),
	/// after the units it uses: see `elab_with_clauses`.
	#[allow(clippy::too_many_arguments)]
	fn elab_clause_unit(
		&mut self,
		b: &Binding,
		key: &str,
		names: &[&str],
		deps: &[Vec<usize>],
		tied: &[bool],
		unit_of: &[usize],
		units: &[Vec<usize>],
		u: usize,
		state: &mut Vec<u8>,
	) -> ER<()> {
		if state[u] != 0 {
			return Ok(());
		}
		state[u] = 1;
		for &m in &units[u] {
			for &j in &deps[m] {
				if !tied[j] && unit_of[j] != u {
					self.elab_clause_unit(
						b, key, names, deps, tied, unit_of, units, unit_of[j], state,
					)?;
				}
			}
		}
		let cs = &b.with_clauses;
		if let [i] = units[u].as_slice() {
			let c = &cs[*i];
			let ckey = format!("{key}&{}", names[*i]);
			if let Some(t) = &self.trace {
				t.enter(format!("let {ckey}  (& clause)"));
			}
			let r = self.elab_binding_keyed(&c.item, ckey.clone(), c.span);
			if let Some(t) = &self.trace {
				let took = t.leave();
				t.line(format!(
					"{} {:>9}    & clause `{ckey}`",
					if r.is_ok() { "ok  " } else { "FAIL" },
					trace::ms(took)
				));
			}
			r?;
			self.local_defs.push((names[*i].to_string(), ckey));
		} else {
			// a cycle among `&` definitions: each is in scope for the others
			let module = self.module.clone();
			let mut members: Vec<GroupMember> = Vec::new();
			for &i in &units[u] {
				if matches!(cs[i].item.typ.item, Type::Hole) {
					return Err(untyped_recursive(
						&cs[i].item,
						"`&` definitions that call each other",
					));
				}
				let ckey = format!("{key}&{}", names[i]);
				self.local_defs.push((names[i].to_string(), ckey.clone()));
				members.push((module.clone(), &cs[i].item, cs[i].span, Some(ckey)));
			}
			let label = format!(
				"group of `&` definitions {{{}}}",
				units[u]
					.iter()
					.map(|&i| names[i])
					.collect::<Vec<_>>()
					.join(", ")
			);
			if let Some(t) = &self.trace {
				t.enter(label.clone());
			}
			let r = self.elab_group(&members, vec![Vec::new(); members.len()]);
			if let Some(t) = &self.trace {
				let took = t.leave();
				t.line(format!(
					"{} {:>9}  {label}",
					if r.is_ok() { "ok  " } else { "FAIL" },
					trace::ms(took)
				));
			}
			r?;
		}
		state[u] = 2;
		Ok(())
	}

	fn elab_binding_with(
		&mut self,
		b: &Binding,
		key: &str,
		span: Span,
		extra: &[(String, Name)],
	) -> ER<()> {
		let key = key.to_string();
		if self.globals.contains_key(&key) {
			return eerr(b.name.span, format!("`{}` is already defined", b.name.item));
		}
		if self.elab_with_clauses(b, &key, span, extra)? {
			// the definition was elaborated together with its `&` definitions, as one group
			return Ok(());
		}
		let mut kinds = Vec::new();
		// an unannotated function whose type has unsolved parts: implicit type parameters
		// for them (see the end of the body check below), which may pick up class constraints
		let infer_type = matches!(b.typ.item, Type::Hole)
			&& matches!(
				b.value.as_ref().map(|v| &v.item),
				Some(Expr::Fn(..) | Expr::Match(..))
			);
		let ngen = if infer_type {
			self.generalize.get(&key).copied().unwrap_or(0)
		} else {
			0
		};
		let mut constraints = b.constraints.clone();
		let mut gen_names = Vec::new();
		for j in 0..ngen {
			let taken = |n: &str| constraints.iter().any(|c| c.item.type_var.item == n);
			let name = ('a'..='z')
				.map(String::from)
				.find(|n| !taken(n))
				.unwrap_or_else(|| format!("t{j}"));
			constraints.push(Spanned {
				item: Constraint {
					type_var: Spanned {
						item: name.clone(),
						span: b.name.span,
					},
					class_names: Vec::new(),
					quantity: Quantity::Zero,
					kind: None,
				},
				span: b.name.span,
			});
			gen_names.push(name);
		}
		let (cx, infos) =
			self.elab_binders_from(&Ctx::new(vec![]), &constraints, &mut kinds, extra)?;
		let (sig_inner, _) = self.infer_sort(&cx, S::T(&b.typ))?;
		let _n = infos.len();
		let binder_kinds: Vec<Binder> = infos.iter().map(|i| i.kind).collect();

		let body = match &b.value {
			None => None,
			Some(e) => {
				// The definition is a variable while its body is elaborated, bound *outside*
				// its type parameters with its full signature: a recursive reference inserts
				// fresh implicit arguments (so `append xs ys` may be at another index) while the
				// universe levels stay monomorphic. It is then replaced by the global.
				let sig_full = pi_chain(&infos, sig_inner.clone());
				let sig_full_v = self.eval_closed(&sig_full)?;
				let mut cx2 = Ctx::new(vec![]).bind(&b.name.item, sig_full_v, Qty::Many);
				for info in &infos {
					let dv = self.k.eval(&cx2.env, &info.dom_t)?;
					cx2 = cx2.bind(&info.name, dv, info.q);
				}
				let sig_val2 = self.k.eval(&cx2.env, &sig_inner)?;
				self.self_refs.push((0, binder_kinds.clone()));
				let bt = self.check(&cx2, S::E(e), &sig_val2);
				self.self_refs.pop();
				let bt = bt?;
				if infer_type {
					// the type metavariables left in the type become the new parameters
					let mut left = Vec::new();
					let sig_now = self.k.quote(cx2.depth(), &sig_val2)?;
					self.unsolved_in(&sig_now, &mut left, 0, 0);
					if ngen == 0 && !left.is_empty() {
						// only a metavariable that stands for a type of the outer context
						if left.iter().all(|(_, v)| v.is_some()) {
							let mut err = ElabError::new("generalizing");
							err.generalize = Some(left.len());
							return Err(err);
						}
					}
					for (j, (m, occ)) in left.iter().take(ngen).enumerate() {
						let (inner, vars) = occ.clone().unwrap_or_default();
						// unified where the occurrence is, so its arguments are in scope
						let d = cx2.depth() + inner;
						let spine = vars
							.iter()
							.map(|i| crate::dtt::nbe::Elim::App(crate::dtt::nbe::var(d - 1 - i)))
							.collect();
						let mv: V = Rc::new(Value::Neutral(Head::Meta(*m), spine));
						let level = 1 + infos
							.iter()
							.position(|i| i.name == gen_names[j])
							.unwrap_or(0);
						self.unify(d, &mv, &crate::dtt::nbe::var(level))?;
					}
				}
				let bt = self.eta_expand(&cx2, &bt, &sig_val2)?;
				let lam = lam_chain(&infos, bt);
				let ar = self.arity_table();
				Some(subst(&lam, 0, &Term::global(&key, vec![]), &arity_fn(&ar)))
			}
		};
		self.default_kinds(&kinds)?;
		self.no_postponed(span)?;
		let sig = pi_chain(&infos, sig_inner);
		self.finish_def(&key, sig, body, binder_kinds, false, span)
	}

	/// Solve the universe levels, generalize the ones left free in the signature, and add
	/// the definition to the kernel (which re-checks it strictly).
	pub(super) fn finish_def(
		&mut self,
		key: &str,
		sig: T,
		body: Option<T>,
		binders: Vec<Binder>,
		dict: bool,
		span: Span,
	) -> ER<()> {
		let sig = self.zonk(&sig)?;
		let body = match body {
			Some(b) => Some(self.zonk(&b)?),
			None => None,
		};
		let kname: Name = key.into();
		let at = |e: ElabError| e.at(span);

		// the kernel, once, with the levels open
		self.k.globals.insert(
			kname.clone(),
			GlobalDef {
				nlevels: 0,
				ty: sig.clone(),
				body: None,
				arity: body.as_ref().map_or(0, count_lams),
				opaque: false,
				dict: false,
			},
		);
		self.k.refuel();
		let ctx0 = Ctx::new(vec![]);
		let mut pre = self.k.infer_sort(&ctx0, &sig).map(|_| ());
		if pre.is_ok() {
			if let Some(b) = &body {
				pre = self
					.k
					.eval(&ctx0.env, &sig)
					.and_then(|tv| self.k.check(&ctx0, b, &tv));
			}
		}
		self.k.globals.remove(&kname);
		pre.map_err(|e| at(ElabError::new(format!("{e}"))))?;

		let cs = self.k.take_constraints();
		let sol = self.solve_levels(&cs).map_err(|m| at(ElabError::new(m)))?;

		let ar = self.arity_table();
		let fc = arity_fn(&ar);
		let params = if self.mono_levels {
			HashMap::new()
		} else {
			self.free_levels(&sol, std::iter::once(&sig), &fc)
		};
		let np = params.len();
		let ident: Vec<Level> = (0..np as u32).map(Level::param).collect();
		let mut lcache: HashMap<Level, Level> = HashMap::new();
		let mut fin = |l: &Level| -> Level {
			if let Some(r) = lcache.get(l) {
				return r.clone();
			}
			let r = l.apply_final(&sol, &params);
			lcache.insert(l.clone(), r.clone());
			r
		};
		let sig_f = map_levels(&sig, &fc, &mut fin);
		let body_f = body
			.as_ref()
			.map(|b| fix_self(&map_levels(b, &fc, &mut fin), &kname, &ident, &fc));

		self.k.open_levels = false;
		let r = match body_f {
			Some(b) => self.k.add_def_final(key, np as u32, sig_f, b, dict),
			None => self.k.add_axiom_final(key, np as u32, sig_f, false),
		};
		r.map_err(|e| {
			at(ElabError::new(format!(
				"the kernel rejected the elaborated definition: {e}"
			)))
		})?;
		self.globals
			.insert(key.to_string(), GEntry::Def { kname, binders });
		self.created.push(key.to_string());
		Ok(())
	}

	/// the level inference variables left free in these terms, numbered as parameters
	fn free_levels<'a>(
		&self,
		sol: &HashMap<u32, Level>,
		terms: impl Iterator<Item = &'a T>,
		fc: &dyn Fn(&Name, usize) -> usize,
	) -> HashMap<u32, Level> {
		let mut free: Vec<u32> = Vec::new();
		for t in terms {
			crate::elab::termutil::for_each_level(t, &mut |l| {
				for m in l.metas() {
					// a metavariable with a solution is replaced by that solution; only the
					// signature's own open variables become parameters (other open variables
					// in the solution are body variables and take their least value, 0)
					if !sol.contains_key(&m) && !free.contains(&m) {
						free.push(m);
					}
				}
			});
		}
		let _ = fc;
		free.iter()
			.enumerate()
			.map(|(i, m)| (*m, Level::param(i as u32)))
			.collect()
	}

	fn resolves_as_type(&self, n: &str, params: &[String]) -> bool {
		params.iter().any(|p| p == n)
			|| n == "Type"
			|| matches!(
				self.lookup(n),
				Some(GEntry::Data { .. } | GEntry::Def { .. } | GEntry::Pending { .. })
			)
	}

	fn elab_typedef(
		&mut self,
		name: &Spanned<crate::parser::Qualified>,
		params: &[Spanned<String>],
		body: &Spanned<Type>,
		header: &TypeHeader,
		span: Span,
	) -> ER<()> {
		let tname = name.item.0.join(":");
		// the Prelude still declares `Nat` and `Bool` for the pipeline that predates the kernel
		// to the elaborator they are the kernel's built-ins
		if (self.module.is_empty() || self.module == "Prelude")
			&& matches!(tname.as_str(), "Nat" | "Bool")
			&& self.k.datas.contains_key(tname.as_str())
		{
			return Ok(());
		}
		let names: Vec<String> = params.iter().map(|p| p.item.clone()).collect();
		// `extern type T;`: a data type without constructors
		if header.opaque {
			return self.elab_data(&tname, &names, &[], header, span);
		}
		if let Type::Match(clauses) = &body.item {
			return self.elab_type_function(name, params, clauses, header, span);
		}
		let mut arms_syn = Vec::new();
		sum_arms(body, &mut arms_syn);
		let ctor_like = |this: &Elab, a: &Spanned<Type>| -> bool {
			if matches!(a.item, Type::Annot(..)) {
				return true;
			}
			match &spine_syn(a).0.item {
				Type::Var(n) => *n == tname || !this.resolves_as_type(n, &names),
				_ => false,
			}
		};
		let kinds_of: Vec<bool> = arms_syn.iter().map(|a| ctor_like(self, a)).collect();
		if kinds_of.iter().all(|k| !*k) {
			return self.elab_alias(name, params, body, header, span);
		}
		if kinds_of.iter().any(|k| !*k) {
			return eerr(
				span,
				"a `type` declaration mixes constructors and existing types: either every arm is a constructor, or none is",
			);
		}
		self.elab_data(&tname, &names, &arms_syn, header, span)
	}

	fn elab_alias(
		&mut self,
		name: &Spanned<crate::parser::Qualified>,
		params: &[Spanned<String>],
		body: &Spanned<Type>,
		header: &TypeHeader,
		span: Span,
	) -> ER<()> {
		let tname = name.item.0.join(":");
		let key = self.def_key(&tname);
		if self.globals.contains_key(&key) {
			return eerr(name.span, format!("`{tname}` is already defined"));
		}
		let mut kinds = Vec::new();
		let mut cx = Ctx::new(vec![]);
		let mut infos = Vec::new();
		for (i, p) in params.iter().enumerate() {
			let (dt, dv) = match header.param_kinds.get(i).cloned().flatten() {
				Some(k) => self.kind_type(&cx, &k, p.span)?,
				None => self.fresh_kind_in(&cx, &mut kinds),
			};
			cx = cx.bind(&p.item, dv, Qty::Many);
			infos.push(BinderInfo {
				name: p.item.clone(),
				q: Qty::Many,
				dom_t: dt,
				kind: Binder::Explicit,
			});
		}
		let (bt, bty) = self.infer(&cx, S::T(body))?;
		let bty_f = self.k.force(&bty)?;
		if !matches!(&*bty_f, Value::Type(_) | Value::Neutral(Head::Meta(_), _)) {
			let shown = self.show_in(&cx, &bty_f);
			return eerr(
				body.span,
				format!("a `type` alias must be a type, but this has type `{shown}`"),
			);
		}
		let bty_t = self.k.quote(cx.depth(), &bty)?;
		self.default_kinds(&kinds)?;
		self.no_postponed(span)?;
		let sig = pi_chain(&infos, bty_t);
		let value = lam_chain(&infos, bt);
		self.finish_def(&key, sig, Some(value), vec![], false, span)?;
		if tname != key {
			if let Some(e) = self.globals.get(&key).cloned() {
				self.globals.insert(tname, e);
			}
		}
		Ok(())
	}

	/// `type T (n : Nat) a = @ ? ... ;` : a function from its parameters to types, by matching
	/// on them. It may call itself (monomorphic recursion, as for any definition).
	fn elab_type_function(
		&mut self,
		name: &Spanned<crate::parser::Qualified>,
		params: &[Spanned<String>],
		clauses: &[(Vec<Spanned<Type>>, Spanned<Type>)],
		header: &TypeHeader,
		span: Span,
	) -> ER<()> {
		let tname = name.item.0.join(":");
		let key = self.def_key(&tname);
		if self.globals.contains_key(&key) {
			return eerr(name.span, format!("`{tname}` is already defined"));
		}
		let mut kinds = Vec::new();
		let mut infos = Vec::new();
		let mut cx0 = Ctx::new(vec![]);
		for (i, p) in params.iter().enumerate() {
			let (dt, dv) = match header.param_kinds.get(i).cloned().flatten() {
				Some(k) => self.kind_type(&cx0, &k, p.span)?,
				None => self.fresh_kind_in(&cx0, &mut kinds),
			};
			cx0 = cx0.bind(&p.item, dv, Qty::Many);
			infos.push(BinderInfo {
				name: p.item.clone(),
				q: Qty::Many,
				dom_t: dt,
				kind: Binder::Explicit,
			});
		}
		let level = self.fresh_level();
		let sig = pi_chain(&infos, Rc::new(Term::Type(level.clone())));
		let sig_v = self.eval_closed(&sig)?;
		// the function itself comes first, then its parameters, which are the match columns
		let mut cx = Ctx::new(vec![]).bind(&tname, sig_v, Qty::Many);
		let mut cols = Vec::new();
		for info in &infos {
			cols.push(cx.depth());
			let dv = self.k.eval(&cx.env, &info.dom_t)?;
			cx = cx.bind(&info.name, dv, Qty::Many);
		}
		let ret = Rc::new(Value::Type(level));
		let tree =
			self.compile_match_cols(&cx, cols, super::matching::MatchSrc::T(clauses), &ret, span)?;
		self.default_kinds(&kinds)?;
		self.no_postponed(span)?;
		let body = lam_chain(&infos, tree);
		let ar = self.arity_table();
		let body = subst(&body, 0, &Term::global(&key, vec![]), &arity_fn(&ar));
		self.finish_def(&key, sig, Some(body), vec![], false, span)?;
		if tname != key {
			if let Some(e) = self.globals.get(&key).cloned() {
				self.globals.insert(tname, e);
			}
		}
		Ok(())
	}

	fn parse_arm<'a>(&self, arm: &'a Spanned<Type>) -> ER<Arm<'a>> {
		let (inner, res) = match &arm.item {
			Type::Annot(i, r) => (&**i, Some(&**r)),
			_ => (arm, None),
		};
		let (head, args) = spine_syn(inner);
		let Type::Var(n) = &head.item else {
			return eerr(arm.span, "a constructor must start with its name");
		};
		if args.len() > 1 {
			return eerr(
				arm.span,
				format!("constructor `{n}` takes one field: write several as a product, `a * b`"),
			);
		}
		Ok(Arm {
			name: n.clone(),
			field: args.first().copied(),
			result: res,
			span: arm.span,
		})
	}

	#[allow(clippy::too_many_lines)]
	fn elab_data(
		&mut self,
		tname: &str,
		names: &[String],
		arms_syn: &[&Spanned<Type>],
		header: &TypeHeader,
		span: Span,
	) -> ER<()> {
		let key = self.def_key(tname);
		if self.globals.contains_key(&key) {
			return eerr(span, format!("`{tname}` is already defined"));
		}
		let m = names.len();
		let mut arms = Vec::new();
		for a in arms_syn {
			arms.push(self.parse_arm(a)?);
		}

		// parameters and indices: a position is a parameter if every constructor result
		// passes the header variable there unchanged
		let mut is_param = vec![true; m];
		for arm in &arms {
			if let Some(r) = arm.result {
				let (h, args) = spine_syn(r);
				if !matches!(&h.item, Type::Var(n) if n == tname) || args.len() != m {
					return eerr(
						r.span,
						format!(
							"the result of constructor `{}` must be `{tname}` applied to {m} argument(s)",
							arm.name
						),
					);
				}
				for i in 0..m {
					if !matches!(&args[i].item, Type::Var(n) if *n == names[i]) {
						is_param[i] = false;
					}
				}
			}
		}

		// the signature, with closed kind metavariables
		let mut kinds = Vec::new();
		let mut kind_t = Vec::new();
		let mut kind_v = Vec::new();
		let mut kcx = Ctx::new(vec![]);
		for i in 0..m {
			let (t, v) = match header.param_kinds.get(i).cloned().flatten() {
				Some(k) => self.kind_type(&kcx, &k, span)?,
				None => self.fresh_kind(&mut kinds),
			};
			kcx = kcx.bind(&names[i], v.clone(), Qty::Many);
			kind_t.push(t);
			kind_v.push(v);
		}
		let level = self.fresh_level();
		let sig_infos: Vec<BinderInfo> = (0..m)
			.map(|i| BinderInfo {
				name: names[i].clone(),
				q: Qty::Many,
				dom_t: kind_t[i].clone(),
				kind: Binder::Explicit,
			})
			.collect();
		let sig_t = pi_chain(&sig_infos, Rc::new(Term::Type(level)));
		let sig_v = self.eval_closed(&sig_t)?;

		let kname: Name = key.as_str().into();
		let keys = [format!("{}:{tname}", self.module), tname.to_string()];
		for k in &keys {
			self.globals.insert(
				k.clone(),
				GEntry::Pending {
					kname: kname.clone(),
					sig: sig_v.clone(),
				},
			);
		}
		let result = self.elab_data_ctors(
			tname, names, &arms, &is_param, &kind_t, &kind_v, &mut kinds, &sig_t, &kname, span,
		);
		for k in &keys {
			if matches!(self.globals.get(k), Some(GEntry::Pending { .. })) {
				self.globals.remove(k);
			}
		}
		let (ctor_entries, binders) = result?;
		for k in &keys {
			self.globals.insert(
				k.clone(),
				GEntry::Data {
					kname: kname.clone(),
				},
			);
		}
		for (i, (cname, _)) in ctor_entries.iter().enumerate() {
			let e = GEntry::Ctor {
				data: kname.clone(),
				idx: i,
				binders: binders[i].clone(),
			};
			self.ctor_fields.insert(
				(kname.clone(), i),
				binders[i].last() == Some(&Binder::Explicit),
			);
			self.globals.insert(format!("{tname}:{cname}"), e);
		}
		Ok(())
	}

	#[allow(clippy::too_many_arguments)]
	fn elab_data_ctors(
		&mut self,
		tname: &str,
		names: &[String],
		arms: &[Arm],
		is_param: &[bool],
		kind_t: &[T],
		kind_v: &[V],
		kinds: &mut Vec<V>,
		sig_t: &T,
		kname: &Name,
		span: Span,
	) -> ER<(Vec<(Name, T)>, Vec<Vec<Binder>>)> {
		let m = names.len();
		let mut ctors: Vec<(Name, T)> = Vec::new();
		let mut binders: Vec<Vec<Binder>> = Vec::new();
		for arm in arms {
			let mut cx = Ctx::new(vec![]);
			let mut infos: Vec<BinderInfo> = Vec::new();
			let mut bs: Vec<Binder> = Vec::new();
			for i in 0..m {
				if is_param[i] {
					cx = cx.bind(&names[i], kind_v[i].clone(), Qty::Zero);
					infos.push(BinderInfo {
						name: names[i].clone(),
						q: Qty::Zero,
						dom_t: kind_t[i].clone(),
						kind: Binder::Implicit,
					});
					bs.push(Binder::Implicit);
				}
			}
			// the result: as written, or the family applied to its header variables
			let default_result;
			let result: &Spanned<Type> = match arm.result {
				Some(r) => r,
				None => {
					let mk = |t: Type| Spanned {
						item: t,
						span: arm.span,
					};
					let mut t = mk(Type::Var(tname.to_string()));
					for n in names {
						t = mk(Type::App(Box::new(t), Box::new(mk(Type::Var(n.clone())))));
					}
					default_result = t;
					&default_result
				}
			};
			// free names are bound as erased implicit fields
			let mut free = Vec::new();
			if let Some(f) = arm.field {
				free_names_ty(f, &mut Vec::new(), &mut free);
			}
			free_names_ty(result, &mut Vec::new(), &mut free);
			for f in free {
				let bound_param = (0..m).any(|i| is_param[i] && names[i] == f);
				let auto = f
					.chars()
					.next()
					.is_some_and(|c| c.is_lowercase() || c == '_')
					&& !bound_param
					&& f != tname
					&& self.lookup(&f).is_none();
				if !auto {
					continue;
				}
				let (kt, kv) = self.fresh_kind(kinds);
				cx = cx.bind(&f, kv, Qty::Zero);
				infos.push(BinderInfo {
					name: f,
					q: Qty::Zero,
					dom_t: kt,
					kind: Binder::Implicit,
				});
				bs.push(Binder::Implicit);
			}
			if let Some(ft) = arm.field {
				let (t, _) = self.infer_sort(&cx, S::T(ft))?;
				let tv = self.k.eval(&cx.env, &t)?;
				infos.push(BinderInfo {
					name: "_".into(),
					q: Qty::Many,
					dom_t: t,
					kind: Binder::Explicit,
				});
				cx = cx.bind("_", tv, Qty::Many);
				bs.push(Binder::Explicit);
			}
			let (rt, _) = self.infer_sort(&cx, S::T(result))?;
			ctors.push((arm.name.as_str().into(), pi_chain(&infos, rt)));
			binders.push(bs);
		}
		self.default_kinds(kinds)?;
		self.no_postponed(span)?;

		self.finish_data(tname, kname, sig_t, &ctors, is_param.to_vec(), &[], span)?;
		Ok((ctors, binders))
	}

	/// Zonk a data declaration, run the kernel once with the levels open, solve and
	/// generalize them, and add it strictly. `extra` terms are mapped the same way (the
	/// class declaration passes its method types) and returned with the new level count.
	pub(super) fn finish_data(
		&mut self,
		tname: &str,
		kname: &Name,
		sig_t: &T,
		ctors: &[(Name, T)],
		mask: Vec<bool>,
		extra: &[T],
		span: Span,
	) -> ER<FinData> {
		let sig = self.zonk(sig_t)?;
		let mut zctors = Vec::new();
		for (n, t) in ctors {
			zctors.push((n.clone(), self.zonk(t)?));
		}
		let mut zextra = Vec::new();
		for t in extra {
			zextra.push(self.zonk(t)?);
		}

		// the kernel, once, with the levels open
		self.k.open_levels = true;
		self.k.refuel();
		let pre = self
			.k
			.add_data(kname, 0, sig.clone(), mask.clone(), zctors.clone());
		self.k.open_levels = false;
		self.k.datas.remove(kname);
		pre.map_err(|e| ElabError::new(format!("{e}")).at(span))?;

		let cs = self.k.take_constraints();
		let sol = self
			.solve_levels(&cs)
			.map_err(|msg| ElabError::new(msg).at(span))?;
		let ar = self.arity_table();
		let fc = arity_fn(&ar);
		let params = self.free_levels(
			&sol,
			std::iter::once(&sig)
				.chain(zctors.iter().map(|(_, t)| t))
				.chain(zextra.iter()),
			&fc,
		);
		let np = params.len();
		let ident: Vec<Level> = (0..np as u32).map(Level::param).collect();
		let mut lcache: HashMap<Level, Level> = HashMap::new();
		let mut fin = |l: &Level| -> Level {
			if let Some(r) = lcache.get(l) {
				return r.clone();
			}
			let r = l.apply_final(&sol, &params);
			lcache.insert(l.clone(), r.clone());
			r
		};
		let sig_f = map_levels(&sig, &fc, &mut fin);
		let ctors_f: Vec<(Name, T)> = zctors
			.iter()
			.map(|(n, t)| {
				(
					n.clone(),
					fix_self(&map_levels(t, &fc, &mut fin), kname, &ident, &fc),
				)
			})
			.collect();
		let extra_f: Vec<T> = zextra
			.iter()
			.map(|t| fix_self(&map_levels(t, &fc, &mut fin), kname, &ident, &fc))
			.collect();
		self.k
			.add_data(kname, np as u32, sig_f.clone(), mask, ctors_f.clone())
			.map_err(|e| {
				ElabError::new(format!(
					"the kernel rejected the declaration of `{tname}`: {e}"
				))
				.at(span)
			})?;
		Ok(FinData {
			sig: sig_f,
			ctors: ctors_f,
			extra: extra_f,
			np: np as u32,
			levels: ident,
		})
	}

	fn reset_transient(&mut self) {
		self.trail.clear();
		self.postponed.clear();
		self.k.constraints.clear();
		self.k.constraint_seen.clear();
		self.k.open_levels = false;
		self.k.refinements.clear();
		self.k.hints.clear();
		self.goals.clear();
		self.cur_inst = None;
		self.self_refs.clear();
		self.aliases.clear();
	}

	/// `solve_open`, reporting under `--elaborate-debug`: the constraint count while it runs (for
	/// the watchdog) and, when it was slow or failed, how many rounds it took
	fn solve_levels(&self, cs: &[LevelConstraint]) -> Result<HashMap<u32, Level>, String> {
		let Some(t) = &self.trace else {
			return solve_open(cs);
		};
		let t0 = std::time::Instant::now();
		let n = cs.len();
		t.note(format!("solving {n} universe-level constraints"));
		let mut rounds = 0usize;
		let r = solve_open_progress(cs, &mut |round| {
			rounds = round + 1;
			if round > 0 && round % 500 == 0 {
				t.note(format!(
					"solving {n} universe-level constraints: round {round}"
				));
			}
		});
		let took = t0.elapsed();
		if took >= std::time::Duration::from_millis(20) || r.is_err() {
			t.line(format!(
				"    universe levels: {n} constraints, {rounds} round(s), {} ({})",
				trace::ms(took),
				if r.is_ok() { "solved" } else { "no solution" }
			));
		}
		r
	}

	/// how an item is named in `--elaborate-debug` output
	fn item_label(&self, item: &Spanned<TopLevel>) -> String {
		let what = match &item.item {
			TopLevel::Binding(b) => format!("let {}", self.def_key(&b.name.item)),
			TopLevel::TypeDef(name, ..) => format!("type {}", self.def_key(&name.item.0.join(":"))),
			TopLevel::ClassDef(name, ..) => format!("class {}", self.def_key(&name.item)),
			TopLevel::Instance(class, ..) => format!("instance {}", class.item),
			_ => "item".to_string(),
		};
		match &self.trace {
			Some(t) => format!("{what}  [{}]", t.loc(item.span)),
			None => what,
		}
	}

	fn elab_item(&mut self, item: &Spanned<TopLevel>) -> ER<()> {
		// no constraint or refinement from an earlier item may leak into this one
		self.reset_transient();
		// a fresh fuel budget per item, so a large item cannot starve the ones after it
		self.k.refuel();
		let span = item.span;
		let meta_mark = self.metas_mark();
		let label = if self.trace.is_some() {
			self.item_label(item)
		} else {
			String::new()
		};
		let metas0 = self.meta_spans.len();
		if let Some(t) = &self.trace {
			t.enter(label.clone());
		}
		let r = match &item.item {
			TopLevel::Binding(b) => self.elab_binding(b, span),
			TopLevel::TypeDef(name, params, body, header) => {
				self.elab_typedef(name, params, body, header, span)
			}
			TopLevel::ClassDef(name, params, supers, bindings) => {
				self.elab_class(name, params, supers, bindings, span)
			}
			TopLevel::Instance(class, args, bindings) => {
				self.elab_instance(class, args, bindings, span)
			}
			_ => Ok(()),
		};
		if let Some(t) = &self.trace {
			let took = t.leave();
			let metas = self.meta_spans.len() as isize - metas0 as isize;
			let (verdict, why) = match &r {
				Ok(()) => ("ok  ", String::new()),
				Err(e) => (
					"FAIL",
					e.msg
						.lines()
						.next()
						.unwrap_or("")
						.chars()
						.take(100)
						.collect::<String>(),
				),
			};
			t.line(format!(
				"{verdict} {:>9}  {label}  ({metas:+} metas)",
				trace::ms(took)
			));
			if !why.is_empty() {
				t.line(format!("       ^ {why}"));
			}
		}
		self.reset_transient();
		self.local_defs.clear();
		if r.is_ok() {
			let c = std::mem::take(&mut self.created);
			self.all_created.extend(c);
		}
		self.truncate_metas(meta_mark);
		r
	}

	/// Elaborate every module item. An item that fails is retried after the others, until
	/// no further item succeeds; what is left over is reported.
	/// the narrow totality rule (src/dtt/total.rs) over everything created so far
	fn check_totality_of_created(&mut self) {
		let names = std::mem::take(&mut self.all_created);
		let t0 = std::time::Instant::now();
		let nerr0 = self.errors.len();
		self.tnote(|| {
			format!(
				"totality and quantity checks of {} definitions",
				names.len()
			)
		});
		if let Some(t) = &self.trace {
			t.enter("totality pass");
		}
		self.check_totality_inner(&names);
		if let Some(t) = &self.trace {
			t.leave();
			t.line(format!(
				"totality/quantity checks of {} definitions: {} ({} error(s))",
				names.len(),
				trace::ms(t0.elapsed()),
				self.errors.len() - nerr0
			));
		}
	}

	fn check_totality_inner(&mut self, names: &[String]) {
		for n in names {
			if let Err(m) = self.k.check_quantities(n) {
				self.errors.push(ElabError::new(m));
			}
		}
		for (_, msg) in self.k.check_totality(names) {
			self.errors.push(ElabError::new(msg));
		}
	}

	/// Elaborate only the signature of a definition and register it as an axiom: a forward
	/// declaration, so the members of a mutually recursive group can refer to each other.
	fn declare_signature(
		&mut self,
		b: &Binding,
		key: &str,
		span: Span,
		extra: &[(String, Name)],
	) -> ER<()> {
		let mut kinds = Vec::new();
		let (cx, infos) =
			self.elab_binders_from(&Ctx::new(vec![]), &b.constraints, &mut kinds, extra)?;
		let (sig_inner, _) = self.infer_sort(&cx, S::T(&b.typ))?;
		let binder_kinds: Vec<Binder> = infos.iter().map(|i| i.kind).collect();
		self.default_kinds(&kinds)?;
		self.no_postponed(span)?;
		let sig = pi_chain(&infos, sig_inner);
		self.finish_def(key, sig, None, binder_kinds, false, span)
	}

	/// Mutually recursive definitions: declare every signature first (levels monomorphic, so
	/// the references between members need no level arguments), then define each body.
	///
	/// A member is `(module, binding, span, key)`; the key is the definition's name when it is
	/// not just the binding's name in the module (a lifted `&` definition: `parent&name`).
	/// `extras` are the constraints already known for each member; the result is the ones each
	/// member ended up with.
	fn elab_group(
		&mut self,
		members: &[GroupMember],
		extras0: Vec<Vec<(String, Name)>>,
	) -> ER<Vec<Vec<(String, Name)>>> {
		self.group_depth += 1;
		let r = self.elab_group_inner(members, extras0);
		self.group_depth -= 1;
		r
	}

	fn elab_group_inner(
		&mut self,
		members: &[GroupMember],
		extras0: Vec<Vec<(String, Name)>>,
	) -> ER<Vec<Vec<(String, Name)>>> {
		let cmark = self.created.len();
		// what is in scope around the group (the `&` definitions of an enclosing definition)
		// stays; only what a member adds is dropped
		let lmark = self.local_defs.len();
		let saved = self.module.clone();
		self.mono_levels = false;
		let meta_mark = self.metas_mark();
		let mut keys: Vec<String> = Vec::new();
		let mut extras: Vec<Vec<(String, Name)>> = extras0;
		let mut r: ER<()> = Ok(());
		// Constraints a member needs but does not declare are inferred while its body is
		// elaborated, and a call from another member must then pass the dictionary. So declare
		// every signature with what is known, elaborate each body as a trial against those
		// signatures, and when a member learned a constraint, declare again and repeat; the
		// last round keeps the definitions.
		for round in 0..6 {
			self.tnote(|| format!("group round {}/6", round + 1));
			let last_try = round == 5;
			let before = self.created.len();
			keys.clear();
			for (module, b, span, named) in members {
				self.module = module.clone();
				self.k.refuel();
				let key = named.clone().unwrap_or_else(|| self.def_key(&b.name.item));
				if let Err(e) = self.declare_signature(b, &key, *span, &extras[keys.len()]) {
					r = Err(e);
					break;
				}
				self.reset_transient();
				keys.push(key);
			}
			if r.is_err() {
				break;
			}
			let mut changed = false;
			for (i, ((module, b, span, _), key)) in members.iter().zip(&keys).enumerate() {
				self.module = module.clone();
				self.k.refuel();
				// the placeholder gives way to the definition
				self.globals.remove(key);
				self.k.globals.remove(key.as_str());
				match self.elab_binding_extra(b, key.clone(), *span, extras[i].clone()) {
					Ok(ex) => {
						if ex.len() > extras[i].len() {
							extras[i] = ex;
							changed = true;
						}
					}
					Err(e) => {
						r = Err(e);
						break;
					}
				}
				self.reset_transient();
				self.local_defs.truncate(lmark);
			}
			if r.is_err() || !changed || last_try {
				if changed && last_try && r.is_ok() {
					r = eerr(
						members[0].2,
						"too many inferred constraints in a group of mutually recursive definitions",
					);
				}
				break;
			}
			self.discard_created(before);
			self.reset_transient();
			self.truncate_metas(meta_mark);
		}
		self.mono_levels = false;
		self.module = saved;
		if r.is_err() {
			self.discard_created(cmark);
			self.reset_transient();
			self.local_defs.truncate(lmark);
		}
		self.truncate_metas(meta_mark);
		r.map(|()| extras)
	}

	/// is the name `name` (looked up in `module`) defined in the kernel now?
	fn dep_available(&mut self, module: &str, name: &str) -> bool {
		let saved = std::mem::replace(&mut self.module, module.to_string());
		let r = match self.lookup(name) {
			Some(GEntry::Def { kname, .. }) => self.k.globals.contains_key(&kname),
			Some(GEntry::Ctor { data, .. }) => self.k.datas.contains_key(&data),
			Some(_) => true,
			None => false,
		};
		self.module = saved;
		r
	}

	/// Find the cycles among the pending bindings and elaborate each as a group. True when
	/// at least one group was elaborated.
	fn try_groups(
		&mut self,
		pending: &[(String, &Spanned<TopLevel>)],
		waiting: &mut HashMap<usize, (String, String, String, Option<Span>)>,
		pending_names: &mut std::collections::HashSet<(String, String)>,
	) -> bool {
		let binds: Vec<(usize, &String, &Binding, Span)> = pending
			.iter()
			.enumerate()
			.filter_map(|(i, (m, it))| match &it.item {
				TopLevel::Binding(b) if b.value.is_some() => Some((i, m, b, it.span)),
				_ => None,
			})
			.collect();
		let n = binds.len();
		let refs_of: Vec<Vec<String>> = binds
			.iter()
			.map(|(_, _, b, _)| {
				let mut refs = Vec::new();
				binding_refs(b, &mut refs);
				refs
			})
			.collect();
		let edges: Vec<Vec<usize>> = binds
			.iter()
			.enumerate()
			.map(|(i, (_, m, _, _))| {
				let refs = &refs_of[i];
				(0..n)
					.filter(|j| {
						binds[*j].1 == *m
							&& refs.iter().any(|r| {
								*r == binds[*j].2.name.item
									|| *r == format!("{}:{}", binds[*j].1, binds[*j].2.name.item)
							})
					})
					.collect()
			})
			.collect();
		// strongly connected components (Tarjan)
		struct St<'e> {
			edges: &'e [Vec<usize>],
			index: Vec<Option<usize>>,
			low: Vec<usize>,
			on: Vec<bool>,
			stack: Vec<usize>,
			next: usize,
			out: Vec<Vec<usize>>,
		}
		fn strong(v: usize, st: &mut St) {
			st.index[v] = Some(st.next);
			st.low[v] = st.next;
			st.next += 1;
			st.stack.push(v);
			st.on[v] = true;
			for &w in &st.edges[v] {
				match st.index[w] {
					None => {
						strong(w, st);
						st.low[v] = st.low[v].min(st.low[w]);
					}
					Some(iw) if st.on[w] => st.low[v] = st.low[v].min(iw),
					_ => {}
				}
			}
			if Some(st.low[v]) == st.index[v] {
				let mut comp = Vec::new();
				while let Some(w) = st.stack.pop() {
					st.on[w] = false;
					comp.push(w);
					if w == v {
						break;
					}
				}
				st.out.push(comp);
			}
		}
		let mut st = St {
			edges: &edges,
			index: vec![None; n],
			low: vec![0; n],
			on: vec![false; n],
			stack: vec![],
			next: 0,
			out: vec![],
		};
		for v in 0..n {
			if st.index[v].is_none() {
				strong(v, &mut st);
			}
		}
		let comps = st.out;
		self.tlog(|| {
			let sizes: Vec<usize> = comps.iter().map(Vec::len).filter(|&n| n > 1).collect();
			format!(
				"groups: {} binding(s) among the stuck items, {} cyclic group(s) of size {:?}",
				n,
				sizes.len(),
				sizes
			)
		});
		let mut any = false;
		let mut failed = Vec::new();
		for mut comp in comps {
			if comp.len() < 2 {
				continue;
			}
			comp.sort();
			// a name supplied by a member of the group itself
			let is_member = |dep: &str| {
				comp.iter().any(|&i| {
					let m = &pending[binds[i].0].0;
					let n = &binds[i].2.name.item;
					dep == n || dep == format!("{m}:{n}")
				})
			};
			let comp_names: std::collections::HashSet<(String, String)> = comp
				.iter()
				.map(|&i| (binds[i].1.clone(), binds[i].2.name.item.clone()))
				.collect();
			// do not run the group again while a member's missing dependency is undefined:
			// the same unbound name would fail it again after all the work of its members
			let mut wait = false;
			for &i in &comp {
				let key = binds[i].0;
				let item_key = pending[key].1 as *const Spanned<TopLevel> as usize;
				if let Some((m, dep, _, _)) = waiting.get(&item_key) {
					if !is_member(dep) && !self.dep_available(m, dep) {
						wait = true;
						break;
					}
				}
			}
			// Also wait while a member mentions a binding of the same module that is still
			// pending outside this group: the group would fail on it after all its work.
			if !wait {
				'wait: for &i in &comp {
					let module = binds[i].1;
					for r in &refs_of[i] {
						let (rm, rn) = match r.rsplit_once(':') {
							Some((m, n)) => (m.to_string(), n.to_string()),
							None => (module.clone(), r.clone()),
						};
						if rm == *module
							&& pending_names.contains(&(rm.clone(), rn.clone()))
							&& !comp_names.contains(&(rm, rn))
						{
							wait = true;
							break 'wait;
						}
					}
				}
			}
			if wait {
				continue;
			}
			let members: Vec<GroupMember> = comp
				.iter()
				.map(|&i| (binds[i].1.clone(), binds[i].2, binds[i].3, None))
				.collect();
			let glabel = format!(
				"group {{{}}}",
				members
					.iter()
					.map(|(m, b, _, _)| format!("{m}:{}", b.name.item))
					.collect::<Vec<_>>()
					.join(", ")
			);
			if let Some(t) = &self.trace {
				t.enter(glabel.clone());
			}
			let gr = self
				.elab_group(&members, vec![Vec::new(); members.len()])
				.map(|_| ());
			if let Some(t) = &self.trace {
				let took = t.leave();
				t.line(format!(
					"{} {:>9}  {glabel}",
					if gr.is_ok() { "ok  " } else { "FAIL" },
					trace::ms(took)
				));
				if let Err(e) = &gr {
					let at = e.span.map(|s| t.loc(s)).unwrap_or_default();
					t.line(format!(
						"       ^ {}  [{at}]",
						e.msg
							.lines()
							.next()
							.unwrap_or("")
							.chars()
							.take(120)
							.collect::<String>()
					));
				}
			}
			match gr {
				Ok(()) => {
					// the singletons that were waiting for it get their turn first
					for name in &comp_names {
						pending_names.remove(name);
					}
					any = true;
					break;
				}
				Err(e) => {
					if let Some(dep) = missing_name(&e) {
						// a name that is one of the group's own members is supplied by the
						// group itself: waiting for it would skip the group forever
						if !is_member(&dep) {
							for &i in &comp {
								let key = pending[binds[i].0].1 as *const Spanned<TopLevel> as usize;
								waiting.insert(
									key,
									(pending[binds[i].0].0.clone(), dep.clone(), e.msg.clone(), e.span),
								);
							}
						}
					}
					failed.push(e);
				}
			}
		}
		// A group that fails only because a dependency is not defined yet is tried again
		// later, so do not record its failure as a final error here.
		let _ = failed;
		any
	}

	pub fn elab_program(&mut self, program: &Program) {
		fn walk<'a>(
			items: &'a [Spanned<TopLevel>],
			module: &str,
			out: &mut (
				Vec<(String, &'a Spanned<TopLevel>)>,
				HashMap<String, String>,
			),
		) {
			for it in items {
				match &it.item {
					TopLevel::Module(n, body) => walk(body, &n.item, out),
					TopLevel::ImportAlias(path, alias) => {
						let local = alias.item.0.join(":");
						let key = if module.is_empty() {
							local
						} else {
							format!("{module}:{local}")
						};
						out.1.insert(key, path.item.0.join(":"));
					}
					TopLevel::ImportFile(_)
					| TopLevel::ImportUnqualified(_)
					| TopLevel::Import(_)
					| TopLevel::Export(_) => {}
					_ => out.0.push((module.to_string(), it)),
				}
			}
		}
		let mut collected = (Vec::new(), HashMap::new());
		walk(&program.0, "", &mut collected);
		let (mut pending, aliases) = collected;
		self.import_aliases.extend(aliases);
		self.tlog(|| format!("elaborating {} items", pending.len()));
		// keyed by the item's address (the AST outlives elaboration)
		let mut waiting: HashMap<usize, (String, String, String, Option<Span>)> = HashMap::new();
		// names of the pending bindings, so an item that mentions one is not tried
		// (and does not fail) until that name is defined
		let mut pending_names: std::collections::HashSet<(String, String)> = pending
			.iter()
			.filter_map(|(m, it)| match &it.item {
				TopLevel::Binding(b) => Some((m.clone(), b.name.item.clone())),
				_ => None,
			})
			.collect();
		let mut pass = 0usize;
		loop {
			pass += 1;
			let pass_t0 = std::time::Instant::now();
			let pass_total = pending.len();
			let mut pass_ok = 0usize;
			self.tlog(|| format!("pass {pass}: {pass_total} item(s) pending"));
			let mut next = Vec::new();
			let mut errs = Vec::new();
			let mut deferred: Vec<(String, &Spanned<TopLevel>)> = Vec::new();
			let mut progress = false;
			for (module, item) in pending {
				self.module = module.clone();
				let item_key = item as *const Spanned<TopLevel> as usize;
				if let Some((m, dep, msg, span)) = waiting.get(&item_key) {
					let resolved = self.dep_available(m, dep);
					self.module = module.clone();
					if !resolved {
						let e = match *span {
							Some(s) => ElabError::new(msg.clone()).at(s),
							None => ElabError::new(msg.clone()),
						};
						errs.push(e);
						next.push((module, item));
						continue;
					}
				}
				// a binding that mentions a name still pending in its module cannot
				// elaborate yet: skip it instead of doing the work only to fail
				if let TopLevel::Binding(b) = &item.item {
					if b.value.is_some() {
						let mut refs = Vec::new();
						binding_refs(b, &mut refs);
						let self_name = b.name.item.as_str();
						let mut skip = false;
						for r in &refs {
							let (rm, rn) = match r.rsplit_once(':') {
								Some((m, n)) => (m.to_string(), n.to_string()),
								None => (module.clone(), r.clone()),
							};
							if rm == module
								&& rn != self_name
								&& pending_names.contains(&(rm, rn))
							{
								skip = true;
								break;
							}
						}
						if skip {
							next.push((module, item));
							deferred.push((next.last().unwrap().0.clone(), item));
							continue;
						}
					}
				}
				match self.elab_item(item) {
					Ok(()) => {
						waiting.remove(&item_key);
						if let TopLevel::Binding(b) = &item.item {
							pending_names.remove(&(module.clone(), b.name.item.clone()));
						}
						progress = true;
						pass_ok += 1;
					}
					Err(e) => {
						if let Some(dep) = missing_name(&e) {
							waiting.insert(item_key, (module.clone(), dep, e.msg.clone(), e.span));
						} else {
							waiting.remove(&item_key);
						}
						errs.push(e);
						next.push((module, item));
						// a failed attempt must not leave constraints or refinements behind
						self.reset_transient();
					}
				}
			}
			self.tlog(|| {
				format!(
					"pass {pass}: {pass_ok} ok, {} failed (retried later) in {}",
					next.len(),
					trace::ms(pass_t0.elapsed())
				)
			});
			if !progress && !next.is_empty() && self.trace.is_some() {
				self.tlog(|| format!("pass {pass}: no progress; stuck items (first 10):"));
				for ((m, it), e) in next.iter().zip(&errs).take(10) {
					let saved = std::mem::replace(&mut self.module, m.clone());
					let label = self.item_label(it);
					self.module = saved;
					let msg = e.msg.lines().next().unwrap_or("").to_string();
					self.tlog(|| format!("    {label}: {msg}"));
				}
			}
			if next.is_empty() {
				self.check_totality_of_created();
				return;
			}
			// definitions that refer to each other: elaborate each cycle as a group.
			// Do this even when the pass made progress: waiting for a zero-progress
			// pass can retry the same stuck cycles hundreds of times and keep every
			// failed attempt's metavariables alive until memory runs out.
			// Elaborate every cycle that is now resolvable before retrying the rest of
			// the pending items: one pass over all items costs many seconds, so waiting
			// one pass per group makes a chain of groups very slow.
			let mut did_group = false;
			while !next.is_empty() && self.try_groups(&next, &mut waiting, &mut pending_names) {
				did_group = true;
				next = next
					.into_iter()
					.filter(|(m, it)| match &it.item {
						TopLevel::Binding(b) => !self.globals.contains_key(&{
							let saved = std::mem::replace(&mut self.module, m.clone());
							let k = self.def_key(&b.name.item);
							self.module = saved;
							k
						}),
						_ => true,
					})
					.collect();
			}
			if next.is_empty() {
				self.check_totality_of_created();
				return;
			}
			if did_group {
				pending = next;
				continue;
			}
			if !progress {
				// Nothing could be elaborated and no cycle could be run: elaborate the
				// deferred items for real, to report their errors (and let one that is
				// self-contained after all still succeed).
				let mut any = false;
				for (module, item) in deferred {
					self.module = module.clone();
					match self.elab_item(item) {
						Ok(()) => {
							if let TopLevel::Binding(b) = &item.item {
								pending_names.remove(&(module.clone(), b.name.item.clone()));
							}
							any = true;
						}
						Err(e) => {
							errs.push(e);
							self.reset_transient();
						}
					}
				}
				if any {
					next = next
						.into_iter()
						.filter(|(m, it)| match &it.item {
							TopLevel::Binding(b) => !self.globals.contains_key(&{
								let saved = std::mem::replace(&mut self.module, m.clone());
								let k = self.def_key(&b.name.item);
								self.module = saved;
								k
							}),
							_ => true,
						})
						.collect();
					pending = next;
					continue;
				}
				self.errors.extend(errs);
				self.check_totality_of_created();
				return;
			}
			pending = next;
		}
	}
}

/// the name a failure is waiting for, if it is only an undefined dependency
fn missing_name(e: &ElabError) -> Option<String> {
	let msg = e.msg.lines().next()?;
	if let Some(rest) = msg.strip_prefix("unbound name `") {
		return rest.strip_suffix('`').map(str::to_string);
	}
	if let Some(rest) = msg.strip_suffix("` is not defined yet") {
		if let Some(i) = rest.find('`') {
			return Some(rest[i + 1..].to_string());
		}
	}
	None
}

/// apply a closed term to arguments, beta-reducing as far as it has lambdas
fn beta(f: &T, args: &[T], fc: &dyn Fn(&Name, usize) -> usize) -> T {
	let mut f = f.clone();
	let mut i = 0;
	while i < args.len() {
		let body = match &*f {
			Term::Lam(_, _, b) => b.clone(),
			_ => break,
		};
		f = subst(&body, 0, &args[i], fc);
		i += 1;
	}
	for a in &args[i..] {
		f = Rc::new(Term::App(f, a.clone()));
	}
	f
}

/// How many of the innermost enclosing binders `t` refers to: one more than the largest index
/// of a variable free in `t`, or 0 when it is closed.
fn free_depth(t: &T, under: usize, fc: Arity, out: &mut usize) {
	match &**t {
		Term::Var(i) => {
			if *i >= under {
				*out = (*out).max(*i - under + 1);
			}
		}
		_ => {
			map_children(t, under, fc, &mut |c, d| {
				free_depth(c, d, fc, out);
				c.clone()
			});
		}
	}
}

/// The argument types of a telescope `Cons (a1 * Cons (a2 * .. Nil))`, if it is written out.
fn telescope_items(t: &T) -> Option<Vec<T>> {
	// a constructor applied to its parameters (a list type has one, erased) and its fields
	let mut args = Vec::new();
	let mut head = t;
	while let Term::App(f, a) = &**head {
		args.push(a);
		head = f;
	}
	match &**head {
		Term::Con(_, 0, _) => Some(vec![]),
		Term::Con(_, 1, _) => match args.first().map(|a| &***a) {
			Some(Term::Pair(a, rest)) => {
				let mut items = vec![a.clone()];
				items.extend(telescope_items(rest)?);
				Some(items)
			}
			_ => None,
		},
		_ => None,
	}
}

/// `B as b c f g` with a known telescope `as = [a1, .., an]` is `\x1..xn. f (g x1 .. xn)`.
/// Writing that out means a composition costs no run-time recursion on `n`, in any
/// optimization mode: `f ~ g` compiles as it did before `~` was variadic, and the argument
/// types, which exist only at compile time, are gone. The lambda is bound by a `let` that
/// states its type as plain arrows, since the kernel checks a lambda against a known type and
/// cannot infer one. A `B` whose telescope is not written out (the definition of `B` itself,
/// or something generic in the arity) is left alone.
fn unroll_compose(args: &[T], fc: Arity) -> Option<T> {
	let tys = telescope_items(&args[0])?;
	if tys.len() > 32 {
		return None;
	}
	let k = tys.len();
	let (b, c) = (&args[1], &args[2]);

	// `a1 -> ... -> ak -> r`, written under `base` binders
	fn arrows(tys: &[T], r: &T, base: usize, fc: Arity) -> T {
		match tys.split_first() {
			None => shift(r, base, 0, fc),
			Some((a, rest)) => Rc::new(Term::Pi(
				Qty::Many,
				"_".into(),
				shift(a, base, 0, fc),
				arrows(rest, r, base + 1, fc),
			)),
		}
	}
	let f_ty = Rc::new(Term::Pi(
		Qty::Many,
		"_".into(),
		b.clone(),
		shift(c, 1, 0, fc),
	));
	let ty: T = Rc::new(Term::Pi(
		Qty::Many,
		"f".into(),
		f_ty,
		Rc::new(Term::Pi(
			Qty::Many,
			"g".into(),
			arrows(&tys, b, 1, fc),
			arrows(&tys, c, 2, fc),
		)),
	));

	let var = |i: usize| -> T { Rc::new(Term::Var(i)) };

	// `f ~ g` with both operands present (the usual case): `\x1..xn. f (g x1 .. xn)`, one
	// closure for `n = 1` and `f g` for `n = 0`. `f` and `g` are bound by typed lets first:
	// the kernel re-infers this term, and a lambda or match as an operand has no inferable type.
	if args.len() >= 5 {
		let (f, g) = (&args[3], &args[4]);
		let f_ty: T = Rc::new(Term::Pi(
			Qty::Many,
			"_".into(),
			b.clone(),
			shift(c, 1, 0, fc),
		));
		let g_ty = arrows(&tys, b, 0, fc);
		let applied: T = if k == 0 {
			// let f : b -> c = F in f G
			let g_in = shift(g, 1, 0, fc);
			Rc::new(Term::Let(
				"f".into(),
				f_ty,
				f.clone(),
				Rc::new(Term::App(var(0), g_in)),
			))
		} else {
			// let f = F in let g = G in let compose = \x1..xk. f (g x1 .. xk) in compose
			let mut inner = var(k);
			for j in 0..k {
				inner = Rc::new(Term::App(inner, var(k - 1 - j)));
			}
			let mut lam: T = Rc::new(Term::App(var(k + 1), inner));
			for i in (0..k).rev() {
				lam = Rc::new(Term::Lam(Qty::Many, format!("x{}", i + 1).into(), lam));
			}
			let compose = Rc::new(Term::Let(
				"compose".into(),
				arrows(&tys, c, 2, fc),
				lam,
				var(0),
			));
			let with_g = Rc::new(Term::Let(
				"g".into(),
				shift(&g_ty, 1, 0, fc),
				shift(g, 1, 0, fc),
				compose,
			));
			Rc::new(Term::Let("f".into(), f_ty, f.clone(), with_g))
		};
		return Some(
			args[5..]
				.iter()
				.fold(applied, |h, x| Rc::new(Term::App(h, x.clone()))),
		);
	}

	// binders, outermost first: f, g, x1 .. xk
	let mut inner = var(k);
	for j in 0..k {
		inner = Rc::new(Term::App(inner, var(k - 1 - j)));
	}
	let mut lam: T = Rc::new(Term::App(var(k + 1), inner));
	for i in (0..k + 2).rev() {
		let n: Name = match i {
			0 => "f".into(),
			1 => "g".into(),
			_ => format!("x{}", i - 1).into(),
		};
		lam = Rc::new(Term::Lam(Qty::Many, n, lam));
	}
	let bound: T = Rc::new(Term::Let("compose".into(), ty, lam, var(0)));
	Some(
		args[3..]
			.iter()
			.fold(bound, |f, a| Rc::new(Term::App(f, a.clone()))),
	)
}
