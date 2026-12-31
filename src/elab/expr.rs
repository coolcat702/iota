//! Bidirectional elaboration of the mixed AST. Types and terms share one set of rules:
//! the surface `Expr` and `Type` nodes are first normalized to one `Node` view.
//!
//! * names: locals, then globals; implicit arguments are inserted at a global reference from
//!   its list of binder kinds
//! * `Type n` is a universe; a bare `Type` is a level variable
//! * a product is a pair where a term is expected and a product type where a type is
//!   expected; in type syntax it is always a type
//! * a number literal is `Int`, and `Nat` where a `Nat` is expected
//! * the expected type is propagated into the result type of an application before the
//!   arguments are checked, so `id 3 : Nat` makes the literal a `Nat`

use super::matching::MatchSrc;
use super::termutil::shift;
use super::{Binder, ER, Elab, ElabError, GEntry, eerr};
use crate::dtt::check::Ctx;
use crate::dtt::level::Level;
use crate::dtt::nbe::{Closure, Env, Head, V, Value, var};
use crate::dtt::term::{Lit, Qty, T, Term};
use crate::parser::{Expr, Literal, Quantity, Span, Spanned, Type};
use num_bigint::BigUint;
use std::rc::Rc;

#[derive(Clone, Copy)]
pub enum S<'a> {
	E(&'a Spanned<Expr>),
	T(&'a Spanned<Type>),
}

impl S<'_> {
	pub fn span(&self) -> Span {
		match self {
			S::E(e) => e.span,
			S::T(t) => t.span,
		}
	}
}

enum Node<'a> {
	Name(String),
	NatLit(u64),
	Lit(&'a Literal),
	Fn(&'a Spanned<String>, S<'a>),
	App(S<'a>, S<'a>),
	Arrow(S<'a>, S<'a>),
	Pi(Quantity, &'a str, S<'a>, S<'a>),
	Sigma(Quantity, &'a str, S<'a>, S<'a>),
	/// the flag is true for type syntax, where a product is always a type
	Prod(S<'a>, S<'a>, bool),
	Sum(S<'a>, S<'a>),
	Hole,
	Match(MatchSrc<'a>),
	/// `[name = e]`, an argument that names an implicit parameter
	Named(&'a Spanned<String>, S<'a>),
	/// `let x [: T] = v in body`
	Let(&'a Spanned<String>, Option<&'a Spanned<Type>>, S<'a>, S<'a>),
	Bad(&'static str),
}

fn node(s: S<'_>) -> Node<'_> {
	match s {
		S::E(e) => match &e.item {
			Expr::Qualified(q) => Node::Name(q.0.join(":")),
			Expr::Literal(l) => Node::Lit(l),
			Expr::Fn(x, b) => Node::Fn(x, S::E(b)),
			Expr::App(f, a) => Node::App(S::E(f), S::E(a)),
			Expr::Match(cs) => Node::Match(MatchSrc::E(cs)),
			Expr::Product(a, b) => Node::Prod(S::E(a), S::E(b), false),
			Expr::Hole => Node::Hole,
			Expr::Type(t) => node(S::T(t)),
			Expr::Named(n, v) => Node::Named(n, S::E(v)),
			Expr::Let(x, ann, v, b) => Node::Let(x, ann.as_deref(), S::E(v), S::E(b)),
		},
		S::T(t) => match &t.item {
			Type::Unit => Node::Name("Unit".into()),
			Type::Int => Node::Name("Int".into()),
			Type::Float => Node::Name("Float".into()),
			Type::Char => Node::Name("Char".into()),
			Type::Var(n) => Node::Name(n.clone()),
			Type::Fn(a, b) => Node::Arrow(S::T(a), S::T(b)),
			Type::Sum(a, b) => Node::Sum(S::T(a), S::T(b)),
			Type::Product(a, b) => Node::Prod(S::T(a), S::T(b), true),
			Type::App(f, a) => Node::App(S::T(f), S::T(a)),
			Type::Lit(n) => Node::NatLit(*n),
			Type::Hole => Node::Hole,
			Type::Pi(q, x, a, b) => Node::Pi(*q, x, S::T(a), S::T(b)),
			Type::Sigma(q, x, a, b) => Node::Sigma(*q, x, S::T(a), S::T(b)),
			Type::Annot(..) => Node::Bad(
				"a constructor result annotation (`C x : T`) is only allowed in a `type` declaration",
			),
			Type::Match(cs) => Node::Match(MatchSrc::T(cs)),
			Type::Term(e) => node(S::E(e)),
		},
	}
}

fn qty(q: Quantity) -> Qty {
	match q {
		Quantity::Zero => Qty::Zero,
		Quantity::One => Qty::One,
		Quantity::Omega => Qty::Many,
	}
}

/// `let f : ty = t in f`: the kernel cannot infer a lambda's type, so a lambda whose type the
/// elaborator inferred carries it
pub fn annotate(t: T, ty: T) -> T {
	Rc::new(Term::Let("f".into(), ty, t, Term::var(0)))
}

fn lit_nat(n: u64) -> T {
	Rc::new(Term::Lit(Lit::Nat(BigUint::from(n))))
}

impl Elab {
	/// weak head normal form: look through solved metavariables and unfold a saturated
	/// definition (a type alias) at the head
	pub fn whnf(&mut self, v: &V) -> ER<V> {
		let mut v = self.k.force(v)?;
		for _ in 0..64 {
			let next = match &*v {
				Value::Neutral(Head::Global(n, lv), sp) => self.k.unfold_raw(n, lv, sp)?,
				_ => None,
			};
			match next {
				Some(u) => v = self.k.force(&u)?,
				None => break,
			}
		}
		Ok(v)
	}

	pub fn eval_closed(&mut self, t: &T) -> ER<V> {
		Ok(self.k.eval(&Env::new(vec![]), t)?)
	}

	fn global_ty(&mut self, name: &str) -> ER<V> {
		self.eval_closed(&Term::global(name, vec![]))
	}

	fn is_nat(&mut self, v: &V) -> bool {
		matches!(&**v, Value::Data(n, _, a) if &**n == "Nat" && a.is_empty())
	}

	pub fn show_in(&mut self, cx: &Ctx, v: &V) -> String {
		self.k.show(cx.depth(), v, &cx.names)
	}

	fn local(&self, cx: &Ctx, name: &str) -> Option<usize> {
		// names that start with `§` are variables the match compiler introduced: hidden
		cx.names
			.iter()
			.rposition(|n| n == name && !n.starts_with('§'))
	}

	pub fn infer(&mut self, cx: &Ctx, s: S) -> ER<(T, V)> {
		let span = s.span();
		self.cur_span = Some(span);
		self.infer_inner(cx, s, span).map_err(|e| e.at(span))
	}

	fn infer_inner(&mut self, cx: &Ctx, s: S, span: Span) -> ER<(T, V)> {
		match node(s) {
			Node::Name(n) => self.infer_name(cx, &n, span),
			Node::NatLit(n) => {
				let nat = self.eval_closed(&Term::data("Nat", vec![]))?;
				Ok((lit_nat(n), nat))
			}
			Node::Lit(l) => self.infer_literal(cx, l, span),
			Node::Fn(x, body) => {
				let dom = self.fresh_meta_ty(cx);
				let cx2 = cx.bind(&x.item, dom.clone(), Qty::Many);
				let (bt, bty) = self.infer(&cx2, body)?;
				let bty_t = self.k.quote(cx2.depth(), &bty)?;
				let pi = Rc::new(Value::Pi(
					Qty::Many,
					dom,
					Closure {
						env: cx.env.clone(),
						body: bty_t,
					},
				));
				let lam = Rc::new(Term::Lam(Qty::Many, x.item.as_str().into(), bt));
				let pi_t = self.k.quote(cx.depth(), &pi)?;
				Ok((annotate(lam, pi_t), pi))
			}
			Node::Let(x, ann, val, body) => {
				let (tt, vt, vty) = self.let_head(cx, ann, val)?;
				let vv = self.k.eval(&cx.env, &vt)?;
				// the body is elaborated knowing the value, so a type that depends on it
				// reduces; its type then already has the value in place of the variable
				let cx2 = cx.define(&x.item, vty, vv);
				let (bt, bty) = self.infer(&cx2, body)?;
				Ok((Rc::new(Term::Let(x.item.as_str().into(), tt, vt, bt)), bty))
			}
			Node::App(f, a) if matches!(node(f), Node::Match(_)) => {
				let Node::Match(src) = node(f) else {
					unreachable!()
				};
				let res = self.fresh_meta_ty(cx);
				let t = self.elab_match_app(cx, src, a, &res, span)?;
				Ok((t, res))
			}
			Node::App(..) => self.elab_app(cx, s, None),
			Node::Arrow(a, b) => self.pi_type(cx, "_", Qty::Many, a, b, false),
			Node::Pi(q, x, a, b) => self.pi_type(cx, x, qty(q), a, b, false),
			Node::Sigma(q, x, a, b) => self.pi_type(cx, x, qty(q), a, b, true),
			Node::Prod(a, b, type_only) => {
				if type_only {
					let (at, l1) = self.infer_sort(cx, a)?;
					return self.sigma_rest(cx, at, l1, b);
				}
				let (at, aty) = self.infer(cx, a)?;
				let aty = self.whnf(&aty)?;
				if let Value::Type(l1) = &*aty {
					// `a` is a type, so this is a product type
					return self.sigma_rest(cx, at, l1.clone(), b);
				}
				// a pair, with a non-dependent pair type
				let (bt, bty) = self.infer(cx, b)?;
				let bty_t = self.k.quote(cx.depth(), &bty)?;
				let arity = self.arity_table();
				let bty_t = shift(&bty_t, 1, 0, &|d, c| {
					arity.get(d).and_then(|v| v.get(c)).copied().unwrap_or(0)
				});
				let sig = Rc::new(Value::Sigma(
					Qty::Many,
					aty,
					Closure {
						env: cx.env.clone(),
						body: bty_t,
					},
				));
				Ok((Rc::new(Term::Pair(at, bt)), sig))
			}
			Node::Sum(a, b) => {
				let l = self.fresh_level();
				let at = self.check_type_at(cx, a, &l)?;
				let bt = self.check_type_at(cx, b, &l)?;
				let t = Term::app(Term::data("Sum", vec![l.clone()]), vec![at, bt]);
				Ok((t, Rc::new(Value::Type(l))))
			}
			Node::Hole => {
				let (t, _) = self.fresh_meta(cx);
				let ty = self.fresh_meta_ty(cx);
				Ok((t, ty))
			}
			Node::Match(src) => self.elab_match_infer(cx, src, span),
			Node::Named(n, _) => eerr(
				span,
				format!(
					"`[{} = ..]` names an implicit parameter, so it must follow the function it is passed to",
					n.item
				),
			),
			Node::Bad(m) => eerr(span, m),
		}
	}

	fn infer_literal(&mut self, cx: &Ctx, l: &Literal, span: Span) -> ER<(T, V)> {
		let _ = cx;
		match l {
			Literal::Int(i) => Ok((
				Rc::new(Term::Lit(Lit::Int(*i as i64))),
				self.global_ty("Int")?,
			)),
			Literal::Float(f) => Ok((Rc::new(Term::Lit(Lit::Float(*f))), self.global_ty("Float")?)),
			Literal::Char(c) => Ok((Rc::new(Term::Lit(Lit::Char(*c))), self.global_ty("Char")?)),
			Literal::Constructor(q) => self.infer_name(cx, &q.0.join(":"), span),
			Literal::Nil | Literal::String(_) => eerr(
				span,
				"lists and strings need the Prelude's `List`, which is not ported yet",
			),
		}
	}

	/// `s` is a type: its elaboration and universe level
	pub fn infer_sort(&mut self, cx: &Ctx, s: S) -> ER<(T, Level)> {
		let (t, ty) = self.infer(cx, s)?;
		let ty = self.whnf(&ty)?;
		match &*ty {
			Value::Type(l) => Ok((t, l.clone())),
			Value::Neutral(Head::Meta(_), _) => {
				let l = self.fresh_level();
				self.unify(cx.depth(), &ty, &Rc::new(Value::Type(l.clone())))
					.map_err(|e| e.at(s.span()))?;
				Ok((t, l))
			}
			_ => {
				let shown = self.show_in(cx, &ty);
				eerr(
					s.span(),
					format!("expected a type, but this has type `{shown}`"),
				)
			}
		}
	}

	fn check_type_at(&mut self, cx: &Ctx, s: S, l: &Level) -> ER<T> {
		let (t, l1) = self.infer_sort(cx, s)?;
		self.k
			.level_leq(&l1, l, "the parts of a sum live in one universe")
			.map_err(|e| ElabError::from(e).at(s.span()))?;
		Ok(t)
	}

	fn pi_type(&mut self, cx: &Ctx, x: &str, q: Qty, a: S, b: S, sigma: bool) -> ER<(T, V)> {
		let (at, l1) = self.infer_sort(cx, a)?;
		let av = self.k.eval(&cx.env, &at)?;
		let cx2 = cx.bind(x, av, Qty::Many);
		let (bt, l2) = self.infer_sort(&cx2, b)?;
		let t = if sigma {
			Term::Sigma(q, x.into(), at, bt)
		} else {
			Term::Pi(q, x.into(), at, bt)
		};
		Ok((Rc::new(t), Rc::new(Value::Type(l1.max(&l2)))))
	}

	fn sigma_rest(&mut self, cx: &Ctx, at: T, l1: Level, b: S) -> ER<(T, V)> {
		let av = self.k.eval(&cx.env, &at)?;
		let cx2 = cx.bind("_", av, Qty::Many);
		let (bt, l2) = self.infer_sort(&cx2, b)?;
		Ok((
			Rc::new(Term::Sigma(Qty::Many, "_".into(), at, bt)),
			Rc::new(Value::Type(l1.max(&l2))),
		))
	}

	/// Eta-expand `body` (a term in `cx`) to the number of explicit arrows of its type, so a
	/// definition whose body is a function only by application (`f = g ~ h`, point-free) takes
	/// its arguments as lambdas. Its arity is then its full arity: it unfolds only when fully
	/// applied, and a recursive call in an argument position cannot unfold ahead of its data.
	pub fn eta_expand(&mut self, cx: &Ctx, body: &T, ty: &V) -> ER<T> {
		let mut qs: Vec<Qty> = Vec::new();
		let mut cur = ty.clone();
		// the type that remains after each argument
		let mut rest: Vec<V> = vec![ty.clone()];
		for _ in 0..64 {
			let f = self.whnf(&cur)?;
			match &*f {
				Value::Pi(q, _, cl) => {
					qs.push(*q);
					cur = self.k.inst(cl, var(cx.depth() + qs.len() - 1))?;
					rest.push(cur.clone());
				}
				_ => break,
			}
		}
		let mut lams: Vec<(Qty, crate::dtt::term::Name)> = Vec::new();
		let mut inner = body.clone();
		while let Term::Lam(q, x, b) = &*inner.clone() {
			lams.push((*q, x.clone()));
			inner = b.clone();
		}
		if qs.len() <= lams.len() {
			return Ok(body.clone());
		}
		let extra = qs.len() - lams.len();
		// a match cannot be applied directly: the kernel infers the type of the head of an
		// application, and a `Split` has none to infer, so it carries its type
		if matches!(&*inner, Term::Split { .. } | Term::Pair(..)) {
			let ty_t = self.k.quote(cx.depth() + lams.len(), &rest[lams.len()])?;
			inner = annotate(inner, ty_t);
		}
		let ar = self.arity_table();
		let fc = |d: &crate::dtt::term::Name, c: usize| {
			if d.is_empty() {
				2
			} else {
				ar.get(d).and_then(|v| v.get(c)).copied().unwrap_or(0)
			}
		};
		let mut t = shift(&inner, extra, 0, &fc);
		for i in (0..extra).rev() {
			t = Rc::new(Term::App(t, Term::var(i)));
		}
		for q in qs[lams.len()..].iter().rev() {
			t = Rc::new(Term::Lam(*q, "x".into(), t));
		}
		for (q, x) in lams.into_iter().rev() {
			t = Rc::new(Term::Lam(q, x, t));
		}
		Ok(t)
	}

	fn infer_name(&mut self, cx: &Ctx, name: &str, span: Span) -> ER<(T, V)> {
		// a pattern variable of the clause being elaborated names an existing variable; a
		// binder inside the right-hand side that is newer shadows it
		let alias = self
			.aliases
			.iter()
			.rev()
			.find(|(n, _)| n == name)
			.map(|(_, l)| *l);
		let local = self.local(cx, name);
		let pos = match (alias, local) {
			(Some(l), Some(p)) => Some(if p > l { p } else { l }),
			(Some(l), None) => Some(l),
			(None, p) => p,
		};
		if let Some(pos) = pos {
			let i = cx.depth() - 1 - pos;
			let (t, ty) = (Term::var(i), cx.types[pos].clone());
			if let Some((_, binders)) = self.self_refs.iter().find(|(l, _)| *l == pos).cloned() {
				return self.insert_implicits(cx, t, ty, &binders);
			}
			return Ok((t, ty));
		}
		if name == "Type" {
			let l = self.fresh_level();
			return Ok((
				Rc::new(Term::Type(l.clone())),
				Rc::new(Value::Type(l.succ())),
			));
		}
		if name.starts_with(':') {
			return eerr(
				span,
				format!("cannot infer the constructor type for `{name}`; write `Type:Ctor`"),
			);
		}
		let Some(entry) = self.lookup(name) else {
			return Err(ElabError::new(format!("unbound name `{name}`")).at(span));
		};
		self.infer_global_entry(cx, entry)
	}

	fn fresh_levels(&mut self, n: u32) -> Vec<Level> {
		(0..n).map(|_| self.fresh_level()).collect()
	}

	pub fn infer_global_entry(&mut self, cx: &Ctx, e: GEntry) -> ER<(T, V)> {
		match e {
			GEntry::Def { kname, binders } => {
				let def = self
					.k
					.globals
					.get(&kname)
					.cloned()
					.ok_or_else(|| ElabError::new(format!("`{kname}` is not defined yet")))?;
				let lv = self.fresh_levels(def.nlevels);
				let ty = self.k.eval(&Env::new(lv.clone()), &def.ty)?;
				self.insert_implicits(cx, Rc::new(Term::Global(kname, lv)), ty, &binders)
			}
			GEntry::Data { kname } => {
				let d = self
					.k
					.datas
					.get(&kname)
					.cloned()
					.ok_or_else(|| ElabError::new(format!("`{kname}` is not defined yet")))?;
				let lv = self.fresh_levels(d.nlevels);
				let ty = self.k.eval(&Env::new(lv.clone()), &d.sig)?;
				Ok((Rc::new(Term::Data(kname, lv)), ty))
			}
			GEntry::Ctor { data, idx, binders } => {
				let d = self
					.k
					.datas
					.get(&data)
					.cloned()
					.ok_or_else(|| ElabError::new(format!("`{data}` is not defined yet")))?;
				let lv = self.fresh_levels(d.nlevels);
				let ty = self.k.eval(&Env::new(lv.clone()), &d.ctors[idx].ty)?;
				self.insert_implicits(cx, Rc::new(Term::Con(data, idx, lv)), ty, &binders)
			}
			GEntry::Prim(p) => {
				let ty = self.k.prim_type(p)?;
				Ok((Rc::new(Term::Prim(p)), ty))
			}
			GEntry::Pending { kname, sig } => Ok((Rc::new(Term::Data(kname, vec![])), sig)),
			GEntry::Class { kname } => {
				let d = self
					.k
					.datas
					.get(&kname)
					.cloned()
					.ok_or_else(|| ElabError::new(format!("`{kname}` is not defined yet")))?;
				let lv = self.fresh_levels(d.nlevels);
				let ty = self.k.eval(&Env::new(lv.clone()), &d.sig)?;
				Ok((Rc::new(Term::Data(kname, lv)), ty))
			}
		}
	}

	/// apply a global to a metavariable for each leading implicit binder
	fn is_kind_value(v: &V) -> bool {
		match &**v {
			Value::Type(_) => true,
			Value::Pi(_, _, c) => {
				matches!(&*c.body, Term::Type(_)) || matches!(&*c.body, Term::Pi(..))
			}
			_ => false,
		}
	}

	fn insert_implicits(
		&mut self,
		cx: &Ctx,
		mut t: T,
		mut ty: V,
		binders: &[Binder],
	) -> ER<(T, V)> {
		for b in binders {
			if *b == Binder::Explicit {
				break;
			}
			let f = self.whnf(&ty)?;
			let Value::Pi(_, dom, c) = &*f else { break };
			let (mt, mv) = self.fresh_meta(cx);
			if let Value::Neutral(Head::Meta(m), _) = &*mv {
				self.meta_decl.insert(*m, (dom.clone(), cx.depth()));
			}
			if *b == Binder::Implicit && Self::is_kind_value(dom) {
				if let Value::Neutral(Head::Meta(m), _) = &*mv {
					self.type_metas.insert(*m);
				}
			}
			if *b == Binder::Instance {
				// a dictionary: found by instance resolution once the types are known
				self.new_goal(cx, &mv, dom);
			}
			t = Rc::new(Term::App(t, mt));
			ty = self.k.inst(c, mv)?;
		}
		Ok((t, ty))
	}

	/// the names of the leading binders of a signature
	fn pi_names(t: &T) -> Vec<String> {
		let mut names = Vec::new();
		let mut t = t.clone();
		while let Term::Pi(_, x, _, b) = &*t.clone() {
			names.push(x.to_string());
			t = b.clone();
		}
		names
	}

	/// The head of an application that passes implicit arguments by name: a definition or a
	/// constructor, whose implicit binders are found in its signature by name.
	fn infer_head_named(&mut self, cx: &Ctx, head: S, named: &[S]) -> ER<(T, V)> {
		let span = head.span();
		let Node::Name(n) = node(head) else {
			return eerr(
				span,
				"implicit arguments can only be passed by name to a function that is named",
			);
		};
		if self.local(cx, &n).is_some() {
			return eerr(
				span,
				format!("`{n}` is a local variable: only definitions take implicit arguments by name"),
			);
		}
		let Some(entry) = self.lookup(&n) else {
			return Err(ElabError::new(format!("unbound name `{n}`")).at(span));
		};
		let (t, ty, binders, sig) = match entry {
			GEntry::Def { kname, binders } => {
				let def = self
					.k
					.globals
					.get(&kname)
					.cloned()
					.ok_or_else(|| ElabError::new(format!("`{kname}` is not defined yet")))?;
				let lv = self.fresh_levels(def.nlevels);
				let ty = self.k.eval(&Env::new(lv.clone()), &def.ty)?;
				(Rc::new(Term::Global(kname, lv)), ty, binders, def.ty.clone())
			}
			GEntry::Ctor { data, idx, binders } => {
				let d = self
					.k
					.datas
					.get(&data)
					.cloned()
					.ok_or_else(|| ElabError::new(format!("`{data}` is not defined yet")))?;
				let lv = self.fresh_levels(d.nlevels);
				let ty = self.k.eval(&Env::new(lv.clone()), &d.ctors[idx].ty)?;
				(Rc::new(Term::Con(data, idx, lv)), ty, binders, d.ctors[idx].ty.clone())
			}
			_ => {
				return eerr(
					span,
					format!("`{n}` has no implicit parameters to pass by name"),
				);
			}
		};
		let names = Self::pi_names(&sig);
		self.insert_implicits_named(cx, t, ty, &binders, &names, named, &n, span)
	}

	/// `insert_implicits`, except that an implicit binder named in `named` is given that
	/// argument (checked against the binder's type) instead of a metavariable.
	#[allow(clippy::too_many_arguments)]
	fn insert_implicits_named(
		&mut self,
		cx: &Ctx,
		mut t: T,
		mut ty: V,
		binders: &[Binder],
		names: &[String],
		named: &[S],
		fname: &str,
		span: Span,
	) -> ER<(T, V)> {
		let mut pending: Vec<(&Spanned<String>, S)> = named
			.iter()
			.filter_map(|a| match node(*a) {
				Node::Named(n, v) => Some((n, v)),
				_ => None,
			})
			.collect();
		for (i, b) in binders.iter().enumerate() {
			if *b == Binder::Explicit {
				break;
			}
			let f = self.whnf(&ty)?;
			let Value::Pi(_, dom, c) = &*f else { break };
			let given = match (b, names.get(i)) {
				(Binder::Implicit, Some(nm)) => pending.iter().position(|(n, _)| n.item == *nm),
				_ => None,
			};
			if let Some(pos) = given {
				let (_, v) = pending.remove(pos);
				let at = self.check(cx, v, dom)?;
				let av = self.k.eval(&cx.env, &at)?;
				t = Rc::new(Term::App(t, at));
				ty = self.k.inst(c, av)?;
				continue;
			}
			let (mt, mv) = self.fresh_meta(cx);
			if let Value::Neutral(Head::Meta(m), _) = &*mv {
				self.meta_decl.insert(*m, (dom.clone(), cx.depth()));
			}
			if *b == Binder::Implicit && Self::is_kind_value(dom) {
				if let Value::Neutral(Head::Meta(m), _) = &*mv {
					self.type_metas.insert(*m);
				}
			}
			if *b == Binder::Instance {
				self.new_goal(cx, &mv, dom);
			}
			t = Rc::new(Term::App(t, mt));
			ty = self.k.inst(c, mv)?;
		}
		if let Some((n, v)) = pending.first() {
			let avail: Vec<&str> = binders
				.iter()
				.zip(names)
				.take_while(|(b, _)| **b != Binder::Explicit)
				.filter(|(b, nm)| **b == Binder::Implicit && !nm.starts_with('§'))
				.map(|(_, nm)| nm.as_str())
				.collect();
			let _ = span;
			return Err(ElabError::new(format!(
				"`{fname}` has no implicit parameter `{}` (or it is given twice)",
				n.item
			))
			.at(v.span())
			.help(if avail.is_empty() {
				format!("`{fname}` has no implicit parameters")
			} else {
				format!("its implicit parameters are: {}", avail.join(", "))
			}));
		}
		Ok((t, ty))
	}

	fn collect_app<'a>(&self, mut s: S<'a>) -> (S<'a>, Vec<S<'a>>) {
		let mut args = Vec::new();
		while let Node::App(f, a) = node(s) {
			args.push(a);
			s = f;
		}
		args.reverse();
		(s, args)
	}

	fn elab_app(&mut self, cx: &Ctx, s: S, expected: Option<&V>) -> ER<(T, V)> {
		self.elab_app_once(cx, s, expected)
	}

	/// Find the constructor `ctor` of the kernel data type `data`. The source constructor
	/// entries carry the binder kinds needed for implicit argument insertion; they live in
	/// `globals` under the source type name, which may differ from the kernel name by a module
	/// prefix, so scan by kernel name and index.
	pub(super) fn ctor_entry_in_data(
		&self,
		data: &crate::dtt::term::Name,
		ctor: &str,
	) -> Option<GEntry> {
		let d = self.k.datas.get(data)?;
		let idx = d.ctors.iter().position(|c| c.name.as_ref() == ctor)?;
		let binders = self.globals.values().find_map(|e| match e {
			GEntry::Ctor {
				data: dd,
				idx: ii,
				binders,
			} if dd == data && *ii == idx => Some(binders.clone()),
			_ => None,
		})?;
		Some(GEntry::Ctor {
			data: data.clone(),
			idx,
			binders,
		})
	}

	/// The data type at the end of an expected type. A bare constructor value is expected at a
	/// function type whose result is the data type; a constructor application is expected at
	/// the data type directly. Strip Pi binders for the first case.
	fn expected_data_head(
		&mut self,
		cx: &Ctx,
		exp: &V,
		span: Span,
	) -> ER<crate::dtt::term::Name> {
		let mut cur = self.whnf(exp)?;
		for _ in 0..64 {
			match &*cur {
				Value::Data(n, _, _) => return Ok(n.clone()),
				Value::Pi(_, _, cl) => {
					cur = self.k.inst(cl, var(cx.depth()))?;
					cur = self.whnf(&cur)?;
				}
				Value::Neutral(Head::Meta(_), _) => {
					return eerr(
						span,
						"cannot infer the constructor type; write `Type:Ctor`",
					);
				}
				_ => break,
			}
		}
		let shown = self.show_in(cx, &cur);
		eerr(
			span,
			format!("expected a data type for `:Ctor`, found `{shown}`; write `Type:Ctor`"),
		)
	}

	/// Resolve `:Ctor` against the expected type. Returns the constructor entry, its data
	/// type, its index and whether it has an explicit field.
	fn resolve_inferred_ctor(
		&mut self,
		cx: &Ctx,
		name: &str,
		exp: &V,
		span: Span,
	) -> ER<(GEntry, crate::dtt::term::Name, usize, bool)> {
		let ctor = name.strip_prefix(':').unwrap_or(name);
		if matches!(&*self.whnf(exp)?, Value::Neutral(Head::Meta(_), _)) {
			return eerr(
				span,
				"cannot infer the constructor type; write `Type:Ctor`",
			);
		}
		let dname = self.expected_data_head(cx, exp, span)?;
		let Some(entry) = self.ctor_entry_in_data(&dname, ctor) else {
			return eerr(
				span,
				format!("data type `{dname}` has no constructor `{ctor}`"),
			);
		};
		let GEntry::Ctor { idx, binders, .. } = &entry else {
			unreachable!()
		};
		let idx = *idx;
		let has_field = self
			.ctor_fields
			.get(&(dname.clone(), idx))
			.copied()
			.unwrap_or(binders.last() == Some(&Binder::Explicit));
		Ok((entry, dname, idx, has_field))
	}

	fn elab_app_once(&mut self, cx: &Ctx, s: S, expected: Option<&V>) -> ER<(T, V)> {
		let span = s.span();
		let (head, args) = self.collect_app(s);
		// `f [n = 2] x`: the named implicit arguments belong to `f`, wherever they stand
		let (named, args): (Vec<S>, Vec<S>) = args
			.into_iter()
			.partition(|a| matches!(node(*a), Node::Named(..)));

		// `Type n`
		if let Node::Name(n) = node(head) {
			if n == "Type" && self.local(cx, "Type").is_none() {
				if let [arg] = args.as_slice() {
					let k = match node(*arg) {
						Node::NatLit(k) => Some(k),
						Node::Lit(Literal::Int(k)) if *k >= 0 => Some(*k as u64),
						_ => None,
					};
					let Some(k) = k else {
						return eerr(arg.span(), "the level of `Type` must be a number");
					};
					let l = Level::konst(k as u32);
					return Ok((
						Rc::new(Term::Type(l.clone())),
						Rc::new(Value::Type(l.succ())),
					));
				}
				return eerr(
					span,
					"`Type` takes one level argument: `Type 0`, `Type 1`, ...",
				);
			}
		}

		let inferred_head = match node(head) {
			Node::Name(n) if n.starts_with(':') => Some(n),
			Node::Lit(Literal::Constructor(q))
				if q.0.len() == 1 && q.0[0].starts_with(':') => Some(q.0[0].clone()),
			_ => None,
		};
		let (mut ft, mut fty) = if let Some(n) = inferred_head {
			if !named.is_empty() {
				return eerr(
					span,
					"`[name = ..]` implicit arguments cannot be passed to an inferred constructor",
				);
			}
			let Some(exp) = expected else {
				return eerr(
					span,
					format!("cannot infer the constructor type for `{n}`; write `Type:Ctor`"),
				);
			};
			let (entry, _, _, _) = self.resolve_inferred_ctor(cx, &n, exp, span)?;
			self.infer_global_entry(cx, entry)?
		} else if named.is_empty() {
			self.infer(cx, head)?
		} else {
			self.infer_head_named(cx, head, &named)?
		};

		// propagate the expected type into the result type, so the arguments see it
		if let Some(exp) = expected {
			let mark = self.mark();
			let mut ty = fty.clone();
			let mut ok = true;
			for _ in &args {
				let f = self.whnf(&ty)?;
				match &*f {
					Value::Pi(_, _, c) => {
						let ph = self.fresh_meta_ty(cx);
						ty = self.k.inst(c, ph)?;
					}
					_ => {
						ok = false;
						break;
					}
				}
			}
			if ok && self.unify(cx.depth(), &ty, exp).is_err() {
				self.rollback(mark);
			}
		}

		let nargs = args.len();
		for (i, arg) in args.into_iter().enumerate() {
			let mut f = self.whnf(&fty)?;
			// `compn f g x`: the type of `compn f g` is `Fn ?as b`, stuck until the
			// arity is known, and the arguments so far may already determine it
			if !matches!(&*f, Value::Pi(..) | Value::Neutral(Head::Meta(_), _))
				&& self.blocking_arity_meta(&f)?.is_some()
			{
				self.retry_postponed().map_err(|e| e.at(span))?;
				if self.narrow_postponed(false, 0).map_err(|e| e.at(span))? {
					self.retry_postponed().map_err(|e| e.at(span))?;
				}
				f = self.whnf(&fty)?;
				// still open (`lift add x y`: `Fn ?as ?b` fits any number of arguments of
				// `add`): the arguments that follow are the arity
				if !matches!(&*f, Value::Pi(..) | Value::Neutral(Head::Meta(_), _))
					&& self
						.arity_from_args(&f, nargs - i)
						.map_err(|e| e.at(span))?
				{
					f = self.whnf(&fty)?;
				}
			}
			let (dom, cl) = match &*f {
				Value::Pi(_, dom, cl) => (dom.clone(), cl.clone()),
				Value::Neutral(Head::Meta(_), _) => {
					// ?f applied to an argument: it must be a function
					let dom = self.fresh_meta_ty(cx);
					let cx2 = cx.bind("_", dom.clone(), Qty::Many);
					let (cod_t, _) = self.fresh_meta(&cx2);
					let cl = Closure {
						env: cx.env.clone(),
						body: cod_t,
					};
					let pi = Rc::new(Value::Pi(Qty::Many, dom.clone(), cl.clone()));
					self.unify(cx.depth(), &f, &pi)
						.map_err(|e| e.at(arg.span()))?;
					(dom, cl)
				}
				_ => {
					let shown = self.show_in(cx, &f);
					let what = crate::dtt::term::show(&ft, &mut cx.names.clone());
					return eerr(
						arg.span(),
						format!("`{what}` is applied to too many arguments: it has type `{shown}`"),
					);
				}
			};
			let at = self.check(cx, arg, &dom)?;
			let av = if self.k.closure_uses_arg(&cl) {
				self.k.eval(&cx.env, &at)?
			} else {
				var(cx.depth())
			};
			ft = Rc::new(Term::App(ft, at));
			fty = self.k.inst(&cl, av)?;
			self.retry_postponed().map_err(|e| e.at(span))?;
			self.solve_goals(false).map_err(|e| e.at(span))?;
		}
		Ok((ft, fty))
	}

	pub fn check(&mut self, cx: &Ctx, s: S, expected: &V) -> ER<T> {
		let span = s.span();
		self.cur_span = Some(span);
		let exp = self.whnf(expected)?;
		self.check_inner(cx, s, &exp, span).map_err(|e| e.at(span))
	}

	/// `(@? p1 -> e1 ? p2 -> e2 ;) a`: a match applied to its scrutinee. The argument is
	/// elaborated first, so the patterns and branches are checked knowing its type; a match
	/// elaborated on its own has to work that type out from the patterns alone.
	fn elab_match_app(
		&mut self,
		cx: &Ctx,
		src: MatchSrc,
		arg: S,
		res: &V,
		span: Span,
	) -> ER<T> {
		let (at, aty) = self.infer(cx, arg)?;
		let res_t = self.k.quote(cx.depth() + 1, res)?;
		let pi = Rc::new(Value::Pi(
			Qty::Many,
			aty,
			Closure {
				env: cx.env.clone(),
				body: res_t,
			},
		));
		let m = self.elab_match_check(cx, src, &pi, span)?;
		// the kernel cannot infer a lambda's type, so the match carries it
		let pi_t = self.k.quote(cx.depth(), &pi)?;
		Ok(Rc::new(Term::App(annotate(m, pi_t), at)))
	}

	/// `let x [: T] = v`: the type as a term, the value as a term, and the type. Without an
	/// annotation the type is whatever the value infers to.
	fn let_head(&mut self, cx: &Ctx, ann: Option<&Spanned<Type>>, val: S) -> ER<(T, T, V)> {
		match ann {
			Some(t) => {
				let (tt, _) = self.infer_sort(cx, S::T(t))?;
				let tv = self.k.eval(&cx.env, &tt)?;
				let vt = self.check(cx, val, &tv)?;
				Ok((tt, vt, tv))
			}
			None => {
				let (vt, vty) = self.infer(cx, val)?;
				let tt = self.k.quote(cx.depth(), &vty)?;
				Ok((tt, vt, vty))
			}
		}
	}

	fn check_inner(&mut self, cx: &Ctx, s: S, exp: &V, span: Span) -> ER<T> {
		match node(s) {
			Node::Name(n) if n.starts_with(':') => {
				let (entry, _dname, _idx, has_field) =
					self.resolve_inferred_ctor(cx, &n, exp, span)?;
				if has_field && matches!(&**exp, Value::Data(..)) {
					let ctor = n.strip_prefix(':').unwrap_or(&n);
					return eerr(
						span,
						format!("constructor `{ctor}` needs a field; write `{n} (...)`"),
					);
				}
				let (t, ty) = self.infer_global_entry(cx, entry)?;
				self.subsume(cx, &ty, exp, span)?;
				return Ok(t);
			}
			Node::Lit(Literal::Constructor(q))
				if q.0.len() == 1 && q.0[0].starts_with(':') =>
			{
				let n = q.0[0].clone();
				let (entry, _dname, _idx, has_field) =
					self.resolve_inferred_ctor(cx, &n, exp, span)?;
				if has_field && matches!(&**exp, Value::Data(..)) {
					let ctor = n.strip_prefix(':').unwrap_or(&n);
					return eerr(
						span,
						format!("constructor `{ctor}` needs a field; write `{n} (...)`"),
					);
				}
				let (t, ty) = self.infer_global_entry(cx, entry)?;
				self.subsume(cx, &ty, exp, span)?;
				return Ok(t);
			}
			Node::Fn(x, body) => {
				if let Value::Pi(q, dom, cl) = &**exp {
					let cx2 = cx.bind(&x.item, dom.clone(), *q);
					let ret = self.k.inst(cl, var(cx.depth()))?;
					let bt = self.check(&cx2, body, &ret)?;
					return Ok(Rc::new(Term::Lam(*q, x.item.as_str().into(), bt)));
				}
			}
			Node::Let(x, ann, val, body) => {
				let (tt, vt, vty) = self.let_head(cx, ann, val)?;
				let vv = self.k.eval(&cx.env, &vt)?;
				let cx2 = cx.define(&x.item, vty, vv);
				let bt = self.check(&cx2, body, exp)?;
				return Ok(Rc::new(Term::Let(x.item.as_str().into(), tt, vt, bt)));
			}
			Node::Prod(a, b, false) => {
				if let Value::Sigma(_, dom, cl) = &**exp {
					let at = self.check(cx, a, dom)?;
					let av = self.k.eval(&cx.env, &at)?;
					let bty = self.k.inst(cl, av)?;
					let bt = self.check(cx, b, &bty)?;
					return Ok(Rc::new(Term::Pair(at, bt)));
				}
			}
			Node::Hole => {
				return Ok(self.fresh_meta(cx).0);
			}
			Node::Match(src) => return self.elab_match_check(cx, src, exp, span),
			Node::Lit(Literal::Int(n)) if self.is_nat(exp) => {
				if *n < 0 {
					return eerr(span, "a negative number where a `Nat` is expected");
				}
				return Ok(lit_nat(*n as u64));
			}
			Node::App(f, a) if matches!(node(f), Node::Match(_)) => {
				let Node::Match(src) = node(f) else {
					unreachable!()
				};
				return self.elab_match_app(cx, src, a, exp, span);
			}
			Node::App(..) => {
				let (t, ty) = self.elab_app(cx, s, Some(exp))?;
				self.subsume(cx, &ty, exp, span)?;
				return Ok(t);
			}
			_ => {}
		}
		let (t, ty) = self.infer(cx, s)?;
		self.subsume(cx, &ty, exp, span)?;
		Ok(t)
	}

	/// `actual` is usable where `expected` is: equal, except that a universe is accepted
	/// in any higher one (cumulativity)
	pub fn subsume(&mut self, cx: &Ctx, actual: &V, expected: &V, span: Span) -> ER<()> {
		let a = self.whnf(actual)?;
		let e = self.whnf(expected)?;
		match (&*a, &*e) {
			(Value::Type(l1), Value::Type(l2)) => self
				.k
				.level_leq(l1, l2, "cumulativity")
				.map_err(|er| ElabError::from(er).at(span)),
			(Value::Pi(_, d1, c1), Value::Pi(_, d2, c2)) => {
				self.unify_expect(cx, d2, d1, span)?;
				let x = var(cx.depth());
				let (r1, r2) = (self.k.inst(c1, x.clone())?, self.k.inst(c2, x)?);
				let cx2 = cx.bind("_", d1.clone(), Qty::Many);
				self.subsume(&cx2, &r1, &r2, span)
			}
			_ => self.unify_expect(cx, expected, actual, span),
		}
	}

	pub fn unify_expect(&mut self, cx: &Ctx, expected: &V, actual: &V, span: Span) -> ER<()> {
		match self.unify(cx.depth(), expected, actual) {
			Ok(()) => self.retry_postponed().map_err(|e| e.at(span)),
			Err(e) => {
				let (se, sa) = (self.show_in(cx, expected), self.show_in(cx, actual));
				let mut err =
					ElabError::new(format!("type mismatch: expected `{se}`, found `{sa}`"))
						.at(span)
						.kind(e.kind);
				if e.kind == super::ErrKind::Occurs {
					err.msg =
						format!("cannot construct an infinite type: expected `{se}`, found `{sa}`");
				} else if !e.msg.starts_with("cannot unify") {
					err = err.help(e.msg);
				}
				Err(err)
			}
		}
	}
}
