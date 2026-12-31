//! The match compiler
//!
//! A `@ ?` is a function over its columns. The clauses form a matrix; the compiler splits the
//! first column in which the first clause has a refutable pattern, and for each constructor
//! of that column's type it opens the branch through the *kernel's unifier*: the constructor's
//! result indices are unified with the scrutinee's, and `x = c ps ys` refines the variable.
//! A refinement lives on the kernel's refinement stack for the branch, so the expected type,
//! unification and conversion all see it without rewriting any context. The output is a tree
//! of kernel `Split`s (and `Case`s on a Bool for literal tests) that the kernel re-checks.
//!
//! * a constructor pattern has one sub-pattern for its one explicit field (several fields are
//!   a product pattern). `(p +)` / `(+ p)` are `Sum:Left` / `Sum:Right`
//! * a number pattern at `Nat` is a `Succ` chain. at `Int`, and `Char`/`Float` literals, it is
//!   an equality test and a `Case` on the Bool, which needs a catch-all clause
//! * `_` as a right-hand side marks an impossible case: it is rejected when the case is
//!   possible, and a clause for an impossible case without `_` is an error.
//! * a constructor that is impossible for the scrutinee's indices may be omitted
//! * right-hand sides see the pattern variables by name (a hidden alias, no new binder) the
//!   variables the compiler introduces are hidden.

use super::expr::S;
use super::termutil::shift;
use super::{Binder, ER, Elab, ElabError, GEntry, eerr};
use crate::dtt::Kernel;
use crate::dtt::check::Ctx;
use crate::dtt::conv::Unif;
use crate::dtt::level::Level;
use crate::dtt::nbe::{Closure, Head, V, Value, var};
use crate::dtt::term::{Branch, Lit, Prim, Qty, T, Term};
use crate::parser::{Expr, Literal, Pattern, Span, Spanned, Type};
use std::rc::Rc;

#[derive(Clone)]
pub struct P {
	pub k: PK,
	pub span: Span,
}

#[derive(Clone)]
pub enum PK {
	Wild,
	Var(String),
	Int(i64),
	Float(f64),
	Char(char),
	Ctor(String, Option<Rc<P>>),
	Prod(Rc<P>, Rc<P>),
	Left(Rc<P>),
	Right(Rc<P>),
	And(Vec<P>),
}

#[derive(Clone, Copy)]
pub enum MatchSrc<'a> {
	E(&'a [(Vec<Spanned<Pattern>>, Spanned<Expr>)]),
	T(&'a [(Vec<Spanned<Type>>, Spanned<Type>)]),
}

pub struct MClause<'a> {
	pub pats: Vec<P>,
	pub rhs: S<'a>,
	pub span: Span,
}

#[derive(Clone)]
struct Row<'a> {
	pats: Vec<P>,
	binds: Vec<(String, usize)>,
	rhs: S<'a>,
	id: usize,
}

struct MState {
	used: Vec<bool>,
}

fn pat_from_pattern(p: &Spanned<Pattern>) -> P {
	let span = p.span;
	let k = match &p.item {
		Pattern::Hole => PK::Wild,
		Pattern::Variable(n) => PK::Var(n.clone()),
		Pattern::Literal(Literal::Int(n)) => PK::Int(*n as i64),
		Pattern::Literal(Literal::Float(x)) => PK::Float(*x),
		Pattern::Literal(Literal::Char(c)) => PK::Char(*c),
		Pattern::Literal(Literal::Constructor(q)) => PK::Ctor(q.0.join(":"), None),
		Pattern::Literal(Literal::Nil) => PK::Ctor("List:Nil".into(), None),
		Pattern::Literal(Literal::String(_)) => PK::Wild,
		Pattern::Constructor(q, sub) => {
			PK::Ctor(q.item.0.join(":"), Some(Rc::new(pat_from_pattern(sub))))
		}
		Pattern::Product(a, b) => {
			PK::Prod(Rc::new(pat_from_pattern(a)), Rc::new(pat_from_pattern(b)))
		}
		Pattern::Left(a) => PK::Left(Rc::new(pat_from_pattern(a))),
		Pattern::Right(a) => PK::Right(Rc::new(pat_from_pattern(a))),
		Pattern::And(ps) => PK::And(ps.iter().map(pat_from_pattern).collect()),
	};
	P { k, span }
}

/// a pattern written in type syntax (a type-level `@ ?`)
fn pat_from_type(t: &Spanned<Type>) -> ER<P> {
	let span = t.span;
	let k = match &t.item {
		Type::Hole => PK::Wild,
		Type::Var(n) if n.contains(':') => PK::Ctor(n.clone(), None),
		Type::Var(n) => PK::Var(n.clone()),
		Type::Lit(n) => PK::Int(*n as i64),
		Type::Product(a, b) => PK::Prod(Rc::new(pat_from_type(a)?), Rc::new(pat_from_type(b)?)),
		Type::App(f, a) => match &f.item {
			Type::Var(n) if n.contains(':') => {
				PK::Ctor(n.clone(), Some(Rc::new(pat_from_type(a)?)))
			}
			_ => {
				return eerr(
					span,
					"a constructor pattern takes one argument: write several as a product `(a * b)`",
				);
			}
		},
		Type::Term(e) => match &e.item {
			Expr::Hole => PK::Wild,
			_ => return eerr(span, "this is not a pattern"),
		},
		_ => return eerr(span, "this is not a pattern"),
	};
	Ok(P { k, span })
}

fn vars_of(p: &P, out: &mut Vec<(String, Span)>) {
	match &p.k {
		PK::Var(n) => out.push((n.clone(), p.span)),
		PK::Ctor(_, Some(s)) | PK::Left(s) | PK::Right(s) => vars_of(s, out),
		PK::Prod(a, b) => {
			vars_of(a, out);
			vars_of(b, out);
		}
		PK::And(ps) => {
			for q in ps {
				vars_of(q, out);
			}
		}
		_ => {}
	}
}

/// Rewrite a `p $ q $ ..` pattern at column `col` into an ordinary one. Each variable
/// conjunct becomes an alias of the column (pushed on `binds`), `_` is dropped, and the
/// remaining conjuncts are intersected (`meet_pk`). Splitting the column once, rather than
/// once per conjunct, keeps the kernel's refinement of the scrutinee variable consistent.
fn flatten_and(p: P, col: usize, binds: &mut Vec<(String, usize)>) -> ER<P> {
	let PK::And(ps) = p.k else {
		return Ok(p);
	};
	let mut acc: Option<P> = None;
	for q in ps {
		let q = flatten_and(q, col, binds)?;
		match &q.k {
			PK::Wild => {}
			PK::Var(n) => binds.push((n.clone(), col)),
			_ => {
				acc = Some(match acc {
					None => q,
					Some(a) => meet_pk(a, q)?,
				})
			}
		}
	}
	Ok(acc.unwrap_or(P {
		k: PK::Wild,
		span: p.span,
	}))
}

/// The intersection of two refutable patterns for the same value. The sub-patterns of the
/// result are `And`s, flattened when their own columns are reached.
fn meet_pk(a: P, b: P) -> ER<P> {
	let span = a.span;
	let and = |x: &Rc<P>, y: &Rc<P>| {
		Rc::new(P {
			k: PK::And(vec![(**x).clone(), (**y).clone()]),
			span: x.span,
		})
	};
	let k = match (&a.k, &b.k) {
		(PK::Prod(a1, a2), PK::Prod(b1, b2)) => PK::Prod(and(a1, b1), and(a2, b2)),
		(PK::Left(x), PK::Left(y)) => PK::Left(and(x, y)),
		(PK::Right(x), PK::Right(y)) => PK::Right(and(x, y)),
		(PK::Ctor(n, x), PK::Ctor(m, y)) if n == m => PK::Ctor(
			n.clone(),
			match (x, y) {
				(Some(x), Some(y)) => Some(and(x, y)),
				(Some(s), None) | (None, Some(s)) => Some(s.clone()),
				(None, None) => None,
			},
		),
		(PK::Int(x), PK::Int(y)) if x == y => PK::Int(*x),
		(PK::Float(x), PK::Float(y)) if x == y => PK::Float(*x),
		(PK::Char(x), PK::Char(y)) if x == y => PK::Char(*x),
		(PK::Ctor(n, _), PK::Ctor(m, _)) => {
			return eerr(
				b.span,
				format!("no value matches both `{n}` and `{m}`: this clause can never apply"),
			);
		}
		(PK::Int(_), PK::Int(_)) | (PK::Float(_), PK::Float(_)) | (PK::Char(_), PK::Char(_)) => {
			return eerr(
				b.span,
				"no value is equal to both of these literals: this clause can never apply",
			);
		}
		_ => return eerr(b.span, "these patterns cannot be combined with `$`"),
	};
	Ok(P { k, span })
}

fn is_hole(s: S) -> bool {
	match s {
		S::E(e) => matches!(e.item, Expr::Hole),
		S::T(t) => matches!(t.item, Type::Hole),
	}
}

fn refutable(p: &P) -> bool {
	!matches!(p.k, PK::Wild | PK::Var(_))
}

impl<'a> MatchSrc<'a> {
	fn clauses(self) -> ER<Vec<MClause<'a>>> {
		let mut out = Vec::new();
		match self {
			MatchSrc::E(cs) => {
				for (pats, rhs) in cs {
					let span = pats.first().map_or(rhs.span, |p| p.span);
					out.push(MClause {
						pats: pats.iter().map(pat_from_pattern).collect(),
						rhs: S::E(rhs),
						span,
					});
				}
			}
			MatchSrc::T(cs) => {
				for (pats, rhs) in cs {
					let span = pats.first().map_or(rhs.span, |p| p.span);
					let mut ps = Vec::new();
					for p in pats {
						ps.push(pat_from_type(p)?);
					}
					out.push(MClause {
						pats: ps,
						rhs: S::T(rhs),
						span,
					});
				}
			}
		}
		Ok(out)
	}
}

impl Elab {
	/// `@ ?` against an expected function type: peel one argument per pattern column
	pub fn elab_match_check(&mut self, cx: &Ctx, src: MatchSrc, expected: &V, span: Span) -> ER<T> {
		let clauses = src.clauses()?;
		let arity = self.match_arity(&clauses, span)?;
		let mut cxk = cx.clone();
		let mut exp = expected.clone();
		let mut qs = Vec::new();
		let mut cols = Vec::new();
		for _ in 0..arity {
			let (q, dom, cl) = self.expect_pi(&cxk, &exp, span, arity)?;
			cols.push(cxk.depth());
			cxk = cxk.bind(&format!("§m{}", cols.len()), dom, q);
			exp = self.k.inst(&cl, var(cxk.depth() - 1))?;
			qs.push(q);
		}
		let tree = self.compile_clauses(&cxk, cols, &clauses, &exp, span)?;
		Ok(qs
			.iter()
			.rev()
			.fold(tree, |acc, q| Rc::new(Term::Lam(*q, "x".into(), acc))))
	}

	/// `@ ?` with no expected type: the argument and result types are metavariables
	pub fn elab_match_infer(&mut self, cx: &Ctx, src: MatchSrc, span: Span) -> ER<(T, V)> {
		let clauses = src.clauses()?;
		let arity = self.match_arity(&clauses, span)?;
		let mut cxk = cx.clone();
		let mut cols = Vec::new();
		let mut doms = Vec::new();
		for i in 0..arity {
			let dom = self.fresh_meta_ty(&cxk);
			cols.push(cxk.depth());
			doms.push((cxk.depth(), dom.clone()));
			cxk = cxk.bind(&format!("§m{}", i + 1), dom, Qty::Many);
		}
		let ret = self.fresh_meta_ty(&cxk);
		let tree = self.compile_clauses(&cxk, cols, &clauses, &ret, span)?;
		let mut ty_t = self.k.quote(cxk.depth(), &ret)?;
		for (depth, dom) in doms.iter().rev() {
			let dt = self.k.quote(*depth, dom)?;
			ty_t = Rc::new(Term::Pi(Qty::Many, "x".into(), dt, ty_t));
		}
		let ty = self.k.eval(&cx.env, &ty_t)?;
		let term = (0..arity).fold(tree, |acc, _| {
			Rc::new(Term::Lam(Qty::Many, "x".into(), acc))
		});
		Ok((super::expr::annotate(term, ty_t), ty))
	}

	/// a match over existing variables (the parameters of a type-level function)
	pub fn compile_match_cols(
		&mut self,
		cx: &Ctx,
		cols: Vec<usize>,
		src: MatchSrc,
		ret: &V,
		span: Span,
	) -> ER<T> {
		let clauses = src.clauses()?;
		let arity = self.match_arity(&clauses, span)?;
		if arity != cols.len() {
			return eerr(
				span,
				format!(
					"each clause needs {} pattern(s), one per parameter, but has {arity}",
					cols.len()
				),
			);
		}
		self.compile_clauses(cx, cols, &clauses, ret, span)
	}

	fn match_arity(&self, clauses: &[MClause], span: Span) -> ER<usize> {
		let Some(first) = clauses.first() else {
			return eerr(span, "a match needs at least one clause");
		};
		let n = first.pats.len();
		for c in clauses {
			if c.pats.len() != n {
				return eerr(
					c.span,
					format!(
						"this clause has {} pattern(s), but the first has {n}",
						c.pats.len()
					),
				);
			}
		}
		Ok(n)
	}

	fn expect_pi(&mut self, cx: &Ctx, ty: &V, span: Span, arity: usize) -> ER<(Qty, V, Closure)> {
		let f = self.whnf(ty)?;
		match &*f {
			Value::Pi(q, dom, cl) => Ok((*q, dom.clone(), cl.clone())),
			Value::Neutral(Head::Meta(_), _) => {
				let dom = self.fresh_meta_ty(cx);
				let cx2 = cx.bind("_", dom.clone(), Qty::Many);
				let (cod, _) = self.fresh_meta(&cx2);
				let cl = Closure {
					env: cx.env.clone(),
					body: cod,
				};
				let pi = Rc::new(Value::Pi(Qty::Many, dom.clone(), cl.clone()));
				self.unify(cx.depth(), &f, &pi).map_err(|e| e.at(span))?;
				Ok((Qty::Many, dom, cl))
			}
			_ => {
				let shown = self.show_in(cx, &f);
				eerr(
					span,
					format!(
						"this match takes {arity} argument(s), but it is expected to have type `{shown}`"
					),
				)
			}
		}
	}

	fn compile_clauses(
		&mut self,
		cx: &Ctx,
		cols: Vec<usize>,
		clauses: &[MClause],
		ret: &V,
		span: Span,
	) -> ER<T> {
		// a variable bound twice in one clause
		for c in clauses {
			let mut vs = Vec::new();
			for p in &c.pats {
				vars_of(p, &mut vs);
			}
			for (i, (n, sp)) in vs.iter().enumerate() {
				if vs[..i].iter().any(|(m, _)| m == n) {
					return eerr(
						*sp,
						format!("the variable `{n}` is bound twice in one clause"),
					);
				}
			}
		}
		let rows: Vec<Row> = clauses
			.iter()
			.enumerate()
			.map(|(i, c)| Row {
				pats: c.pats.clone(),
				binds: Vec::new(),
				rhs: c.rhs,
				id: i,
			})
			.collect();
		let mut st = MState {
			used: vec![false; clauses.len()],
		};
		let t = self.compile_rows(
			cx,
			&cols,
			rows,
			ret,
			&mut st,
			"this match is not exhaustive",
			span,
		)?;
		for (i, u) in st.used.iter().enumerate() {
			if !u {
				return eerr(
					clauses[i].span,
					"this clause can never match: the clauses before it already cover every case it could apply to",
				);
			}
		}
		Ok(t)
	}

	#[allow(clippy::too_many_arguments)]
	fn compile_rows(
		&mut self,
		cx: &Ctx,
		cols: &[usize],
		mut rows: Vec<Row>,
		ret: &V,
		st: &mut MState,
		missing: &str,
		span: Span,
	) -> ER<T> {
		self.k.tick()?;
		// settle every `$` pattern before looking at which column to split
		for row in rows.iter_mut() {
			for j in 0..row.pats.len() {
				if matches!(row.pats[j].k, PK::And(_)) {
					let p = row.pats[j].clone();
					row.pats[j] = flatten_and(p, cols[j], &mut row.binds)?;
				}
			}
		}
		let Some(first) = rows.first() else {
			return eerr(span, format!("missing case: {missing}"));
		};
		let Some(j) = first.pats.iter().position(refutable) else {
			return self.select_row(cx, cols, first, ret, st);
		};
		let col = cols[j];
		let pat = first.pats[j].clone();
		match &pat.k {
			PK::Int(_) | PK::Float(_) | PK::Char(_) => {
				self.split_literal(cx, cols, j, &rows, ret, st, &pat, span)
			}
			PK::Prod(..) => self.split_sigma(cx, cols, j, &rows, ret, st, span),
			PK::Ctor(..) | PK::Left(_) | PK::Right(_) => {
				let _ = col;
				self.split_data(cx, cols, j, &rows, ret, st, &pat, span)
			}
			PK::Wild | PK::Var(_) | PK::And(_) => unreachable!(),
		}
	}

	/// the first row matches everything left: elaborate its right-hand side
	fn select_row(
		&mut self,
		cx: &Ctx,
		cols: &[usize],
		row: &Row,
		ret: &V,
		st: &mut MState,
	) -> ER<T> {
		st.used[row.id] = true;
		if is_hole(row.rhs) {
			return eerr(
				row.rhs.span(),
				"this case is possible, so its right-hand side cannot be `_` (`_` marks an impossible case)",
			);
		}
		let mut binds = row.binds.clone();
		for (j, p) in row.pats.iter().enumerate() {
			if let PK::Var(n) = &p.k {
				binds.push((n.clone(), cols[j]));
			}
		}
		let mark = self.aliases.len();
		self.aliases.extend(binds);
		let pm = self.postponed.len();
		let gm = self.goals.len();
		let r = self.check(cx, row.rhs, ret);
		let r = r.and_then(|t| {
			// constraints left over from this branch cannot be retried outside it
			self.retry_postponed().map_err(|e| e.at(row.rhs.span()))?;
			// an arity (`f ~ g`) that this branch's types settle, or leave open and so mean `1`,
			// is decided here: it cannot be retried outside the branch
			for default_one in [false, true] {
				while self.postponed.len() > pm
					&& self
						.narrow_postponed(default_one, pm)
						.map_err(|e| e.at(row.rhs.span()))?
				{
					self.retry_postponed().map_err(|e| e.at(row.rhs.span()))?;
				}
			}
			if self.postponed.len() > pm {
				return eerr(
					row.rhs.span(),
					"cannot decide a type equation in this branch: add a type annotation",
				);
			}
			// a dictionary wanted here is found here: the branch's refinements are gone after it
			self.solve_goals(false).map_err(|e| e.at(row.rhs.span()))?;
			if self.goals[gm.min(self.goals.len())..]
				.iter()
				.any(|g| !g.solved && self.k.metas[g.meta].sol.is_none())
			{
				return eerr(
					row.rhs.span(),
					"cannot determine which instance to use in this branch: add a type annotation",
				);
			}
			Ok(t)
		});
		self.aliases.truncate(mark);
		r
	}

	fn rename_new_vars(cx2: &mut Ctx, from: usize) {
		for k in from..cx2.names.len() {
			cx2.names[k] = format!("§f{k}");
		}
	}

	fn ctor_entry(&self, name: &str, span: Span) -> ER<(crate::dtt::term::Name, usize, bool)> {
		let entry = self.lookup(name);
		match entry {
			Some(GEntry::Ctor { data, idx, binders }) => {
				Ok((data, idx, binders.last() == Some(&Binder::Explicit)))
			}
			Some(_) => eerr(
				span,
				format!("`{name}` is not a constructor, so it cannot be a pattern"),
			),
			None => eerr(span, format!("unknown constructor `{name}` in a pattern")),
		}
	}

	/// view a pattern at a data-typed column as (constructor name, sub-pattern)
	fn as_ctor(&mut self, p: &P, data_name: &str) -> ER<Option<(String, Option<Rc<P>>)>> {
		Ok(match &p.k {
			PK::Ctor(n, s) => Some((n.clone(), s.clone())),
			PK::Left(s) => Some(("Sum:Left".into(), Some(s.clone()))),
			PK::Right(s) => Some(("Sum:Right".into(), Some(s.clone()))),
			// a number at Nat is a Succ chain
			PK::Int(n) if data_name == "Nat" => {
				if *n < 0 {
					return eerr(p.span, "a negative number pattern at `Nat`");
				}
				if *n == 0 {
					Some(("Nat:Zero".into(), None))
				} else {
					Some((
						"Nat:Succ".into(),
						Some(Rc::new(P {
							k: PK::Int(n - 1),
							span: p.span,
						})),
					))
				}
			}
			PK::Wild | PK::Var(_) => None,
			_ => {
				return eerr(
					p.span,
					"this pattern does not match the type of the value it is matched against",
				);
			}
		})
	}

	/// a fresh `D params indices` for a column whose type is still unknown
	fn fresh_data_type(&mut self, cx: &Ctx, data: &crate::dtt::term::Name) -> ER<V> {
		let d = self
			.k
			.datas
			.get(data)
			.cloned()
			.ok_or_else(|| ElabError::new(format!("unknown data type `{data}`")))?;
		let lv: Vec<Level> = (0..d.nlevels).map(|_| self.fresh_level()).collect();
		let args: Vec<V> = (0..d.mask.len()).map(|_| self.fresh_meta_ty(cx)).collect();
		Ok(Rc::new(Value::Data(data.clone(), lv, args)))
	}

	#[allow(clippy::too_many_arguments)]
	fn split_data(
		&mut self,
		cx: &Ctx,
		cols: &[usize],
		j: usize,
		rows: &[Row],
		ret: &V,
		st: &mut MState,
		pat: &P,
		span: Span,
	) -> ER<T> {
		let col = cols[j];
		let mut ty = self.whnf(&cx.types[col])?;
		let inferred_first = match &pat.k {
			PK::Ctor(n, _) if n.starts_with(':') => Some(n.clone()),
			_ => None,
		};
		let (first_data, first_data_label) = if let Some(n) = &inferred_first {
			if matches!(&*ty, Value::Neutral(Head::Meta(_), _)) {
				return eerr(
					pat.span,
					format!("cannot infer the constructor type for `{n}`; write `Type:Ctor`"),
				);
			}
			let dname = match &*ty {
				Value::Data(dname, _, _) => dname.clone(),
				_ => {
					let shown = self.show_in(cx, &ty);
					return eerr(
						pat.span,
						format!("cannot match a value of type `{shown}` against a constructor pattern"),
					);
				}
			};
			(dname, n.clone())
		} else {
			// the first constructor tells us the data type of a column whose type is unknown
			let first_data_name = match &pat.k {
				PK::Left(_) | PK::Right(_) => "Sum:Left".to_string(),
				PK::Ctor(n, _) => n.clone(),
				_ => unreachable!(),
			};
			let (first_data, _, _) = self.ctor_entry(&first_data_name, pat.span).map_err(|e| {
				if matches!(&*ty, Value::Neutral(Head::Meta(_), _)) {
					e.help("add a type annotation, or write `Type:Ctor`")
				} else {
					e
				}
			})?;
			if matches!(&*ty, Value::Neutral(Head::Meta(_), _)) {
				let want = self.fresh_data_type(cx, &first_data)?;
				self.unify(cx.depth(), &ty, &want)
					.map_err(|e| e.at(pat.span))?;
				ty = self.whnf(&ty)?;
			}
			(first_data, first_data_name)
		};
		let Value::Data(dname, lv, args) = &*ty else {
			let shown = self.show_in(cx, &ty);
			return eerr(
				pat.span,
				format!("cannot match a value of type `{shown}` against a constructor pattern"),
			);
		};
		let (dname, lv, args) = (dname.clone(), lv.clone(), args.clone());
		if dname != first_data {
			return eerr(
				pat.span,
				format!(
					"constructor `{first_data_label}` builds `{first_data}`, but the value has type `{dname}`"
				),
			);
		}
		let d = self
			.k
			.datas
			.get(&dname)
			.cloned()
			.ok_or_else(|| ElabError::new(format!("unknown data type `{dname}`")))?;
		let (params, idx) = Kernel::split_args(&d, &args);

		// resolve every row's pattern at this column, checking the type and the arity
		struct View {
			ci: Option<usize>,
			sub: Option<Rc<P>>,
			span: Span,
		}
		let mut views: Vec<View> = Vec::new();
		for row in rows {
			let p = &row.pats[j];
			match self.as_ctor(p, &dname)? {
				None => views.push(View {
					ci: None,
					sub: None,
					span: p.span,
				}),
				Some((n, sub)) => {
					let (rd, ci, has_field) = if let Some(cn) = n.strip_prefix(':') {
						match self.ctor_entry_in_data(&dname, cn) {
							Some(GEntry::Ctor { data, idx, binders }) => {
								(data, idx, binders.last() == Some(&Binder::Explicit))
							}
							_ => {
								return eerr(
									p.span,
									format!("data type `{dname}` has no constructor `{cn}`"),
								);
							}
						}
					} else {
						self.ctor_entry(&n, p.span)?
					};
					if rd != dname {
						return eerr(
							p.span,
							format!(
								"constructor `{n}` builds `{rd}`, but the value has type `{dname}`"
							),
						);
					}
					match (&sub, has_field) {
						(None, true) => {
							return eerr(
								p.span,
								format!(
									"constructor `{n}` has a field: write a pattern for it, as in `{n} x`"
								),
							);
						}
						(Some(s), false) if !matches!(s.k, PK::Wild) => {
							return eerr(
								p.span,
								format!("constructor `{n}` has no field, so it takes no pattern"),
							);
						}
						_ => {}
					}
					views.push(View {
						ci: Some(ci),
						sub,
						span: p.span,
					});
				}
			}
		}

		let xval = self.k.force(&var(col))?;
		let mut branches = Vec::new();
		for ci in 0..d.ctors.len() {
			let cname = d.ctors[ci].name.clone();
			let has_field = self
				.ctor_fields
				.get(&(dname.clone(), ci))
				.copied()
				.unwrap_or(d.ctors[ci].nfields > 0);
			let from = cx.depth();
			let (mut cx2, ys, res_args) = self.k.open_ctor(cx, &d, ci, &lv, &params)?;
			Self::rename_new_vars(&mut cx2, from);
			let (_, cidx) = Kernel::split_args(&d, &res_args);
			let mut con_args = params.clone();
			con_args.extend(ys.iter().cloned());
			let con = self.k.mk_con(&dname, ci, lv.clone(), con_args)?;

			let mark = self.k.refinements.len();
			let mut u = self.k.unify_all(cx2.depth(), &cidx, &idx)?;
			if u == Unif::Ok {
				u = self.k.unify(cx2.depth(), &xval, &con)?;
			}
			let result = match u {
				Unif::Ok => {
					// the rows that apply to this constructor
					let mut new_rows = Vec::new();
					for (row, view) in rows.iter().zip(&views) {
						let mut r = row.clone();
						let field_pat = match view.ci {
							Some(c) if c != ci => continue,
							Some(_) => view.sub.as_ref().map(|s| (**s).clone()),
							None => {
								if let PK::Var(n) = &row.pats[j].k {
									r.binds.push((n.clone(), col));
								}
								None
							}
						};
						let mut pats = r.pats[..j].to_vec();
						if has_field {
							pats.push(field_pat.unwrap_or(P {
								k: PK::Wild,
								span: view.span,
							}));
						}
						pats.extend_from_slice(&r.pats[j + 1..]);
						r.pats = pats;
						new_rows.push(r);
					}
					let mut cols2: Vec<usize> = cols[..j].to_vec();
					if has_field {
						cols2.push(cx2.depth() - 1);
					}
					cols2.extend_from_slice(&cols[j + 1..]);
					let what =
						format!("constructor `{cname}` of `{dname}` is not covered by any clause");
					let body = self.compile_rows(&cx2, &cols2, new_rows, ret, st, &what, span);
					body.map(|b| Some(Branch { ctor: ci, body: b }))
				}
				Unif::Clash => {
					// impossible: a clause for it must be `_`, and it may be omitted
					let mut r = Ok(None);
					for (row, view) in rows.iter().zip(&views) {
						if view.ci == Some(ci) {
							st.used[row.id] = true;
							if !is_hole(row.rhs) {
								r = eerr(
									view.span,
									format!(
										"constructor `{cname}` cannot occur here (its indices do not match), so this clause must be `_`"
									),
								);
								break;
							}
						}
					}
					r
				}
				Unif::Stuck(m) => eerr(
					pat.span,
					format!(
						"cannot decide whether constructor `{cname}` is possible here: {m}. Generalize the index (make it a variable) before matching"
					),
				),
			};
			self.k.refinements.truncate(mark);
			if let Some(b) = result? {
				branches.push(b);
			}
		}
		let data_k: crate::dtt::term::Name = d.name.clone();
		Ok(Rc::new(Term::Split {
			data: data_k,
			var: cx.depth() - 1 - col,
			branches,
		}))
	}

	#[allow(clippy::too_many_arguments)]
	fn split_sigma(
		&mut self,
		cx: &Ctx,
		cols: &[usize],
		j: usize,
		rows: &[Row],
		ret: &V,
		st: &mut MState,
		span: Span,
	) -> ER<T> {
		let col = cols[j];
		let mut ty = self.whnf(&cx.types[col])?;
		if matches!(&*ty, Value::Neutral(Head::Meta(_), _)) {
			let dom = self.fresh_meta_ty(cx);
			let cx2 = cx.bind("_", dom.clone(), Qty::Many);
			let (cod, _) = self.fresh_meta(&cx2);
			let sig = Rc::new(Value::Sigma(
				Qty::Many,
				dom,
				Closure {
					env: cx.env.clone(),
					body: cod,
				},
			));
			self.unify(cx.depth(), &ty, &sig).map_err(|e| e.at(span))?;
			ty = self.whnf(&ty)?;
		}
		let Value::Sigma(q, dom, cl) = &*ty else {
			let shown = self.show_in(cx, &ty);
			return eerr(
				rows[0].pats[j].span,
				format!("a pair pattern `(a * b)` cannot match a value of type `{shown}`"),
			);
		};
		let (a, b) = (var(cx.depth()), var(cx.depth() + 1));
		let bt = self.k.inst(cl, a.clone())?;
		let cx2 = cx.bind("§fst", dom.clone(), *q).bind("§snd", bt, *q);
		let pair = Rc::new(Value::Pair(a, b));
		let xval = self.k.force(&var(col))?;
		let mark = self.k.refinements.len();
		let u = self.k.unify(cx2.depth(), &xval, &pair)?;
		let r = match u {
			Unif::Ok => {
				let mut new_rows = Vec::new();
				for row in rows {
					let mut r = row.clone();
					let p = &row.pats[j];
					let (pa, pb) = match &p.k {
						PK::Prod(x, y) => ((**x).clone(), (**y).clone()),
						PK::Wild => (
							P {
								k: PK::Wild,
								span: p.span,
							},
							P {
								k: PK::Wild,
								span: p.span,
							},
						),
						PK::Var(n) => {
							r.binds.push((n.clone(), col));
							(
								P {
									k: PK::Wild,
									span: p.span,
								},
								P {
									k: PK::Wild,
									span: p.span,
								},
							)
						}
						_ => return eerr(p.span, "this pattern cannot match a pair"),
					};
					let mut pats = r.pats[..j].to_vec();
					pats.push(pa);
					pats.push(pb);
					pats.extend_from_slice(&r.pats[j + 1..]);
					r.pats = pats;
					new_rows.push(r);
				}
				let mut cols2: Vec<usize> = cols[..j].to_vec();
				cols2.push(cx2.depth() - 2);
				cols2.push(cx2.depth() - 1);
				cols2.extend_from_slice(&cols[j + 1..]);
				self.compile_rows(
					&cx2,
					&cols2,
					new_rows,
					ret,
					st,
					"this pair pattern is not covered",
					span,
				)
			}
			_ => eerr(span, "cannot split a pair here"),
		};
		self.k.refinements.truncate(mark);
		let body = r?;
		Ok(Rc::new(Term::Split {
			data: "".into(),
			var: cx.depth() - 1 - col,
			branches: vec![Branch { ctor: 0, body }],
		}))
	}

	#[allow(clippy::too_many_arguments)]
	fn split_literal(
		&mut self,
		cx: &Ctx,
		cols: &[usize],
		j: usize,
		rows: &[Row],
		ret: &V,
		st: &mut MState,
		pat: &P,
		span: Span,
	) -> ER<T> {
		let col = cols[j];
		let ty = self.whnf(&cx.types[col])?;
		// a number at Nat is a Succ chain: split it as a constructor column
		if let (PK::Int(_), Value::Data(n, _, _)) = (&pat.k, &*ty) {
			if &**n == "Nat" {
				let succ = P {
					k: PK::Ctor("Nat:Succ".into(), Some(Rc::new(pat.clone()))),
					span: pat.span,
				};
				return self.split_data(cx, cols, j, rows, ret, st, &succ, span);
			}
		}
		let (want, prim, lit) = match &pat.k {
			PK::Int(n) => ("Int", Prim::IntEq, Lit::Int(*n)),
			PK::Float(x) => ("Float", Prim::FloatEq, Lit::Float(*x)),
			PK::Char(c) => ("Char", Prim::CharEq, Lit::Char(*c)),
			_ => unreachable!(),
		};
		let want_v = self.eval_closed(&Term::global(want, vec![]))?;
		if matches!(&*ty, Value::Neutral(Head::Meta(_), _)) {
			self.unify(cx.depth(), &ty, &want_v)
				.map_err(|e| e.at(pat.span))?;
		} else if !self.k.try_conv(cx.depth(), &ty, &want_v) {
			let shown = self.show_in(cx, &ty);
			return eerr(
				pat.span,
				format!("a `{want}` literal pattern cannot match a value of type `{shown}`"),
			);
		}

		let same = |a: &PK, b: &PK| match (a, b) {
			(PK::Int(x), PK::Int(y)) => x == y,
			(PK::Float(x), PK::Float(y)) => x == y,
			(PK::Char(x), PK::Char(y)) => x == y,
			_ => false,
		};
		let mut true_rows = Vec::new();
		let mut false_rows = Vec::new();
		for row in rows {
			let p = &row.pats[j];
			match &p.k {
				PK::Wild | PK::Var(_) => {
					true_rows.push(row.clone());
					false_rows.push(row.clone());
				}
				k if same(k, &pat.k) => {
					let mut r = row.clone();
					r.pats[j] = P {
						k: PK::Wild,
						span: p.span,
					};
					true_rows.push(r);
				}
				PK::Int(_) | PK::Float(_) | PK::Char(_) => false_rows.push(row.clone()),
				_ => return eerr(p.span, "this pattern does not match a literal"),
			}
		}
		let catch_all =
			format!("patterns on `{want}` literals need a catch-all clause (a variable or `_`)");
		let t_body = self.compile_rows(
			cx,
			cols,
			true_rows,
			ret,
			st,
			"this literal case is not covered",
			span,
		)?;
		let f_body = self.compile_rows(cx, cols, false_rows, ret, st, &catch_all, span)?;

		let x_t = Term::var(cx.depth() - 1 - col);
		let scrut = Term::app(
			Rc::new(Term::Prim(prim)),
			vec![x_t, Rc::new(Term::Lit(lit))],
		);
		let r_t = self.k.quote(cx.depth(), ret)?;
		let ar = self.arity_table();
		let r_shift = shift(&r_t, 1, 0, &|d, c| {
			if d.is_empty() {
				2
			} else {
				ar.get(d).and_then(|v| v.get(c)).copied().unwrap_or(0)
			}
		});
		let motive = Rc::new(Term::Lam(Qty::Many, "_".into(), r_shift));
		Ok(Rc::new(Term::Case {
			data: "Bool".into(),
			scrut,
			motive,
			branches: vec![
				Branch {
					ctor: 0,
					body: f_body,
				},
				Branch {
					ctor: 1,
					body: t_body,
				},
			],
		}))
	}
}
