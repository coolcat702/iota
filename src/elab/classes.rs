//! Type classes by dictionary passing
//!
//! * A **class** becomes a record type with one constructor `Mk` and one field per method,
//!   and a selector global per method:
//!       m : {params} -> [C params] -> {method's own binders} -> T
//!   (implicit binders for the class parameters, one instance binder, then the method's own).
//! * A **constraint** `(a : C, D)` adds one dictionary binder per class after `a`. At a use,
//!   the dictionary is a *goal*, solved once the types are known: first the dictionaries in
//!   scope, then the instance being defined, then the global instances (first match wins:
//!   the instance's binders become metavariables, its result is unified with the goal, and
//!   its own dictionary binders become new goals). A goal whose type still has unknowns is
//!   postponed.
//! * An **instance** is a global that builds the dictionary. Its context is inferred from the
//!   constraints its methods put on its own type variables (`eq (a : Eqable) : ...` in
//!   `instance Eqable (List a)`): a method binder that names an instance variable is a
//!   constraint, any other binder is a method-level binder. Heads may be type constructors
//!   (`instance Functor List`). Method types must be convertible with the class's field type.
//!   A method written `= _` is an axiom. The dictionary global is opaque to ordinary forcing:
//!   only a selection unfolds it (the kernel's `dict` flag), or a recursive dictionary would
//!   loop in every traversal.
//! * A **superclass** (`class Monad (m : Applicative) |= ...`) is one more field of the class's
//!   record, after the methods, holding the dictionary of the superclass at the same type, with a
//!   hidden selector global. An instance fills it by solving the goal `Super T` like any other
//!   (so the superclass instance must exist first), and a dictionary in scope also stands for
//!   its superclasses (and theirs): a goal `Functor m` is solved by projecting it out of a
//!   `Monad m` dictionary.
//! * Not decided (rejected with a message): default methods, overlap checks.

use super::defs::{BinderInfo, free_names_ty, lam_chain, pi_chain};
use super::expr::S;
use super::termutil::shift;
use super::{
	Binder, ClassInfo, CurInst, ER, Elab, ElabError, GEntry, Goal, MethodInfo, SuperInfo, eerr,
};
use crate::dtt::check::Ctx;
use crate::dtt::level::Level;
use crate::dtt::nbe::{Elim, Env, Head, V, Value, var};
use crate::dtt::term::{Branch, Name, Qty, T, Term};
use crate::parser::{Binding, Constraint, Span, Spanned, Type};
use std::collections::HashMap;
use std::rc::Rc;

fn short(n: &str) -> String {
	n.rsplit(':').next().unwrap_or(n).to_string()
}

/// a printable key for an instance head, from the syntax
fn head_text(t: &Spanned<Type>) -> String {
	match &t.item {
		Type::Var(n) => n.clone(),
		Type::Unit => "Unit".into(),
		Type::Int => "Int".into(),
		Type::Float => "Float".into(),
		Type::Char => "Char".into(),
		Type::App(f, a) => format!("{} {}", head_text(f), head_text(a)),
		Type::Product(a, b) => format!("({}*{})", head_text(a), head_text(b)),
		Type::Sum(a, b) => format!("({}+{})", head_text(a), head_text(b)),
		Type::Fn(a, b) => format!("({}->{})", head_text(a), head_text(b)),
		Type::Lit(n) => n.to_string(),
		_ => "_".into(),
	}
}

impl Elab {
	pub fn elab_class(
		&mut self,
		name: &Spanned<String>,
		params: &[Spanned<String>],
		supers: &[Spanned<String>],
		methods: &[Spanned<Binding>],
		span: Span,
	) -> ER<()> {
		let key = self.def_key(&name.item);
		if self.globals.contains_key(&key) {
			return eerr(name.span, format!("`{}` is already defined", name.item));
		}
		if params.len() != 1 {
			return eerr(
				span,
				"a class has exactly one parameter (classes with several parameters are not supported)",
			);
		}
		let k = params.len();
		let mut kinds = Vec::new();
		let mut cx = Ctx::new(vec![]);
		let mut pinfos: Vec<BinderInfo> = Vec::new();
		for p in params {
			let (kt, kv) = self.fresh_kind(&mut kinds);
			cx = cx.bind(&p.item, kv, Qty::Zero);
			pinfos.push(BinderInfo {
				name: p.item.clone(),
				q: Qty::Zero,
				dom_t: kt,
				kind: Binder::Implicit,
			});
		}

		// the methods, in the context of the parameters
		let mut fields: Vec<T> = Vec::new();
		let mut own: Vec<usize> = Vec::new();
		// the kind of each of a method's own binders: a constraint on one is a dictionary
		let mut own_kinds: Vec<Vec<Binder>> = Vec::new();
		let mut mnames: Vec<(String, Span)> = Vec::new();
		for mb in methods {
			let b = &mb.item;
			if b.value.is_some() {
				return eerr(
					mb.span,
					"default methods in classes are not supported yet (this is an open design question)",
				);
			}
			if !b.with_clauses.is_empty() {
				return eerr(mb.span, "a method cannot have local `&` definitions");
			}
			if mnames.iter().any(|(n, _)| *n == b.name.item) {
				return eerr(
					b.name.span,
					format!("method `{}` is declared twice", b.name.item),
				);
			}
			let skey = self.def_key(&b.name.item);
			if self.globals.contains_key(&skey) {
				return eerr(b.name.span, format!("`{}` is already defined", b.name.item));
			}
			let (cx2, oinfos) = self.elab_binders_from(&cx, &b.constraints, &mut kinds, &[])?;
			let (sig_inner, _) = self.infer_sort(&cx2, S::T(&b.typ))?;
			own.push(oinfos.len());
			own_kinds.push(oinfos.iter().map(|i| i.kind.clone()).collect());
			fields.push(pi_chain(&oinfos, sig_inner));
			mnames.push((b.name.item.clone(), b.name.span));
		}

		// the superclasses: a dictionary field each, after the methods
		let nmeth = fields.len();
		let mut super_classes: Vec<Name> = Vec::new();
		for s in supers {
			let Some(GEntry::Class { kname: sk }) = self.lookup(&s.item) else {
				return eerr(
					s.span,
					format!("`{}` is not a class, so it cannot be a superclass", s.item),
				);
			};
			if super_classes.contains(&sk) {
				return eerr(
					s.span,
					format!("`{}` is listed as a superclass twice", s.item),
				);
			}
			// the class parameter is the first (and only) variable of the context
			let (dt, _) = self.dict_binder(&cx, 0, &sk, s.span)?;
			fields.push(dt);
			own.push(0);
			own_kinds.push(Vec::new());
			mnames.push((format!("§super_{}_of_{}", short(&sk), name.item), s.span));
			super_classes.push(sk);
		}
		let nm = fields.len();

		// the record type
		let kname: Name = key.as_str().into();
		let level = self.fresh_level();
		let sig_infos: Vec<BinderInfo> = pinfos
			.iter()
			.map(|i| BinderInfo {
				name: i.name.clone(),
				q: Qty::Many,
				dom_t: i.dom_t.clone(),
				kind: Binder::Explicit,
			})
			.collect();
		let sig_t = pi_chain(&sig_infos, Rc::new(Term::Type(level)));
		let ar = self.arity_table();
		let fc = |d: &Name, c: usize| {
			if d.is_empty() {
				2
			} else {
				ar.get(d).and_then(|v| v.get(c)).copied().unwrap_or(0)
			}
		};
		let mut cinfos: Vec<BinderInfo> = pinfos
			.iter()
			.map(|i| BinderInfo {
				name: i.name.clone(),
				q: Qty::Zero,
				dom_t: i.dom_t.clone(),
				kind: Binder::Implicit,
			})
			.collect();
		for (j, f) in fields.iter().enumerate() {
			// field j sits under the parameters and the j fields before it
			cinfos.push(BinderInfo {
				name: mnames[j].0.clone(),
				q: Qty::Many,
				dom_t: shift(f, j, 0, &fc),
				kind: Binder::Explicit,
			});
		}
		let result = Term::app(
			Rc::new(Term::Data(kname.clone(), vec![])),
			(0..k).map(|i| Term::var(nm + k - 1 - i)),
		);
		let ctors = vec![(Name::from("Mk"), pi_chain(&cinfos, result))];
		self.default_kinds(&kinds)?;
		self.no_postponed(span)?;
		let fin = self.finish_data(
			&name.item,
			&kname,
			&sig_t,
			&ctors,
			vec![true; k],
			&fields,
			span,
		)?;

		// the selectors
		let mut pdoms: Vec<(Qty, Name, T)> = Vec::new();
		let mut t = fin.ctors[0].1.clone();
		for _ in 0..k {
			let Term::Pi(q, x, a, b) = &*t.clone() else {
				return eerr(span, "internal: malformed record constructor");
			};
			pdoms.push((*q, x.clone(), a.clone()));
			t = b.clone();
		}
		let mut infos = Vec::new();
		let mut sinfos = Vec::new();
		for (j, (mname, _)) in mnames.iter().enumerate() {
			let skey = self.def_key(mname);
			let class_t = Term::app(
				Rc::new(Term::Data(kname.clone(), fin.levels.clone())),
				(0..k).map(|i| Term::var(k - 1 - i)),
			);
			let inner = Rc::new(Term::Pi(
				Qty::Many,
				"d".into(),
				class_t,
				shift(&fin.extra[j], 1, 0, &fc),
			));
			let sel_ty = pdoms.iter().rev().fold(inner, |acc, (q, x, a)| {
				Rc::new(Term::Pi(*q, x.clone(), a.clone(), acc))
			});
			let split = Rc::new(Term::Split {
				data: kname.clone(),
				var: 0,
				branches: vec![Branch {
					ctor: 0,
					body: Term::var(nm - 1 - j),
				}],
			});
			let sel_body = pdoms.iter().rev().fold(
				Rc::new(Term::Lam(Qty::Many, "d".into(), split)),
				|acc, (q, x, _)| Rc::new(Term::Lam(*q, x.clone(), acc)),
			);
			self.k
				.add_def(&skey, fin.np, sel_ty, sel_body)
				.map_err(|e| {
					ElabError::new(format!("the kernel rejected the selector `{mname}`: {e}"))
						.at(span)
				})?;
			if j >= nmeth {
				// a superclass selector is never written in a program: the solver applies it
				sinfos.push(SuperInfo {
					class: super_classes[j - nmeth].clone(),
					selector: skey.as_str().into(),
					field: j,
				});
				continue;
			}
			let mut binders = vec![Binder::Implicit; k];
			binders.push(Binder::Instance);
			binders.extend(own_kinds[j].iter().cloned());
			infos.push(MethodInfo {
				name: mname.clone(),
				selector: skey.as_str().into(),
				field: fin.extra[j].clone(),
				own: own[j],
			});
			self.globals.insert(
				skey.clone(),
				GEntry::Def {
					kname: skey.as_str().into(),
					binders,
				},
			);
		}
		for key2 in [format!("{}:{}", self.module, name.item), name.item.clone()] {
			self.globals.insert(
				key2,
				GEntry::Class {
					kname: kname.clone(),
				},
			);
		}
		self.classes.insert(
			kname.clone(),
			ClassInfo {
				kname,
				nparams: k,
				methods: infos,
				supers: sinfos,
			},
		);
		Ok(())
	}

	/// `(a : C)`: the dictionary binder's domain, `C a`. The class parameter and the variable
	/// have the same kind.
	pub(super) fn dict_binder(
		&mut self,
		cx: &Ctx,
		var_level: usize,
		class: &Name,
		span: Span,
	) -> ER<(T, V)> {
		let (ct, cty) = self.infer_global_entry(
			cx,
			GEntry::Class {
				kname: class.clone(),
			},
		)?;
		let f = self.whnf(&cty)?;
		let Value::Pi(_, dom, _) = &*f else {
			return eerr(span, format!("`{class}` is not a class with a parameter"));
		};
		let var_kind = cx.types[var_level].clone();
		self.unify(cx.depth(), dom, &var_kind)
			.map_err(|e| e.at(span))?;
		let term = Rc::new(Term::App(ct, Term::var(cx.depth() - 1 - var_level)));
		let val = self.k.eval(&cx.env, &term)?;
		Ok((term, val))
	}

	pub fn elab_instance(
		&mut self,
		class: &Spanned<String>,
		args: &[Spanned<Type>],
		bindings: &[Spanned<Binding>],
		span: Span,
	) -> ER<()> {
		let r = self.elab_instance_inner(class, args, bindings, span);
		// drop the placeholder that stood for the dictionary while its methods were elaborated
		if r.is_err()
			&& let Some(ci) = self.cur_inst.take()
			&& self
				.k
				.globals
				.get(&ci.key)
				.is_some_and(|d| d.body.is_none() && d.dict)
		{
			self.k.globals.remove(&ci.key);
		}
		r
	}

	#[allow(clippy::too_many_lines)]
	fn elab_instance_inner(
		&mut self,
		class: &Spanned<String>,
		args: &[Spanned<Type>],
		bindings: &[Spanned<Binding>],
		span: Span,
	) -> ER<()> {
		let Some(GEntry::Class { kname: ckey }) = self.lookup(&class.item) else {
			return eerr(class.span, format!("unknown class `{}`", class.item));
		};
		let info = self
			.classes
			.get(&ckey)
			.cloned()
			.ok_or_else(|| ElabError::new(format!("`{}` is not a class", class.item)))?;
		if args.len() != info.nparams {
			return eerr(
				span,
				format!(
					"class `{}` takes {} type argument(s), the instance gives {}",
					class.item,
					info.nparams,
					args.len()
				),
			);
		}
		let inst_key = format!(
			"{}@{}",
			ckey,
			args.iter().map(head_text).collect::<Vec<_>>().join(",")
		);
		if self.globals.contains_key(&inst_key) {
			return eerr(
				span,
				format!("this instance of `{}` is already declared", class.item),
			);
		}

		// an instance is found by the head of the type, and an alias has already been unfolded
		// by the time one is looked for, so an instance on an alias could never be selected
		for a in args {
			if let Some(alias) = self.alias_head(a) {
				return eerr(
					a.span,
					format!(
						"`{alias}` is an alias, so an instance on it cannot be told from an instance on what it stands for; \
						 declare a type with its own constructor instead (`type {alias} .. = {alias} (..)`)"
					),
				);
			}
		}

		// the instance's own type variables
		let mut free = Vec::new();
		for a in args {
			free_names_ty(a, &mut Vec::new(), &mut free);
		}
		let vars: Vec<String> = free
			.into_iter()
			.filter(|n| {
				n.chars()
					.next()
					.is_some_and(|c| c.is_lowercase() || c == '_')
					&& self.lookup(n).is_none()
			})
			.collect();
		let mut kinds = Vec::new();
		let mut cx = Ctx::new(vec![]);
		let mut infos: Vec<BinderInfo> = Vec::new();
		for v in &vars {
			let (kt, kv) = self.fresh_kind_in(&cx, &mut kinds);
			cx = cx.bind(v, kv, Qty::Zero);
			infos.push(BinderInfo {
				name: v.clone(),
				q: Qty::Zero,
				dom_t: kt,
				kind: Binder::Implicit,
			});
		}

		// the head: the class applied to the instance's types, kinds checked against the class's
		let d = self
			.k
			.datas
			.get(&ckey)
			.cloned()
			.ok_or_else(|| ElabError::new("the class record is missing"))?;
		let lv: Vec<Level> = (0..d.nlevels).map(|_| self.fresh_level()).collect();
		let mut sigv = self.k.eval(&Env::new(lv.clone()), &d.sig)?;
		let mut arg_terms: Vec<T> = Vec::new();
		let mut arg_vals: Vec<V> = Vec::new();
		for a in args {
			let (t, ty) = self.infer(&cx, S::T(a))?;
			let f = self.whnf(&sigv)?;
			let Value::Pi(_, dom, cl) = &*f else {
				return eerr(a.span, "internal: malformed class signature");
			};
			self.subsume(&cx, &ty, dom, a.span)?;
			let av = self.k.eval(&cx.env, &t)?;
			sigv = self.k.inst(cl, av.clone())?;
			arg_terms.push(t);
			arg_vals.push(av);
		}

		// the context: constraints that the methods put on the instance's variables
		let mut ctx_cons: Vec<(String, Name)> = Vec::new();
		for mb in bindings {
			for c in &mb.item.constraints {
				if !vars.contains(&c.item.type_var.item) {
					continue;
				}
				for cn in &c.item.class_names {
					match self.lookup(&cn.item) {
						Some(GEntry::Class { kname }) => {
							let pair = (c.item.type_var.item.clone(), kname);
							if !ctx_cons.contains(&pair) {
								ctx_cons.push(pair);
							}
						}
						_ => return eerr(cn.span, format!("`{}` is not a class", cn.item)),
					}
				}
			}
		}
		for (v, ck) in &ctx_cons {
			let level = vars.iter().position(|x| x == v).unwrap();
			let (dt, dv) = self.dict_binder(&cx, level, ck, span)?;
			let nm = format!("§dict_{}_{}", short(ck), v);
			cx = cx.bind(&nm, dv, Qty::Many);
			infos.push(BinderInfo {
				name: nm,
				q: Qty::Many,
				dom_t: dt,
				kind: Binder::Instance,
			});
		}
		let ndicts = ctx_cons.len();
		let ar = self.arity_table();
		let fc = |d: &Name, c: usize| {
			if d.is_empty() {
				2
			} else {
				ar.get(d).and_then(|v| v.get(c)).copied().unwrap_or(0)
			}
		};
		let arg_terms_in: Vec<T> = arg_terms.iter().map(|t| shift(t, ndicts, 0, &fc)).collect();

		// the instance being defined: a goal for its own type is solved by itself
		let key_name: Name = inst_key.as_str().into();
		self.cur_inst = Some(CurInst {
			class: ckey.clone(),
			key: key_name.clone(),
			args: arg_vals.clone(),
			ninst: infos.len(),
		});
		// a placeholder in the kernel: a goal solved by the instance itself mentions it, and
		// evaluating that term looks the global up
		{
			let class_t0 = Term::app(
				Rc::new(Term::Data(ckey.clone(), lv.clone())),
				arg_terms
					.iter()
					.map(|t| shift(t, ndicts, 0, &fc))
					.collect::<Vec<_>>(),
			);
			let sig0 = pi_chain(&infos, class_t0);
			self.k.globals.insert(
				key_name.clone(),
				crate::dtt::GlobalDef {
					nlevels: 0,
					ty: sig0,
					body: None,
					arity: infos.len(),
					opaque: true,
					dict: true,
				},
			);
		}

		// match the methods to the class
		let mut by_name: HashMap<&str, &Spanned<Binding>> = HashMap::new();
		for mb in bindings {
			let n = mb.item.name.item.as_str();
			if !info.methods.iter().any(|m| m.name == n) {
				return eerr(
					mb.item.name.span,
					format!("`{n}` is not a method of class `{}`", class.item),
				);
			}
			if by_name.insert(n, mb).is_some() {
				return eerr(
					mb.item.name.span,
					format!("method `{n}` is defined twice in this instance"),
				);
			}
		}
		for m in &info.methods {
			if !by_name.contains_key(m.name.as_str()) {
				return eerr(
					span,
					format!(
						"this instance of `{}` is missing the method `{}`",
						class.item, m.name
					),
				);
			}
		}

		// the superclasses: their dictionaries at this instance's type are goals like any other,
		// solved with the rest (so the superclass instances must be declared first)
		let mut super_terms: Vec<T> = Vec::new();
		let saved_span = self.cur_span;
		self.cur_span = Some(span);
		for s in &info.supers {
			let nlevels = self
				.k
				.datas
				.get(&s.class)
				.map(|d| d.nlevels)
				.ok_or_else(|| ElabError::new("the superclass record is missing"))?;
			let lvs: Vec<Level> = (0..nlevels).map(|_| self.fresh_level()).collect();
			let (mt, mv) = self.fresh_meta(&cx);
			let goal_ty: V = Rc::new(Value::Data(s.class.clone(), lvs, arg_vals.clone()));
			self.new_goal(&cx, &mv, &goal_ty);
			super_terms.push(mt);
		}
		self.cur_span = saved_span;

		let mut fields: Vec<Option<T>> = vec![None; info.methods.len()];
		// extern methods first: they become axioms, declared before anything refers to them
		for pass in 0..2 {
			for (j, m) in info.methods.iter().enumerate() {
				let mb = by_name[m.name.as_str()];
				let b = &mb.item;
				if b.value.is_none() != (pass == 0) {
					continue;
				}
				let mut env = Env::new(lv.clone());
				for av in &arg_vals {
					env = env.push(av.clone());
				}
				let expected = self.k.eval(&env, &m.field)?;
				let own_cs: Vec<Spanned<Constraint>> = b
					.constraints
					.iter()
					.filter(|c| !vars.contains(&c.item.type_var.item))
					.cloned()
					.collect();
				let (cxm, own) = self.elab_binders_from(&cx, &own_cs, &mut kinds, &[])?;
				let (sig_inner, _) = self.infer_sort(&cxm, S::T(&b.typ))?;
				let impl_ty_t = pi_chain(&own, sig_inner.clone());
				let impl_ty_v = self.k.eval(&cx.env, &impl_ty_t)?;
				if !self.unify_probe(cx.depth(), &expected, &impl_ty_v) {
					let (se, sa) = (self.show_in(&cx, &expected), self.show_in(&cx, &impl_ty_v));
					return Err(ElabError::new(format!(
						"method `{}` has type `{sa}`, but class `{}` requires `{se}`",
						m.name, class.item
					))
					.at(b.name.span));
				}
				let field = match &b.value {
					None => {
						if !vars.is_empty() || ndicts > 0 {
							return eerr(
								b.name.span,
								"an extern method (`= _`) of an instance with type variables is not supported: an axiom cannot depend on the instance's context",
							);
						}
						let akey = format!("{inst_key}:{}", m.name);
						let saved = std::mem::take(&mut self.k.constraints);
						let saved_seen = std::mem::take(&mut self.k.constraint_seen);
						// an extern method is an axiom: its levels default to 0
						self.mono_levels = true;
						let r = self.finish_def(
							&akey,
							impl_ty_t.clone(),
							None,
							vec![],
							false,
							b.name.span,
						);
						self.mono_levels = false;
						self.k.constraints = saved;
						self.k.constraint_seen = saved_seen;
						r?;
						if self.k.globals[akey.as_str()].nlevels != 0 {
							return eerr(b.name.span, "an extern method must be level-monomorphic");
						}
						Term::global(&akey, vec![])
					}
					Some(e) => {
						let sv = self.k.eval(&cxm.env, &sig_inner)?;
						let bt = self.check(&cxm, S::E(e), &sv)?;
						let bt = self.eta_expand(&cxm, &bt, &sv)?;
						lam_chain(&own, bt)
					}
				};
				fields[j] = Some(field);
			}
		}

		// the dictionary
		let class_t = Term::app(
			Rc::new(Term::Data(ckey.clone(), lv.clone())),
			arg_terms_in.clone(),
		);
		let mut con_args = arg_terms_in;
		con_args.extend(
			fields
				.into_iter()
				.map(|f| f.expect("every method was elaborated")),
		);
		con_args.extend(super_terms);
		let dict = Term::app(Rc::new(Term::Con(ckey.clone(), 0, lv)), con_args);
		self.default_kinds(&kinds)?;
		let has_supers = !info.supers.is_empty();
		self.no_postponed(span).map_err(|e| {
			if has_supers && e.msg.starts_with("no instance of") {
				e.help(format!(
					"`{}` has superclasses: an instance of this type is needed for each of them",
					class.item
				))
			} else {
				e
			}
		})?;
		let sig = pi_chain(&infos, class_t);
		let body = lam_chain(&infos, dict);
		self.cur_inst = None;
		self.finish_def(&inst_key, sig, Some(body), vec![], true, span)?;
		self.instances.entry(ckey).or_default().push(key_name);
		Ok(())
	}

	pub(super) fn new_goal(&mut self, cx: &Ctx, meta: &V, ty: &V) {
		if let Value::Neutral(Head::Meta(id), _) = &**meta {
			self.goals.push(Goal {
				meta: *id,
				ty: ty.clone(),
				cx: cx.clone(),
				span: self.cur_span,
				solved: false,
			});
		}
	}

	fn goal_meta_value(&self, id: usize, depth: usize) -> V {
		Rc::new(Value::Neutral(
			Head::Meta(id),
			(0..depth).map(|l| Elim::App(var(l))).collect(),
		))
	}

	fn class_of(&mut self, ty: &V) -> ER<Option<(Name, Vec<V>)>> {
		let t = self.whnf(ty)?;
		Ok(match &*t {
			Value::Data(n, _, args) if self.classes.contains_key(n) => {
				Some((n.clone(), args.clone()))
			}
			_ => None,
		})
	}

	fn unify_all_ok(&mut self, d: usize, xs: &[V], ys: &[V]) -> bool {
		xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| self.unify_probe(d, x, y))
	}

	/// Solve every goal that can be solved now. With `final_`, a goal that is still open is an
	/// error: its type is ambiguous.
	pub fn solve_goals(&mut self, final_: bool) -> ER<()> {
		self.solving_final = final_;
		let mut needs: Vec<(String, Name)> = Vec::new();
		let mut first_err: Option<ElabError> = None;
		loop {
			let mut progress = false;
			let n = self.goals.len();
			for i in 0..n {
				if self.goals[i].solved {
					continue;
				}
				match self.try_goal(i) {
					Ok(true) => {
						self.goals[i].solved = true;
						progress = true;
					}
					Ok(false) => {}
					Err(e) => {
						if final_ && !e.needs.is_empty() {
							// collect: every missing constraint of this definition at once
							needs.extend(e.needs.clone());
							self.goals[i].solved = true;
							first_err.get_or_insert(e);
						} else {
							return Err(e);
						}
					}
				}
			}
			if !progress {
				break;
			}
		}
		if !needs.is_empty() {
			let mut e = first_err.unwrap();
			e.needs = needs;
			return Err(e);
		}
		if final_ && let Some(g) = self.goals.iter().find(|g| !g.solved).cloned() {
			let shown = match self.class_of(&g.ty)? {
				Some((cn, args)) => self.show_goal(&g.cx, &cn, &args),
				None => self.k.show(g.cx.depth(), &g.ty, &g.cx.names),
			};
			let mut e = ElabError::new(format!(
				"cannot determine which instance of `{shown}` to use: the type is ambiguous"
			))
			.help("add a type annotation");
			e.span = g.span;
			return Err(e);
		}
		Ok(())
	}

	/// a goal as the source would write it: `Sized (List Bool)`
	fn show_goal(&mut self, cx: &Ctx, cname: &Name, args: &[V]) -> String {
		let mut out = short(cname);
		for a in args {
			let t = self.k.show(cx.depth(), a, &cx.names);
			let t = if self.module.is_empty() {
				t
			} else {
				t.replace(&format!("{}:", self.module), "")
			};
			out.push(' ');
			if t.contains(' ') && !t.starts_with('(') {
				out.push_str(&format!("({t})"));
			} else {
				out.push_str(&t);
			}
		}
		out
	}

	fn try_goal(&mut self, i: usize) -> ER<bool> {
		let g = self.goals[i].clone();
		if self.k.metas[g.meta].sol.is_some() {
			return Ok(true);
		}
		let Some((cname, gargs)) = self.class_of(&g.ty)? else {
			return Err(ElabError::new(
				"internal: a goal that is not a class constraint",
			));
		};
		// a type that is still unknown cannot be matched yet
		for a in &gargs {
			let a = self.whnf(a)?;
			if matches!(&*a, Value::Neutral(Head::Meta(_), _)) {
				return Ok(false);
			}
		}
		let d = g.cx.depth();
		let meta_val = self.goal_meta_value(g.meta, d);

		// 1. dictionaries in scope, innermost first (and what they have as superclasses)
		for pos in (0..d).rev() {
			let t = self.whnf(&g.cx.types[pos])?;
			let Value::Data(n2, _, a2) = &*t else {
				continue;
			};
			if *n2 != cname {
				// a superclass of a dictionary in scope: project it out
				if let Some(path) = self.super_path(n2, &cname) {
					let mark = self.mark();
					if self.unify_all_ok(d, &gargs, a2) {
						let v = self.project_supers(&path, a2, var(pos))?;
						self.unify(d, &meta_val, &v)?;
						return Ok(true);
					}
					self.rollback(mark);
				}
				continue;
			}
			let mark = self.mark();
			if self.unify_all_ok(d, &gargs, a2) {
				self.unify(d, &meta_val, &var(pos))?;
				return Ok(true);
			}
			self.rollback(mark);
		}

		// 2. the instance being defined
		if let Some(ci) = self.cur_inst.clone()
			&& ci.class == cname
		{
			let mark = self.mark();
			if self.unify_all_ok(d, &gargs, &ci.args) {
				// the dictionary applied to the instance's variables and dictionaries. It is
				// not in the kernel yet, so its value is built directly (it is opaque anyway)
				let sp = (0..ci.ninst).map(|l| Elim::App(var(l))).collect();
				let v: V = Rc::new(Value::Neutral(Head::Global(ci.key.clone(), vec![]), sp));
				self.unify(d, &meta_val, &v)?;
				return Ok(true);
			}
			self.rollback(mark);
		}

		// 3. global instances, first match wins
		// An instance is chosen by matching, not by unifying: one that would have to
		// solve a metavar of the goal (`Showable (List ?a)` against the `List Char`
		// instance) has to wait until the type is known.
		let mut insts = self.instances.get(&cname).cloned().unwrap_or_default();
		// the most specific instance first: `Showable (List Char)` before `Showable (List a)`
		insts.sort_by_key(|k| std::cmp::Reverse(self.instance_specificity(k)));
		let n0 = self.k.metas.len();
		let ngoals = self.goals.len();
		let mut blocked = false;
		for ikey in insts {
			let mark = self.mark();
			if !self.try_instance(&g, &ikey, &cname, &gargs, &meta_val)? {
				self.rollback(mark);
				self.goals.truncate(ngoals);
				continue;
			}
			if self.trail[mark.0..].iter().any(|m| *m < n0 && *m != g.meta) {
				self.rollback(mark);
				self.goals.truncate(ngoals);
				blocked = true;
				continue;
			}
			if blocked && !self.solving_final {
				// a more specific instance is waiting for the type to be known
				self.rollback(mark);
				self.goals.truncate(ngoals);
				return Ok(false);
			}
			return Ok(true);
		}
		if blocked {
			return Ok(false);
		}

		// no instance: if the type is a variable of the definition being elaborated, it needs
		// the constraint
		let shown = self.show_goal(&g.cx, &cname, &gargs);
		let mut e = ElabError::new(format!("no instance of `{shown}`"));
		e.span = g.span;
		if let [a] = gargs.as_slice() {
			let a = self.whnf(a)?;
			if let Value::Neutral(Head::Var(l), sp) = &*a
				&& sp.is_empty()
				&& !g.cx.names[*l].starts_with('§')
			{
				e.needs = vec![(g.cx.names[*l].clone(), cname.clone())];
				e = e.help(format!(
					"the constraint `({} : {})` is inferred for a definition's own type variable",
					g.cx.names[*l],
					short(&cname)
				));
			}
		}
		Err(e)
	}

	/// the superclass selectors that lead from class `from` to its (direct or indirect)
	/// superclass `to`, the first to apply first
	fn super_path(&self, from: &Name, to: &Name) -> Option<Vec<Name>> {
		for s in &self.classes.get(from)?.supers {
			if s.class == *to {
				return Some(vec![s.selector.clone()]);
			}
			if let Some(mut rest) = self.super_path(&s.class, to) {
				rest.insert(0, s.selector.clone());
				return Some(rest);
			}
		}
		None
	}

	/// the dictionary at the end of a superclass path: `d` is a dictionary of the class the
	/// path starts from, at the types `args` (a superclass is at the same types)
	fn project_supers(&mut self, path: &[Name], args: &[V], d: V) -> ER<V> {
		let mut cur = d;
		for sel in path {
			let nlevels = self
				.k
				.globals
				.get(sel)
				.map(|g| g.nlevels)
				.ok_or_else(|| ElabError::new("internal: a superclass selector is not defined"))?;
			let lvs: Vec<Level> = (0..nlevels).map(|_| self.fresh_level()).collect();
			let head = Rc::new(Term::Global(sel.clone(), lvs.clone()));
			let mut f = self.k.eval(&Env::new(lvs), &head)?;
			for a in args {
				f = self.k.apply(&f, a.clone())?;
			}
			cur = self.k.apply(&f, cur)?;
		}
		Ok(cur)
	}

	/// the name of an alias at the head of an instance's type that stands for something with no
	/// head to select by: `let Pair a : Type = (a * a)` used as `Pair`, a type constructor that
	/// unfolds to a product or a function. Aliases of data types (`String` for `List Char`) are
	/// selected by the data type they unfold to, so they are fine.
	fn alias_head(&self, t: &Spanned<Type>) -> Option<String> {
		let mut cur = &t.item;
		let mut applied = 0;
		while let Type::App(f, _) = cur {
			cur = &f.item;
			applied += 1;
		}
		let Type::Var(n) = cur else {
			return None;
		};
		let Some(GEntry::Def { kname, .. }) = self.lookup(n) else {
			return None;
		};
		let mut body = self.k.globals.get(&kname)?.body.as_ref()?;
		let mut params = 0;
		while let Term::Lam(_, _, b) = &**body {
			body = b;
			params += 1;
		}
		(applied < params && matches!(&**body, Term::Sigma(..) | Term::Pi(..))).then(|| n.clone())
	}

	/// how much structure an instance's head has: the non-variable nodes of its arguments
	fn instance_specificity(&self, ikey: &Name) -> usize {
		fn nodes(t: &Term) -> usize {
			match t {
				Term::Var(_) => 0,
				Term::App(a, b) => nodes(a) + nodes(b),
				_ => 1,
			}
		}
		let Some(def) = self.k.globals.get(ikey) else {
			return 0;
		};
		let mut t = &def.ty;
		while let Term::Pi(_, _, _, b) = &**t {
			t = b;
		}
		let mut n = 0;
		let mut cur = t;
		while let Term::App(f, a) = &**cur {
			n += nodes(a);
			cur = f;
		}
		n
	}

	fn try_instance(
		&mut self,
		g: &Goal,
		ikey: &Name,
		cname: &Name,
		gargs: &[V],
		meta_val: &V,
	) -> ER<bool> {
		let d = g.cx.depth();
		let def = self
			.k
			.globals
			.get(ikey)
			.cloned()
			.ok_or_else(|| ElabError::new("internal: an instance is not in the kernel"))?;
		let lvs: Vec<Level> = (0..def.nlevels).map(|_| self.fresh_level()).collect();
		let mut ty = self.k.eval(&Env::new(lvs.clone()), &def.ty)?;
		let mut t: T = Rc::new(Term::Global(ikey.clone(), lvs));
		let mut subs: Vec<(V, V)> = Vec::new();
		loop {
			let f = self.whnf(&ty)?;
			match &*f {
				Value::Pi(_, dom, cl) => {
					let (mt, mv) = self.fresh_meta(&g.cx);
					if self.class_of(dom)?.is_some() {
						subs.push((mv.clone(), dom.clone()));
					}
					t = Rc::new(Term::App(t, mt));
					ty = self.k.inst(cl, mv)?;
				}
				Value::Data(n, _, a) => {
					if n != cname || !self.unify_all_ok(d, a, gargs) {
						return Ok(false);
					}
					break;
				}
				_ => return Ok(false),
			}
		}
		let val = self.k.eval(&g.cx.env, &t)?;
		self.unify(d, meta_val, &val)?;
		for (mv, dom) in subs {
			self.new_goal(&g.cx, &mv, &dom);
		}
		Ok(true)
	}
}
