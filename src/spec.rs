//! instance resolution and monomorphization

use std::collections::{HashMap, VecDeque};

use crate::diag::Diagnostic;
use crate::ir::*;
use crate::lang::Lang;
use crate::parser::Span;
use crate::types::{Ty, TypeInfo, default_vars, has_vars};

// polymorphic recursion is bad
const MAX_INSTANCES: usize = 20000;

struct Job {
	name: Name,
	ty: Ty,
	mangled: Name,
}

#[allow(unused)]
struct Spec<'a> {
	funcs: HashMap<&'a str, &'a Function>,
	externs: HashMap<&'a str, &'a Extern>,
	ti: &'a TypeInfo,
	lang: &'a Lang,
	instances: HashMap<(Name, String), Name>,
	queue: VecDeque<Job>,
	out_funcs: Vec<Function>,
	out_externs: Vec<Extern>,
	errors: Vec<Diagnostic>,
	counter: usize,
	span: Span,
	/// concrete types of the locals in scope while an instance body is rewritten
	var_tys: HashMap<Name, Ty>,
}

pub fn specialize(
	prog: &IrProgram,
	ti: &TypeInfo,
	lang: &Lang,
	entry: &str,
) -> Result<IrProgram, Vec<Diagnostic>> {
	let mut sp = Spec {
		funcs: prog
			.functions
			.iter()
			.map(|f| (f.name.as_str(), f))
			.collect(),
		externs: prog.externs.iter().map(|e| (e.name.as_str(), e)).collect(),
		ti,
		lang,
		instances: HashMap::new(),
		queue: VecDeque::new(),
		out_funcs: Vec::new(),
		out_externs: Vec::new(),
		errors: Vec::new(),
		counter: 0,
		span: Span::synthetic(0),
		var_tys: HashMap::new(),
	};
	let Some(f) = sp.funcs.get(entry).copied() else {
		return Err(vec![Diagnostic::error(
			format!("entry point `{}` not found", entry),
			None,
		)]);
	};
	sp.span = f.span;
	sp.request(entry, &f.ret.clone());
	while let Some(job) = sp.queue.pop_front() {
		sp.process(job);
	}
	if sp.errors.is_empty() {
		Ok(IrProgram {
			functions: sp.out_funcs,
			externs: sp.out_externs,
		})
	} else {
		Err(sp.errors)
	}
}

impl<'a> Spec<'a> {
	fn err(&mut self, msg: impl Into<String>) {
		let sp = self.span;
		self.errors.push(Diagnostic::error(msg, Some(sp)));
	}

	fn concrete(&self, t: &Ty, tsub: &HashMap<u32, Ty>) -> Ty {
		self.ti
			.norm(&default_vars(&self.ti.norm(&subst_ty(t, tsub))))
	}

	fn request(&mut self, name: &str, ty: &Ty) -> Name {
		// indices are erased from layouts, so `vmap` at `Vec 3` and at an unknown length is
		// one instance, not two
		let ty = Self::erase_indices(&self.ti.norm(&default_vars(ty)));
		let generic = match (self.funcs.get(name), self.externs.get(name)) {
			(Some(f), _) => has_vars(&f.ty) || f.params.iter().any(|(_, t)| has_vars(t)),
			(_, Some(e)) => has_vars(&e.ty),
			_ => false,
		};
		let key = (
			name.to_string(),
			if generic {
				display_ty(&ty)
			} else {
				String::new()
			},
		);
		if let Some(m) = self.instances.get(&key) {
			return m.clone();
		}
		if self.instances.len() > MAX_INSTANCES {
			self.err(format!(
				"more than {} function instances were generated: a polymorphic function probably calls itself at ever larger types",
				MAX_INSTANCES
			));
			return name.to_string();
		}
		let mangled = if generic {
			self.counter += 1;
			format!("{}${}", name, self.counter)
		} else {
			name.to_string()
		};
		self.instances.insert(key, mangled.clone());
		self.queue.push_back(Job {
			name: name.to_string(),
			ty,
			mangled: mangled.clone(),
		});
		mangled
	}

	/// Replace every type-level number argument by `Unit` (what `lower.rs` does to layouts).
	fn erase_indices(t: &Ty) -> Ty {
		match t {
			Ty::Fn(a, b) => Ty::Fn(
				Box::new(Self::erase_indices(a)),
				Box::new(Self::erase_indices(b)),
			),
			Ty::Product(a, b) => Ty::Product(
				Box::new(Self::erase_indices(a)),
				Box::new(Self::erase_indices(b)),
			),
			Ty::Sum(a, b) => Ty::Sum(
				Box::new(Self::erase_indices(a)),
				Box::new(Self::erase_indices(b)),
			),
			Ty::App(f, a) => {
				let f = Self::erase_indices(f);
				let a = if crate::types::is_index_ty(a) {
					Ty::Unit
				} else {
					Self::erase_indices(a)
				};
				Ty::App(Box::new(f), Box::new(a))
			}
			other => other.clone(),
		}
	}

	fn process(&mut self, job: Job) {
		if let Some(f) = self.funcs.get(job.name.as_str()).copied() {
			self.span = f.span;
			self.process_func(f, &job);
			return;
		}
		let Some(e) = self.externs.get(job.name.as_str()).copied() else {
			return;
		};
		self.span = e.span;
		if e.intrinsic.is_none() {
			self.err(format!(
					"`{}` is declared as an extern (`= _`) but the lang manifest does not say which intrinsic implements it",
					e.name
				));
		}
		self.out_externs.push(Extern {
			name: job.mangled,
			arity: e.arity,
			ty: job.ty,
			intrinsic: e.intrinsic,
			span: e.span,
		});
	}

	fn process_func(&mut self, f: &Function, job: &Job) {
		let generic = self.ti.norm(&fn_chain(&f.params, &f.ret));
		let mut tsub = HashMap::new();
		match_ty(&generic, &job.ty, &mut tsub);
		let params: Vec<(Name, Ty)> = f
			.params
			.iter()
			.map(|(n, t)| (n.clone(), self.concrete(t, &tsub)))
			.collect();
		let ret = self.concrete(&f.ret, &tsub);
		self.var_tys = params.iter().cloned().collect();
		let body = self.expr(&f.body, &tsub);
		self.out_funcs.push(Function {
			name: job.mangled.clone(),
			ty: fn_chain(&params, &ret),
			params,
			ret,
			body,
			span: f.span,
		});
	}

	fn atom(&mut self, a: &Atom, tsub: &HashMap<u32, Ty>) -> Atom {
		match a {
			Atom::Var(_) | Atom::Lit(_) | Atom::Unit => a.clone(),
			Atom::Global(n, t) => {
				let t = self.concrete(t, tsub);
				Atom::Global(self.request(n, &t), t)
			}
		}
	}

	fn value(&mut self, v: &Value, tsub: &HashMap<u32, Ty>) -> Value {
		match v {
			Value::Atom(a) => Value::Atom(self.atom(a, tsub)),
			Value::App(f, a) => Value::App(self.atom(f, tsub), self.atom(a, tsub)),
			Value::Pair(a, b) => Value::Pair(self.atom(a, tsub), self.atom(b, tsub)),
			Value::Ctor(t, p) => Value::Ctor(t.clone(), p.as_ref().map(|a| self.atom(a, tsub))),
			Value::Proj(a, s) => Value::Proj(self.atom(a, tsub), *s),
			Value::Unwrap(a) => Value::Unwrap(self.atom(a, tsub)),
			Value::Str(s) => Value::Str(s.clone()),
			Value::Fail(m) => Value::Fail(m.clone()),
			Value::Lambda(p, t, body) => {
				let t = self.concrete(t, tsub);
				let old = self.var_tys.insert(p.clone(), t.clone());
				let body = Box::new(self.expr(body, tsub));
				self.restore_var(p, old);
				Value::Lambda(p.clone(), t, body)
			}
		}
	}

	fn expr(&mut self, e: &Expr, tsub: &HashMap<u32, Ty>) -> Expr {
		match e {
			Expr::Let(x, t, v, rest) => {
				let ty = self.concrete(t, tsub);
				let nv = self.value(v, tsub);
				let old = self.var_tys.insert(x.clone(), ty.clone());
				let rest = Box::new(self.expr(rest, tsub));
				self.restore_var(x, old);
				Expr::Let(x.clone(), ty, nv, rest)
			}
			Expr::Halt(a) => Expr::Halt(self.atom(a, tsub)),
			Expr::Case(a, arms) => {
				// an arm whose constructor cannot produce the scrutinee's (now concrete)
				// type is dropped here; a GADT match is written once but instantiated at
				// several types, and the arms for the other types do not typecheck
				let scrut_ty = match a {
					Atom::Var(v) => self.var_tys.get(v).cloned(),
					_ => None,
				};
				let live: Vec<&Arm> = match &scrut_ty {
					Some(st) => arms
						.iter()
						.filter(|arm| self.arm_possible(st, &arm.pat))
						.collect(),
					None => arms.iter().collect(),
				};
				// every arm impossible: keep them all rather than produce an empty case
				let live = if live.is_empty() {
					arms.iter().collect()
				} else {
					live
				};
				Expr::Case(
					self.atom(a, tsub),
					live.into_iter()
						.map(|arm| Arm {
							pat: arm.pat.clone(),
							body: self.expr(&arm.body, tsub),
						})
						.collect(),
				)
			}
		}
	}

	fn restore_var(&mut self, x: &str, old: Option<Ty>) {
		match old {
			Some(t) => {
				self.var_tys.insert(x.to_string(), t);
			}
			None => {
				self.var_tys.remove(x);
			}
		}
	}

	/// Can a value of type `scrut` have been built by constructor `pat`? Only claims
	/// "no" when a constructor's result argument and the scrutinee's are both ground and
	/// different (`Expr Bool` against `Expr Int`).
	fn arm_possible(&self, scrut: &Ty, pat: &CasePat) -> bool {
		let CasePat::Ctor(canon) = pat else {
			return true;
		};
		let Some(cty) = self.ti.ctor_ty.get(canon) else {
			return true;
		};
		let res = match cty {
			Ty::Fn(_, r) => &**r,
			r => r,
		};
		let st = self.ti.norm(scrut);

		// VERY IMPORTANT otherwise gadts can generate bad MIR
		// fuck that bug
		// like seriously i spent like 2 days finding this
		let res = &self.ti.norm(res);
		// seriously, fuck that
		let (rh, rargs) = crate::types::spine(res);
		let (sh, sargs) = crate::types::spine(&st);
		if rh != sh || rargs.len() != sargs.len() {
			return true;
		}
		!rargs
			.iter()
			.zip(sargs.iter())
			.any(|(r, a)| Self::ground_apart(r, a))
	}

	fn ground_apart(a: &Ty, b: &Ty) -> bool {
		fn simple(t: &Ty) -> bool {
			match t {
				Ty::Unit | Ty::Int | Ty::Float | Ty::Char | Ty::Named(_) | Ty::Lit(_) => true,
				Ty::Fn(a, b) | Ty::Product(a, b) | Ty::Sum(a, b) => simple(a) && simple(b),
				Ty::App(f, a) => !crate::types::is_arith(t) && simple(f) && simple(a),
				_ => false,
			}
		}
		// type-level numbers are erased indices: an instance's index is not reliable here
		// (a recursive call's index is unknown and defaults), so never prune on one
		if crate::types::is_index_ty(a) || crate::types::is_index_ty(b) {
			return false;
		}
		simple(a) && simple(b) && display_ty(a) != display_ty(b)
	}
}
