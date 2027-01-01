//! Operations on kernel terms that the elaborator needs: shifting, substitution, mapping
//! over universe levels, and a structural traversal they share.

use crate::dtt::level::Level;
use crate::dtt::term::{Branch, Name, T, Term};
use std::rc::Rc;

/// number of fields of a constructor: how many binders a branch body sits under
pub type Arity<'a> = &'a dyn Fn(&Name, usize) -> usize;

/// Rebuild `t` with `f` applied to each child (with the binder depth at that child).
pub fn map_children(t: &T, depth: usize, fc: Arity, f: &mut dyn FnMut(&T, usize) -> T) -> T {
	let n = |x: Term| Rc::new(x);
	match &**t {
		Term::Var(_)
		| Term::Global(..)
		| Term::Type(_)
		| Term::Lit(_)
		| Term::Data(..)
		| Term::Con(..)
		| Term::Prim(_)
		| Term::Meta(_)
		| Term::Stuck(_) => t.clone(),
		Term::Pi(q, x, a, b) => n(Term::Pi(*q, x.clone(), f(a, depth), f(b, depth + 1))),
		Term::Sigma(q, x, a, b) => n(Term::Sigma(*q, x.clone(), f(a, depth), f(b, depth + 1))),
		Term::Lam(q, x, b) => n(Term::Lam(*q, x.clone(), f(b, depth + 1))),
		Term::App(a, b) => n(Term::App(f(a, depth), f(b, depth))),
		Term::Pair(a, b) => n(Term::Pair(f(a, depth), f(b, depth))),
		Term::Fst(a) => n(Term::Fst(f(a, depth))),
		Term::Snd(a) => n(Term::Snd(f(a, depth))),
		Term::Let(x, a, v, b) => n(Term::Let(
			x.clone(),
			f(a, depth),
			f(v, depth),
			f(b, depth + 1),
		)),
		Term::Using(e, hs) => n(Term::Using(
			f(e, depth),
			hs.iter().map(|h| f(h, depth)).collect(),
		)),
		Term::Case {
			data,
			scrut,
			motive,
			branches,
		} => n(Term::Case {
			data: data.clone(),
			scrut: f(scrut, depth),
			motive: f(motive, depth),
			branches: branches
				.iter()
				.map(|b| Branch {
					ctor: b.ctor,
					body: f(&b.body, depth + fc(data, b.ctor)),
				})
				.collect(),
		}),
		Term::Split {
			data,
			var,
			branches,
		} => n(Term::Split {
			data: data.clone(),
			var: *var,
			branches: branches
				.iter()
				.map(|b| Branch {
					ctor: b.ctor,
					body: f(&b.body, depth + fc(data, b.ctor)),
				})
				.collect(),
		}),
	}
}

/// shift the free variables of `t` (those at or above `cutoff`) by `d`
pub fn shift(t: &T, d: usize, cutoff: usize, fc: Arity) -> T {
	if d == 0 {
		return t.clone();
	}
	match &**t {
		Term::Var(i) if *i >= cutoff => Term::var(i + d),
		Term::Split {
			data,
			var,
			branches,
		} => {
			let var = if *var >= cutoff { var + d } else { *var };
			Rc::new(Term::Split {
				data: data.clone(),
				var,
				branches: branches
					.iter()
					.map(|b| Branch {
						ctor: b.ctor,
						body: shift(&b.body, d, cutoff + fc(data, b.ctor), fc),
					})
					.collect(),
			})
		}
		_ => map_children(t, cutoff, fc, &mut |c, depth| shift(c, d, depth, fc)),
	}
}

/// Replace variable `j` (counted from the outside of `t`) by `r` and lower the variables
/// above it by one: the body of a binder applied to `r`. `r` lives in the context of `t`
/// without the binder.
pub fn subst(t: &T, j: usize, r: &T, fc: Arity) -> T {
	go(t, j, r, 0, fc)
}

fn go(t: &T, j: usize, r: &T, depth: usize, fc: Arity) -> T {
	match &**t {
		Term::Var(i) => {
			if *i < depth + j {
				t.clone()
			} else if *i == depth + j {
				shift(r, depth, 0, fc)
			} else {
				Term::var(i - 1)
			}
		}
		Term::Split {
			data,
			var,
			branches,
		} => {
			// the scrutinee variable must stay a variable
			let new_var = if *var < depth + j {
				*var
			} else if *var == depth + j {
				match &*shift(r, depth, 0, fc) {
					Term::Var(v) => *v,
					_ => *var,
				}
			} else {
				var - 1
			};
			Rc::new(Term::Split {
				data: data.clone(),
				var: new_var,
				branches: branches
					.iter()
					.map(|b| Branch {
						ctor: b.ctor,
						body: go(&b.body, j, r, depth + fc(data, b.ctor), fc),
					})
					.collect(),
			})
		}
		_ => map_children(t, depth, fc, &mut |c, d| go(c, j, r, d, fc)),
	}
}

/// apply `f` to every universe level in the term
pub fn map_levels(t: &T, fc: Arity, f: &mut dyn FnMut(&Level) -> Level) -> T {
	fn go(t: &T, fc: Arity, f: &mut dyn FnMut(&Level) -> Level) -> T {
		match &**t {
			Term::Type(l) => Rc::new(Term::Type(f(l))),
			Term::Global(n, lv) => {
				Rc::new(Term::Global(n.clone(), lv.iter().map(&mut *f).collect()))
			}
			Term::Data(n, lv) => Rc::new(Term::Data(n.clone(), lv.iter().map(&mut *f).collect())),
			Term::Con(n, i, lv) => {
				Rc::new(Term::Con(n.clone(), *i, lv.iter().map(&mut *f).collect()))
			}
			_ => {
				let mut inner = |c: &T, _d: usize| go(c, fc, f);
				map_children(t, 0, fc, &mut inner)
			}
		}
	}
	go(t, fc, f)
}

/// every universe level mentioned in the term
pub fn levels_of(t: &T, fc: Arity) -> Vec<Level> {
	let mut out = Vec::new();
	for_each_level(t, &mut |l| out.push(l.clone()));
	let _ = fc;
	out
}

/// call `f` on every universe level in the term, without rebuilding the term
pub fn for_each_level(t: &T, f: &mut dyn FnMut(&Level)) {
	match &**t {
		Term::Type(l) => f(l),
		Term::Global(_, lv) | Term::Data(_, lv) | Term::Con(_, _, lv) => {
			for l in lv {
				f(l);
			}
		}
		Term::Var(_) | Term::Lit(_) | Term::Prim(_) | Term::Meta(_) | Term::Stuck(_) => {}
		Term::Pi(_, _, a, b) | Term::Sigma(_, _, a, b) | Term::App(a, b) | Term::Pair(a, b) => {
			for_each_level(a, f);
			for_each_level(b, f);
		}
		Term::Lam(_, _, b) | Term::Fst(b) | Term::Snd(b) => for_each_level(b, f),
		Term::Let(_, a, v, b) => {
			for_each_level(a, f);
			for_each_level(v, f);
			for_each_level(b, f);
		}
		Term::Using(e, hs) => {
			for_each_level(e, f);
			for q in hs {
				for_each_level(q, f);
			}
		}
		Term::Case {
			scrut,
			motive,
			branches,
			..
		} => {
			for_each_level(scrut, f);
			for_each_level(motive, f);
			for b in branches {
				for_each_level(&b.body, f);
			}
		}
		Term::Split { branches, .. } => {
			for b in branches {
				for_each_level(&b.body, f);
			}
		}
	}
}
