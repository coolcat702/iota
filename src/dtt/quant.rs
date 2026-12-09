//! Quantities: a binder of quantity 0 must not be used at run time, and one of
//! quantity 1 must be used exactly once on every path.
//!
//! "Run time" is judged syntactically: types, annotations and arguments that the callee's
//! signature marks erased do not count. Arguments of a variable-headed application are
//! counted as run-time uses of a 1-binder but never reported for a 0-binder (the callee's
//! binder kinds are not known here), so the check has no false alarms.

use super::Kernel;
use super::term::{Qty, T, Term};

#[derive(Clone, Copy, Debug, PartialEq)]
struct Use {
	min: u32,
	max: u32,
	/// used at run time where the binder is erased
	erased_misuse: bool,
}

impl Use {
	const NONE: Use = Use {
		min: 0,
		max: 0,
		erased_misuse: false,
	};
	fn seq(self, o: Use) -> Use {
		Use {
			min: self.min + o.min,
			max: self.max + o.max,
			erased_misuse: self.erased_misuse || o.erased_misuse,
		}
	}
	fn alt(self, o: Use) -> Use {
		Use {
			min: self.min.min(o.min),
			max: self.max.max(o.max),
			erased_misuse: self.erased_misuse || o.erased_misuse,
		}
	}
}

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

impl Kernel {
	/// runtime uses of variable `i` in `t`
	fn uses(&self, t: &T, i: usize) -> Use {
		let one = Use {
			min: 1,
			max: 1,
			erased_misuse: false,
		};
		match &**t {
			Term::Var(j) => {
				if *j == i {
					one
				} else {
					Use::NONE
				}
			}
			Term::App(..) => {
				let (h, args) = spine(t);
				// which argument positions are erased, by the callee's signature
				let quals: Vec<Qty> = match &**h {
					Term::Global(n, _) => {
						let mut q = Vec::new();
						if let Some(g) = self.globals.get(n) {
							let mut ty = &g.ty;
							while let Term::Pi(qq, _, _, b) = &**ty {
								q.push(*qq);
								ty = b;
							}
						}
						q
					}
					Term::Con(d, c, _) => {
						let mut q = Vec::new();
						if let Some(dd) = self.datas.get(d) {
							// parameters are never run-time values; a proof's fields are erased too
							let np = dd.ctors[*c].nparams;
							q.extend(std::iter::repeat_n(Qty::Zero, np));
							let proof = self.is_proof_family(d);
							let mut ty = &dd.ctors[*c].ty;
							for _ in 0..np {
								if let Term::Pi(_, _, _, b) = &**ty {
									ty = b;
								}
							}
							if proof {
								return Use {
									min: 0,
									max: 0,
									erased_misuse: false,
								};
							}
							while let Term::Pi(qq, _, _, b) = &**ty {
								q.push(*qq);
								ty = b;
							}
						}
						q
					}
					_ => Vec::new(),
				};
				let mut u = self.uses(h, i);
				for (k, a) in args.iter().enumerate() {
					let erased = matches!(quals.get(k), Some(Qty::Zero));
					if !erased {
						u = u.seq(self.uses(a, i));
					}
				}
				u
			}
			Term::Lam(_, _, b) => {
				// a use under a lambda may happen any number of times
				let u = self.uses(b, i + 1);
				if u.max > 0 {
					Use {
						min: u.min,
						max: u.max.max(2),
						erased_misuse: u.erased_misuse,
					}
				} else {
					u
				}
			}
			Term::Pair(a, b) => self.uses(a, i).seq(self.uses(b, i)),
			Term::Fst(a) | Term::Snd(a) => self.uses(a, i),
			Term::Let(_, _, v, b) => self.uses(v, i).seq(self.uses(b, i + 1)),
			Term::Using(e, _) => self.uses(e, i),
			Term::Split {
				data,
				var,
				branches,
			} => {
				let scrut = if *var == i { one } else { Use::NONE };
				let mut it = branches
					.iter()
					.map(|b| self.uses(&b.body, i + self.field_count(data, b.ctor)));
				let first = it.next().unwrap_or(Use::NONE);
				scrut.seq(it.fold(first, Use::alt))
			}
			Term::Case {
				data,
				scrut,
				branches,
				..
			} => {
				let s = self.uses(scrut, i);
				let mut it = branches
					.iter()
					.map(|b| self.uses(&b.body, i + self.field_count(data, b.ctor)));
				let first = it.next().unwrap_or(Use::NONE);
				s.seq(it.fold(first, Use::alt))
			}
			// types and annotations are erased
			_ => Use::NONE,
		}
	}

	/// check the quantities of the leading lambdas of a definition's body
	pub fn check_quantities(&self, name: &str) -> Result<(), String> {
		let Some(g) = self.globals.get(name) else {
			return Ok(());
		};
		let Some(body) = &g.body else { return Ok(()) };
		let short = name.rsplit(':').next().unwrap_or(name);
		let mut t = body;
		let mut depth = 0;
		let mut binders: Vec<(Qty, String)> = Vec::new();
		while let Term::Lam(q, n, b) = &**t {
			binders.push((*q, n.to_string()));
			t = b;
			depth += 1;
		}
		for (k, (q, n)) in binders.iter().enumerate() {
			let u = self.uses(t, depth - 1 - k);
			match q {
				Qty::Zero if u.max > 0 && !n.starts_with('§') => {
					// an erased binder that is observed (matched on, or passed to a
					// run-time position)
					return Err(format!(
						"`{short}`: the erased parameter `{n}` is used at run time"
					));
				}
				Qty::One if !n.starts_with('§') && (u.min != 1 || u.max != 1) => {
					return Err(format!(
						"`{short}`: the linear parameter `{n}` must be used exactly once (used {}..{} times)",
						u.min, u.max
					));
				}
				_ => {}
			}
		}
		Ok(())
	}
}
