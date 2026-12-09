//! Totality for proofs.
//!
//! A definition must terminate when its result is a *proof type* (a family with a
//! constructor whose result repeats an index, the shape of `Refl : Equal A a a`) or when its
//! signature has an erased binder over something that is not a type (`(0 n : Nat) -> ..`).
//! Anything else may loop; type-level evaluation is bounded by fuel anyway.
//!
//! A checked definition is accepted when every self-call passes, at one fixed argument
//! position, a variable that an enclosing `Split`/`Case` bound as a field of a constructor
//! of that same position's variable (a structural subterm). Unsaturated self references and
//! cycles through other checked definitions are rejected: only self-recursion is analysed.

use super::Kernel;
use super::term::{Name, Qty, T, Term};
use std::collections::{HashMap, HashSet};

#[derive(Clone, Copy, PartialEq, Debug)]
enum Origin {
	/// the `i`-th leading lambda of the definition
	Arg(usize),
	/// a field of a constructor of (a subterm of) argument `i`
	Sub(usize),
	Other,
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

fn is_sort_like(t: &Term) -> bool {
	match t {
		Term::Type(_) => true,
		Term::Pi(_, _, _, c) => is_sort_like(c),
		_ => false,
	}
}

/// does variable `v` (counted from the term's own depth) occur in `t`? Forms not tracked here count
/// as an occurrence, which keeps the check strict.
fn mentions_var(t: &Term, v: usize, d: usize) -> bool {
	match t {
		Term::Var(i) => *i == v + d,
		Term::Type(_) | Term::Data(..) | Term::Global(..) => false,
		Term::App(a, b) | Term::Pair(a, b) => mentions_var(a, v, d) || mentions_var(b, v, d),
		Term::Pi(_, _, a, b) | Term::Sigma(_, _, a, b) => {
			mentions_var(a, v, d) || mentions_var(b, v, d + 1)
		}
		_ => true,
	}
}

impl Kernel {
	/// does the family have a constructor whose result repeats an index?
	pub fn is_proof_family(&self, family: &str) -> bool {
		let Some(d) = self.datas.get(family) else {
			return false;
		};
		d.ctors.iter().any(|c| {
			let mut t = &c.ty;
			while let Term::Pi(_, _, _, b) = &**t {
				t = b;
			}
			let (_, args) = spine(t);
			args.iter().enumerate().any(|(i, a)| {
				!d.mask.get(i).copied().unwrap_or(true)
					&& matches!(&***a, Term::Var(_))
					&& args.iter().enumerate().any(|(j, b)| {
						j != i && matches!((&***a, &***b), (Term::Var(x), Term::Var(y)) if x == y)
					})
			})
		})
	}

	/// must `name` be total?
	pub fn must_be_total(&self, name: &str) -> bool {
		let Some(g) = self.globals.get(name) else {
			return false;
		};
		if g.body.is_none() || g.dict {
			return false;
		}
		// the erased binders over values, with the domains that follow them
		let mut erased: Vec<usize> = Vec::new();
		let mut doms: Vec<&T> = Vec::new();
		let mut t = &g.ty;
		let mut depth = 0;
		while let Term::Pi(q, _, dom, cod) = &**t {
			if *q == Qty::Zero && !is_sort_like(dom) {
				erased.push(depth);
			}
			doms.push(dom);
			t = cod;
			depth += 1;
		}
		// An erased value binder makes a function a lemma about that value, which must be total.
		// The exception is an index that only describes a later argument and that the result does
		// not depend on (`loop a : Clock a -> IO Unit`): the argument fixes it and nothing can be
		// proved from the result.
		let lemma_like = |d: usize| {
			mentions_var(t, depth - 1 - d, 0)
				|| !doms
					.iter()
					.enumerate()
					.skip(d + 1)
					.any(|(j, dom)| mentions_var(dom, j - 1 - d, 0))
		};
		if erased.iter().any(|d| lemma_like(*d)) {
			return true;
		}
		let (h, _) = spine(t);
		matches!(&**h, Term::Data(n, _) if self.is_proof_family(n))
	}

	/// check the totality of the given definitions; returns `(name, message)` per failure
	pub fn check_totality(&self, names: &[String]) -> Vec<(String, String)> {
		let checked: Vec<&String> = names.iter().filter(|n| self.must_be_total(n)).collect();
		let set: HashSet<&str> = checked.iter().map(|s| s.as_str()).collect();
		let mut out = Vec::new();
		let mut graph: HashMap<&str, HashSet<String>> = HashMap::new();
		for n in &checked {
			let g = &self.globals[n.as_str()];
			let body = g.body.as_ref().unwrap();
			let mut c = Checker {
				k: self,
				me: n,
				calls: Vec::new(),
				refs: HashSet::new(),
				bad: None,
			};
			let mut origins = Vec::new();
			let mut t = body;
			let mut i = 0;
			while let Term::Lam(_, _, b) = &**t {
				origins.push(Origin::Arg(i));
				i += 1;
				t = b;
			}
			c.walk(t, &mut origins);
			let short = n.rsplit(':').next().unwrap_or(n);
			if let Some(m) = c.bad {
				out.push((
					n.to_string(),
					format!("`{short}` must be total (it is a proof or has an erased binder): {m}"),
				));
			} else if !c.calls.is_empty() {
				let mut ok: Vec<usize> = (0..i).collect();
				for call in &c.calls {
					ok.retain(|p| matches!(call.get(*p), Some(Some(Origin::Sub(q))) if q == p));
				}
				if ok.is_empty() {
					out.push((
						n.to_string(),
						format!("`{short}` must be total, but its recursive calls do not decrease one argument structurally (pass a field bound by a pattern on that argument)"),
					));
				}
			}
			graph.insert(
				n.as_str(),
				c.refs
					.into_iter()
					.filter(|r| r != n.as_str() && set.contains(r.as_str()))
					.collect(),
			);
		}
		for (f, _) in graph.iter() {
			let mut seen: HashSet<&str> = HashSet::new();
			let mut stack: Vec<&str> = graph[f].iter().map(|s| s.as_str()).collect();
			let mut cyclic = false;
			while let Some(g) = stack.pop() {
				if g == *f {
					cyclic = true;
					break;
				}
				if seen.insert(g)
					&& let Some(next) = graph.get(g)
				{
					stack.extend(next.iter().map(|s| s.as_str()));
				}
			}
			if cyclic && !out.iter().any(|(n, _)| n == f) {
				let short = f.rsplit(':').next().unwrap_or(f);
				out.push((f.to_string(), format!("`{short}` must be total, but it is mutually recursive with another proof: only self-recursion is checked")));
			}
		}
		out.sort();
		out
	}
}

struct Checker<'a> {
	k: &'a Kernel,
	me: &'a str,
	/// per self-call, the origin of each argument that is a variable
	calls: Vec<Vec<Option<Origin>>>,
	refs: HashSet<String>,
	bad: Option<String>,
}

impl Checker<'_> {
	fn origin(origins: &[Origin], v: usize) -> Origin {
		origins
			.len()
			.checked_sub(v + 1)
			.map_or(Origin::Other, |i| origins[i])
	}

	fn branches(
		&mut self,
		data: &Name,
		scrut: Origin,
		branches: &[super::term::Branch],
		origins: &mut Vec<Origin>,
	) {
		for b in branches {
			let nf = if data.is_empty() {
				2
			} else {
				self.k
					.datas
					.get(data)
					.and_then(|d| d.ctors.get(b.ctor))
					.map_or(1, |c| c.nfields)
			};
			let sub = match scrut {
				Origin::Arg(p) | Origin::Sub(p) => Origin::Sub(p),
				Origin::Other => Origin::Other,
			};
			let n = origins.len();
			origins.extend(std::iter::repeat_n(sub, nf));
			self.walk(&b.body, origins);
			origins.truncate(n);
		}
	}

	fn walk(&mut self, t: &T, origins: &mut Vec<Origin>) {
		match &**t {
			Term::App(..) => {
				let (h, args) = spine(t);
				if let Term::Global(n, _) = &**h {
					self.refs.insert(n.to_string());
					if &**n == self.me {
						self.calls.push(
							args.iter()
								.map(|a| {
									if let Term::Var(v) = &***a {
										Some(Self::origin(origins, *v))
									} else {
										None
									}
								})
								.collect(),
						);
					}
				} else {
					self.walk(h, origins);
				}
				for a in args {
					self.walk(a, origins);
				}
			}
			Term::Global(n, _) => {
				self.refs.insert(n.to_string());
				if &**n == self.me {
					self.calls.push(Vec::new());
				}
			}
			Term::Lam(_, _, b) => {
				origins.push(Origin::Other);
				self.walk(b, origins);
				origins.pop();
			}
			Term::Pair(a, b) => {
				self.walk(a, origins);
				self.walk(b, origins);
			}
			Term::Fst(a) | Term::Snd(a) => self.walk(a, origins),
			Term::Let(_, _, v, b) => {
				self.walk(v, origins);
				let o = if let Term::Var(i) = &**v {
					Self::origin(origins, *i)
				} else {
					Origin::Other
				};
				origins.push(o);
				self.walk(b, origins);
				origins.pop();
			}
			Term::Using(e, _) => self.walk(e, origins),
			Term::Case {
				data,
				scrut,
				branches,
				..
			} => {
				self.walk(scrut, origins);
				let o = if let Term::Var(v) = &**scrut {
					Self::origin(origins, *v)
				} else {
					Origin::Other
				};
				self.branches(data, o, branches, origins);
			}
			Term::Split {
				data,
				var,
				branches,
			} => {
				let o = Self::origin(origins, *var);
				self.branches(data, o, branches, origins);
			}
			// types, literals, constructors, variables: nothing to call
			Term::Meta(_) => self.bad = Some("unsolved metavariable".into()),
			_ => {}
		}
	}
}
