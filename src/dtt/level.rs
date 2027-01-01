//! Universe levels: `max(c, u_i + k_i, ?m_j + k_j)` with level parameters and inference
//! variables. Comparison is by normal form, constraints are solved to the least solution.

use std::collections::{BTreeMap, HashMap};
use std::fmt;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum LVar {
	/// a level parameter of the definition being checked
	Param(u32),
	/// an inference variable
	Meta(u32),
}

/// `max(c, v1 + k1, v2 + k2, ...)`
#[derive(Clone, PartialEq, Eq, Debug, Default, Hash)]
pub struct Level {
	pub c: u32,
	pub vars: BTreeMap<LVar, u32>,
	/// the largest offset in `vars`, cached so `leq_rigid` does not scan `vars`
	pub maxk: u32,
}

impl Level {
	pub fn from_parts(c: u32, vars: BTreeMap<LVar, u32>) -> Level {
		let maxk = vars.values().copied().max().unwrap_or(0);
		Level { c, vars, maxk }
	}

	pub fn zero() -> Level {
		Level::default()
	}

	pub fn konst(c: u32) -> Level {
		Level {
			c,
			vars: BTreeMap::new(),
			maxk: 0,
		}
	}

	pub fn var(v: LVar) -> Level {
		Level {
			c: 0,
			vars: BTreeMap::from([(v, 0)]),
			maxk: 0,
		}
	}

	pub fn param(i: u32) -> Level {
		Level::var(LVar::Param(i))
	}

	pub fn meta(i: u32) -> Level {
		Level::var(LVar::Meta(i))
	}

	/// `self + k`
	pub fn add(&self, k: u32) -> Level {
		Level {
			c: self.c.saturating_add(k),
			vars: self
				.vars
				.iter()
				.map(|(v, j)| (*v, j.saturating_add(k)))
				.collect(),
			maxk: if self.vars.is_empty() {
				0
			} else {
				self.maxk.saturating_add(k)
			},
		}
	}

	pub fn succ(&self) -> Level {
		self.add(1)
	}

	pub fn max(&self, o: &Level) -> Level {
		let mut l = self.clone();
		l.max_assign(o);
		l
	}

	/// `self = max(self, o)`, without copying `self`
	pub fn max_assign(&mut self, o: &Level) {
		self.c = self.c.max(o.c);
		self.maxk = self.maxk.max(o.maxk);
		for (v, k) in &o.vars {
			let e = self.vars.entry(*v).or_insert(*k);
			*e = (*e).max(*k);
		}
	}

	pub fn has_meta(&self) -> bool {
		self.vars.keys().any(|v| matches!(v, LVar::Meta(_)))
	}

	/// replace `Param(i)` by `args[i]`
	pub fn subst_params(&self, args: &[Level]) -> Level {
		let mut out = Level::konst(self.c);
		for (v, k) in &self.vars {
			let part = match v {
				LVar::Param(i) if (*i as usize) < args.len() => args[*i as usize].add(*k),
				_ => Level::var(*v).add(*k),
			};
			out.max_assign(&part);
		}
		out
	}

	/// replace solved inference variables by their solutions
	pub fn subst_metas(&self, sol: &HashMap<u32, Level>) -> Level {
		let mut out = Level::konst(self.c);
		for (v, k) in &self.vars {
			let part = match v {
				LVar::Meta(m) => sol.get(m).cloned().unwrap_or_default().add(*k),
				_ => Level::var(*v).add(*k),
			};
			out.max_assign(&part);
		}
		out
	}

	/// `self <= o` for levels without inference variables (parameters are rigid)
	pub fn leq_rigid(&self, o: &Level) -> bool {
		if self.c > 0 && !(self.c <= o.c || o.maxk >= self.c) {
			return false;
		}
		self.vars
			.iter()
			.all(|(v, k)| o.vars.get(v).is_some_and(|k2| k2 >= k))
	}

	/// the single-variable (or constant) pieces of the join
	fn components(&self) -> Vec<Level> {
		let mut out = Vec::new();
		if self.c > 0 || self.vars.is_empty() {
			out.push(Level::konst(self.c));
		}
		for (v, k) in &self.vars {
			out.push(Level::var(*v).add(*k));
		}
		out
	}
}

impl fmt::Display for LVar {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		match self {
			LVar::Param(i) => write!(f, "u{i}"),
			LVar::Meta(i) => write!(f, "?{i}"),
		}
	}
}

impl fmt::Display for Level {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		let mut parts: Vec<String> = Vec::new();
		if self.c > 0 || self.vars.is_empty() {
			parts.push(self.c.to_string());
		}
		for (v, k) in &self.vars {
			parts.push(if *k == 0 {
				v.to_string()
			} else {
				format!("{v}+{k}")
			});
		}
		if parts.len() == 1 {
			write!(f, "{}", parts[0])
		} else {
			write!(f, "max({})", parts.join(", "))
		}
	}
}

/// `lhs <= rhs`
#[derive(Clone, Debug)]
pub struct LevelConstraint {
	pub lhs: Level,
	pub rhs: Level,
	pub why: String,
}

/// Least solution of the constraints: every inference variable gets the smallest level the
/// constraints force (0 when nothing does, so an upper bound on an unconstrained variable is
/// satisfied by choosing 0). A constraint raises *the variable named on its right*; when the
/// right is a join, one of its variables is raised. Variables stay unsubstituted in the
/// constraints themselves.
pub fn solve(cs: &[LevelConstraint]) -> Result<HashMap<u32, Level>, String> {
	let mut sol: HashMap<u32, Level> = HashMap::new();
	for _round in 0..10_000 {
		let mut changed = false;
		for c in cs {
			let lhs = c.lhs.subst_metas(&sol);
			let rhs = c.rhs.subst_metas(&sol);
			if lhs.leq_rigid(&rhs) {
				continue;
			}
			// raise a variable on the right
			let target = c.rhs.vars.iter().find_map(|(v, k)| match v {
				LVar::Meta(m) => Some((*m, *k)),
				_ => None,
			});
			let Some((m, k)) = target else {
				return Err(format!(
					"universe level {} is not below {} ({})",
					c.lhs, c.rhs, c.why
				));
			};
			let need = need_for(&lhs, &rhs, k);
			let old = sol.get(&m).cloned().unwrap_or_default();
			let new = old.max(&need);
			if new != old {
				sol.insert(m, new);
				changed = true;
			}
		}
		if !changed {
			return Ok(sol);
		}
	}
	Err("universe levels do not converge: a level would have to be larger than itself".to_string())
}

impl Level {
	/// replace the inference variables that have a solution; others stay variables
	pub fn subst_solved(&self, sol: &HashMap<u32, Level>) -> Level {
		self.subst_solved_except(sol, None)
	}

	/// `subst_solved`, leaving the variable `skip` alone even if it has a solution
	pub fn subst_solved_except(&self, sol: &HashMap<u32, Level>, skip: Option<u32>) -> Level {
		let mut c = self.c;
		let mut vars: BTreeMap<LVar, u32> = BTreeMap::new();
		for (v, k) in &self.vars {
			if let LVar::Meta(m) = v {
				if Some(*m) != skip {
					if let Some(s) = sol.get(m) {
						c = c.max(s.c.saturating_add(*k));
						for (sv, sk) in &s.vars {
							let nk = sk.saturating_add(*k);
							let e = vars.entry(*sv).or_insert(nk);
							if nk > *e {
								*e = nk;
							}
						}
						continue;
					}
				}
			}
			let e = vars.entry(*v).or_insert(*k);
			if *k > *e {
				*e = *k;
			}
		}
		Level::from_parts(c, vars)
	}

	/// is there an inference variable with a solution to substitute
	fn has_solved(&self, sol: &HashMap<u32, Level>) -> bool {
		self.vars
			.keys()
			.any(|v| matches!(v, LVar::Meta(m) if sol.contains_key(m)))
	}

	pub fn metas(&self) -> Vec<u32> {
		self.vars
			.keys()
			.filter_map(|v| {
				if let LVar::Meta(m) = v {
					Some(*m)
				} else {
					None
				}
			})
			.collect()
	}
}

impl Level {
	/// one pass of `subst_solved(sol)` then `subst_metas(params)`, without building the
	/// intermediate level (the intermediate can be very large)
	pub fn apply_final(&self, sol: &HashMap<u32, Level>, params: &HashMap<u32, Level>) -> Level {
		let mut c = self.c;
		let mut vars: BTreeMap<LVar, u32> = BTreeMap::new();
		let put = |out: &mut BTreeMap<LVar, u32>, v: LVar, k: u32| {
			let e = out.entry(v).or_insert(k);
			if k > *e {
				*e = k;
			}
		};
		for (v, k) in &self.vars {
			match v {
				LVar::Param(_) => put(&mut vars, *v, *k),
				LVar::Meta(m) => {
					if let Some(s) = sol.get(m) {
						c = c.max(s.c.saturating_add(*k));
						for (sv, sk) in &s.vars {
							let nk = sk.saturating_add(*k);
							match sv {
								LVar::Param(_) => put(&mut vars, *sv, nk),
								LVar::Meta(mm) => match params.get(mm) {
									Some(p) => {
										c = c.max(p.c.saturating_add(nk));
										for (pv, pk) in &p.vars {
											put(&mut vars, *pv, pk.saturating_add(nk));
										}
									}
									None => c = c.max(nk),
								},
							}
						}
					} else if let Some(p) = params.get(m) {
						c = c.max(p.c.saturating_add(*k));
						for (pv, pk) in &p.vars {
							put(&mut vars, *pv, pk.saturating_add(*k));
						}
					} else {
						c = c.max(*k);
					}
				}
			}
		}
		Level::from_parts(c, vars)
	}
}

/// substitute solutions until none is left to substitute (transitively), so a variable that
/// was solved in terms of one that was solved later reads as its final value
fn apply(l: &Level, sol: &HashMap<u32, Level>) -> Level {
	let mut cur = l.clone();
	// a chain of solutions `?a := ?b + 1, ?b := ?c, ...` takes one step per link, and a long
	// string literal makes a chain as long as the string; so allow as many steps as there are
	// solutions (a chain cannot be longer), and never fewer than before
	for _ in 0..sol.len().max(64) {
		if !cur.has_solved(sol) {
			break;
		}
		let next = cur.subst_solved(sol);
		if next == cur {
			break;
		}
		cur = next;
	}
	cur
}

/// Like `solve`, but a variable that nothing bounds from below stays a variable (it is
/// *free*, and the caller may generalize it into a parameter). Variables that are bounded
/// get their least solution, which may mention free variables: `a <= ?m` makes `?m := a`
/// (not `0`, and not a second independent parameter). A constraint raises the variable named
/// on its right; an upper bound on a variable below a constant is satisfied by choosing 0.
pub fn solve_open(cs: &[LevelConstraint]) -> Result<HashMap<u32, Level>, String> {
	solve_open_progress(cs, &mut |_| {})
}

/// `solve_open`, calling `progress(round)` at the start of every round (for `--elaborate-debug`)
pub fn solve_open_progress(
	cs: &[LevelConstraint],
	progress: &mut dyn FnMut(usize),
) -> Result<HashMap<u32, Level>, String> {
	// Merge the variables that must be equal first: it collapses most large levels, so the
	// duplicate and entailment filter afterwards hashes small levels instead of huge ones.
	let (merged, merged_cs) = merge_equal_metas(cs);
	let source: &[LevelConstraint] = if merged.is_empty() { cs } else { &merged_cs };
	// Unifying large types adds the same level inequality many times. Drop the duplicates
	// and the constraints already entailed before solving.
	let mut seen: std::collections::HashSet<(Level, Level)> = Default::default();
	let cs: Vec<LevelConstraint> = source
		.iter()
		.filter(|c| !c.lhs.leq_rigid(&c.rhs) && seen.insert((c.lhs.clone(), c.rhs.clone())))
		.cloned()
		.collect();
	let mut sol = if cs.len() > 5000 {
		solve_open_sweep(&cs, progress)?
	} else {
		solve_open_merged(&cs, progress)?
	};
	for (m, rep) in merged {
		let l = sol.get(&rep).cloned().unwrap_or_else(|| Level::meta(rep));
		sol.insert(m, l);
	}
	Ok(sol)
}

/// `?a <= ?b` and `?b <= ?a`, with no offsets, make the two variables equal. Unifying two
/// types that carry universe levels produces a pair like this for every pair of levels, and a
/// long string (each character is a constructor application) makes a ton of them. So make them
/// one variable (the smallest of the class stands for it) before solving, which also makes those
/// constraints `?r <= ?r`, to be dropped. Returns the variable each merged variable was replaced
/// by, and the constraints that remain.
fn merge_equal_metas(cs: &[LevelConstraint]) -> (Vec<(u32, u32)>, Vec<LevelConstraint>) {
	// the variable a level is, when it is nothing else
	fn plain(l: &Level) -> Option<u32> {
		if l.c != 0 || l.vars.len() != 1 {
			return None;
		}
		match l.vars.iter().next() {
			Some((LVar::Meta(m), 0)) => Some(*m),
			_ => None,
		}
	}
	let mut edges: std::collections::HashSet<(u32, u32)> = Default::default();
	for c in cs {
		if let (Some(a), Some(b)) = (plain(&c.lhs), plain(&c.rhs)) {
			edges.insert((a, b));
		}
	}
	// union-find, the smallest variable being the root of its class
	let mut parent: HashMap<u32, u32> = HashMap::new();
	fn find(parent: &mut HashMap<u32, u32>, x: u32) -> u32 {
		let mut root = x;
		while let Some(&p) = parent.get(&root) {
			root = p;
		}
		let mut cur = x;
		while let Some(&p) = parent.get(&cur) {
			parent.insert(cur, root);
			cur = p;
		}
		root
	}
	for &(a, b) in &edges {
		if a != b && edges.contains(&(b, a)) {
			let (ra, rb) = (find(&mut parent, a), find(&mut parent, b));
			if ra != rb {
				parent.insert(ra.max(rb), ra.min(rb));
			}
		}
	}
	if parent.is_empty() {
		return (Vec::new(), Vec::new());
	}
	let members: Vec<u32> = parent.keys().copied().collect();
	let mut merged: Vec<(u32, u32)> = members.iter().map(|&m| (m, find(&mut parent, m))).collect();
	merged.sort();
	let to_rep: HashMap<u32, Level> = merged.iter().map(|&(m, r)| (m, Level::meta(r))).collect();
	let rest = cs
		.iter()
		.filter_map(|c| {
			let lhs = c.lhs.subst_solved(&to_rep);
			let rhs = c.rhs.subst_solved(&to_rep);
			if lhs.leq_rigid(&rhs) {
				return None;
			}
			Some(LevelConstraint {
				lhs,
				rhs,
				why: c.why.clone(),
			})
		})
		.collect();
	(merged, rest)
}

/// the smallest level `m + k` must reach to dominate every component of `lhs` that is not
/// already covered by `rhs`: `max` over the uncovered components shifted down by `k`
fn need_for(lhs: &Level, rhs: &Level, k: u32) -> Level {
	let mut c = 0u32;
	let mut vars: BTreeMap<LVar, u32> = BTreeMap::new();
	if (lhs.c > 0 || lhs.vars.is_empty()) && !(lhs.c <= rhs.c || rhs.maxk >= lhs.c) {
		c = lhs.c.saturating_sub(k);
	}
	for (v, j) in &lhs.vars {
		if rhs.vars.get(v).is_some_and(|k2| *k2 >= *j) {
			continue;
		}
		let w = j.saturating_sub(k);
		if w > c {
			c = w;
		}
		let e = vars.entry(*v).or_insert(w);
		if w > *e {
			*e = w;
		}
	}
	Level::from_parts(c, vars)
}

/// A full-sweep least-solution solver for the common case of many constraints. The
/// work-list solver is faster when there are few variables, but marking every constraint that
/// mentions a changed variable is expensive when there are hundreds of thousands of them.
/// Most constraints are plain (a single variable with an offset, or a constant); those are
/// handled without building `Level` values or maps on every round.
fn solve_open_sweep(
	cs: &[LevelConstraint],
	progress: &mut dyn FnMut(usize),
) -> Result<HashMap<u32, Level>, String> {
	#[derive(Clone)]
	enum Side {
		Const(u32),
		Var(u32, u32),
		Gen(Level),
	}
	fn side(l: &Level, sol: &HashMap<u32, Level>) -> Side {
		if l.vars.is_empty() {
			return Side::Const(l.c);
		}
		if l.c == 0 && l.vars.len() == 1 {
			if let Some((LVar::Meta(m), k)) = l.vars.iter().next() {
				if let Some(s) = sol.get(m) {
					let sl = s.add(*k);
					return side(&sl, &HashMap::new());
				}
				return Side::Var(*m, *k);
			}
		}
		let r = l.subst_solved(sol);
		if r.vars.is_empty() {
			return Side::Const(r.c);
		}
		if r.c == 0 && r.vars.len() == 1 {
			if let Some((LVar::Meta(m), k)) = r.vars.iter().next() {
				return Side::Var(*m, *k);
			}
		}
		Side::Gen(r)
	}
	fn diverges() -> String {
		"universe levels do not converge: a level would have to be larger than itself".to_string()
	}
	let mut sol: HashMap<u32, Level> = HashMap::new();
	for round in 0..10_000 {
		progress(round);
		let mut changed = false;
		for c in cs {
			// resolve both sides without allocating for the common plain cases
			let lhs_side = side(&c.lhs, &sol);
			let rhs_side = side(&c.rhs, &sol);
			let sat = match (&lhs_side, &rhs_side) {
				(Side::Const(a), Side::Const(b)) => a <= b,
				(Side::Const(a), Side::Var(_, k)) => *a <= *k,
				(Side::Var(a, j), Side::Var(b, k)) => a == b && j <= k,
				_ => false,
			};
			if sat {
				continue;
			}
			let target = c.rhs.vars.iter().find_map(|(v, k)| match v {
				LVar::Meta(m) => Some((*m, *k)),
				_ => None,
			});
			// the need a plain left side forces on the target
			let plain_need = match &lhs_side {
				Side::Const(a) => Some(Side::Const(a.saturating_sub(target.map_or(0, |(_, k)| k)))),
				Side::Var(a, j) => Some(Side::Var(
					*a,
					j.saturating_sub(target.map_or(0, |(_, k)| k)),
				)),
				Side::Gen(_) => None,
			};
			let mut need_eff: Option<Level> = None;
			if let Some((_, k)) = target {
				let need = if let Some(p) = plain_need {
					match p {
						Side::Const(a) => Level::konst(a),
						Side::Var(a, j) => Level::meta(a).add(j),
						Side::Gen(l) => l,
					}
				} else {
					let lhs = c.lhs.subst_solved(&sol);
					let rhs = c.rhs.subst_solved(&sol);
					let need = need_for(&lhs, &rhs, k);
					need
				};
				need_eff = Some(need);
			}
			if let Some((m, k)) = target {
				let need = need_eff.unwrap();
				let old = sol.get(&m).cloned().unwrap_or_default();
				let mut new = old.max(&need);
				match new.vars.remove(&LVar::Meta(m)) {
					Some(j) if j > 0 => return Err(diverges()),
					_ => {}
				}
				if new.c > 1_000_000 || new.vars.values().any(|k| *k > 1_000_000) {
					return Err(diverges());
				}
				let _ = k;
				if new != old {
					let one = HashMap::from([(m, new.clone())]);
					for l in sol.values_mut() {
						if l.vars.contains_key(&LVar::Meta(m)) {
							*l = l.subst_solved(&one);
						}
					}
					sol.insert(m, new);
					changed = true;
				}
			} else {
				let ms = match &lhs_side {
					Side::Const(_) => Vec::new(),
					Side::Var(a, _) => vec![*a],
					Side::Gen(l) => l.metas(),
				};
				if ms.is_empty() {
					let lhs = c.lhs.subst_solved(&sol);
					let rhs = c.rhs.subst_solved(&sol);
					if lhs.leq_rigid(&rhs) {
						continue;
					}
					return Err(format!(
						"universe level {} is not below {} ({})",
						c.lhs, c.rhs, c.why
					));
				}
				let zero = HashMap::from_iter(ms.iter().map(|m| (*m, Level::zero())));
				for l in sol.values_mut() {
					if l.vars
						.keys()
						.any(|v| matches!(v, LVar::Meta(m) if zero.contains_key(m)))
					{
						*l = l.subst_solved(&zero);
					}
				}
				for m in ms {
					if sol.get(&m) != Some(&Level::zero()) {
						sol.insert(m, Level::zero());
						changed = true;
					}
				}
			}
		}
		if !changed {
			return Ok(sol);
		}
	}
	Err(diverges())
}

fn solve_open_merged(
	cs: &[LevelConstraint],
	progress: &mut dyn FnMut(usize),
) -> Result<HashMap<u32, Level>, String> {
	let diverges = || {
		"universe levels do not converge: a level would have to be larger than itself".to_string()
	};
	// The solutions are kept substituted into each other (no solution mentions a variable that
	// has a solution), so reading a level takes one pass, and a new solution is substituted into
	// the others as it is made. And only a constraint that mentions a variable whose solution
	// changed can have stopped holding, so those are the only ones looked at again.
	let mut sol: HashMap<u32, Level> = HashMap::new();
	// the constraints that mention a variable (on either side)
	let mut mentions: HashMap<u32, Vec<usize>> = HashMap::new();
	for (i, c) in cs.iter().enumerate() {
		for m in c.lhs.metas().into_iter().chain(c.rhs.metas()) {
			let v = mentions.entry(m).or_default();
			if v.last() != Some(&i) {
				v.push(i);
			}
		}
	}
	let mut dirty = vec![true; cs.len()];
	for round in 0..10_000 {
		progress(round);
		let mut changed = false;
		for (i, c) in cs.iter().enumerate() {
			if !std::mem::take(&mut dirty[i]) {
				continue;
			}
			let lhs = c.lhs.subst_solved(&sol);
			let rhs = c.rhs.subst_solved(&sol);
			if lhs.leq_rigid(&rhs) {
				continue;
			}
			// the variable named on the right of the constraint as written
			let target = c.rhs.vars.iter().find_map(|(v, k)| match v {
				LVar::Meta(m) => Some((*m, *k)),
				_ => None,
			});
			// the variables whose solution changes
			let mut touched: Vec<u32> = Vec::new();
			match target {
				Some((m, k)) => {
					let need = need_for(&lhs, &rhs, k);
					let old = sol.get(&m).cloned().unwrap_or_default();
					let mut new = old.max(&need);
					// `m >= m + j` has no solution for `j > 0`; `m >= m` says nothing
					match new.vars.remove(&LVar::Meta(m)) {
						Some(j) if j > 0 => return Err(diverges()),
						_ => {}
					}
					if new.c > 1_000_000 || new.vars.values().any(|k| *k > 1_000_000) {
						return Err(diverges());
					}
					if new != old {
						// the others read `m` as its new solution
						let one = HashMap::from([(m, new.clone())]);
						for (o, l) in sol.iter_mut() {
							if l.vars.contains_key(&LVar::Meta(m)) {
								*l = l.subst_solved(&one);
								touched.push(*o);
							}
						}
						sol.insert(m, new);
						touched.push(m);
					}
				}
				None => {
					// the right side is fixed: the free variables on the left must be 0
					let ms = lhs.metas();
					if ms.is_empty() {
						return Err(format!(
							"universe level {} is not below {} ({})",
							c.lhs, c.rhs, c.why
						));
					}
					let zero = HashMap::from_iter(ms.iter().map(|m| (*m, Level::zero())));
					for (o, l) in sol.iter_mut() {
						if l.vars
							.keys()
							.any(|v| matches!(v, LVar::Meta(m) if zero.contains_key(m)))
						{
							*l = l.subst_solved(&zero);
							touched.push(*o);
						}
					}
					for m in ms {
						sol.insert(m, Level::zero());
						touched.push(m);
					}
				}
			}
			if !touched.is_empty() {
				changed = true;
				// this one is looked at again too, as in the next round of a full sweep
				dirty[i] = true;
				for m in touched {
					for &j in mentions.get(&m).map_or(&[][..], |v| &v[..]) {
						dirty[j] = true;
					}
				}
			}
		}
		if !changed {
			return Ok(sol);
		}
	}
	Err(diverges())
}

#[cfg(test)]
mod tests {
	use super::*;

	fn le(lhs: Level, rhs: Level) -> LevelConstraint {
		LevelConstraint {
			lhs,
			rhs,
			why: String::new(),
		}
	}

	#[test]
	fn a_chain_of_solutions_reads_as_the_last_one() {
		// 3 <= ?0, ?0 + 1 <= ?1, ?1 <= ?2
		let cs = vec![
			le(Level::konst(3), Level::meta(0)),
			le(Level::meta(0).add(1), Level::meta(1)),
			le(Level::meta(1), Level::meta(2)),
		];
		let sol = solve_open(&cs).unwrap();
		assert_eq!(sol[&0], Level::konst(3));
		assert_eq!(sol[&1], Level::konst(4));
		assert_eq!(sol[&2], Level::konst(4));
	}

	#[test]
	fn a_later_solution_reaches_the_ones_that_mention_it() {
		// ?0 <= ?1 comes first, then 2 <= ?0 raises ?0 (and so ?1)
		let cs = vec![
			le(Level::meta(0), Level::meta(1)),
			le(Level::konst(2), Level::meta(0)),
		];
		let sol = solve_open(&cs).unwrap();
		assert_eq!(sol[&0], Level::konst(2));
		assert_eq!(sol[&1], Level::konst(2));
	}

	#[test]
	fn a_free_variable_stays_a_variable() {
		// ?0 <= ?1: ?1 is bounded by ?0, which nothing bounds
		let sol = solve_open(&[le(Level::meta(0), Level::meta(1))]).unwrap();
		assert_eq!(sol[&1], Level::meta(0));
		assert!(!sol.contains_key(&0));
	}

	#[test]
	fn a_level_below_itself_has_no_solution() {
		let cs = vec![le(Level::meta(0).add(1), Level::meta(0))];
		assert!(solve_open(&cs).is_err());
	}

	#[test]
	fn a_fixed_bound_forces_zero() {
		// ?0 <= 0
		let sol = solve_open(&[le(Level::meta(0), Level::konst(0))]).unwrap();
		assert_eq!(sol[&0], Level::zero());
		assert!(solve_open(&[le(Level::konst(1), Level::konst(0))]).is_err());
	}
}
