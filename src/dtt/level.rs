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
}

impl Level {
	pub fn zero() -> Level {
		Level::default()
	}

	pub fn konst(c: u32) -> Level {
		Level {
			c,
			vars: BTreeMap::new(),
		}
	}

	pub fn var(v: LVar) -> Level {
		Level {
			c: 0,
			vars: BTreeMap::from([(v, 0)]),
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
		}
	}

	pub fn succ(&self) -> Level {
		self.add(1)
	}

	pub fn max(&self, o: &Level) -> Level {
		let mut vars = self.vars.clone();
		for (v, k) in &o.vars {
			let e = vars.entry(*v).or_insert(*k);
			*e = (*e).max(*k);
		}
		Level {
			c: self.c.max(o.c),
			vars,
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
			out = out.max(&part);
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
			out = out.max(&part);
		}
		out
	}

	/// `self <= o` for levels without inference variables (parameters are rigid)
	pub fn leq_rigid(&self, o: &Level) -> bool {
		if self.c > 0 && !(self.c <= o.c || o.vars.values().any(|k| *k >= self.c)) {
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
			let mut need = Level::zero();
			for comp in lhs.components() {
				if comp.leq_rigid(&rhs) {
					continue;
				}
				// m + k >= comp
				let part = Level {
					c: comp.c.saturating_sub(k),
					vars: comp
						.vars
						.iter()
						.map(|(v, j)| (*v, j.saturating_sub(k)))
						.collect(),
				};
				need = need.max(&part);
			}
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
		let mut out = Level::konst(self.c);
		for (v, k) in &self.vars {
			let part = match v {
				LVar::Meta(m) if Some(*m) != skip && sol.contains_key(m) => sol[m].add(*k),
				_ => Level::var(*v).add(*k),
			};
			out = out.max(&part);
		}
		out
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
	// variables that must be equal are one variable (see `merge_equal_metas`)
	let (merged, cs) = merge_equal_metas(cs);
	let mut sol = solve_open_merged(&cs, progress)?;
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
		return (Vec::new(), cs.to_vec());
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

fn solve_open_merged(
	cs: &[LevelConstraint],
	progress: &mut dyn FnMut(usize),
) -> Result<HashMap<u32, Level>, String> {
	let mut sol: HashMap<u32, Level> = HashMap::new();
	for round in 0..10_000 {
		progress(round);
		let mut changed = false;
		for c in cs {
			let lhs = apply(&c.lhs, &sol);
			let rhs = apply(&c.rhs, &sol);
			if lhs.leq_rigid(&rhs) {
				continue;
			}
			// the variable named on the right of the constraint as written
			let target = c.rhs.vars.iter().find_map(|(v, k)| match v {
				LVar::Meta(m) => Some((*m, *k)),
				_ => None,
			});
			match target {
				Some((m, k)) => {
					let mut need = Level::zero();
					for comp in lhs.components() {
						if comp.leq_rigid(&rhs) {
							continue;
						}
						let part = Level {
							c: comp.c.saturating_sub(k),
							vars: comp
								.vars
								.iter()
								.map(|(v, j)| (*v, j.saturating_sub(k)))
								.collect(),
						};
						need = need.max(&part);
					}
					let old = sol.get(&m).cloned().unwrap_or_default();
					let new = old.max(&need);
					if new.c > 1_000_000 || new.vars.values().any(|k| *k > 1_000_000) {
						return Err("universe levels do not converge: a level would have to be larger than itself".to_string());
					}
					if new != old {
						sol.insert(m, new);
						changed = true;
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
					for m in ms {
						sol.insert(m, Level::zero());
					}
					changed = true;
				}
			}
		}
		if !changed {
			// express the solutions in terms of the free variables only
			for _ in 0..100 {
				let snapshot = sol.clone();
				let mut moved = false;
				for (m, l) in snapshot.iter() {
					// a solution is not substituted into itself (and the map is not copied
					// per entry: that made this sweep quadratic in the number of solutions)
					let n = l.subst_solved_except(&snapshot, Some(*m));
					if n != *l {
						sol.insert(*m, n);
						moved = true;
					}
				}
				if !moved {
					break;
				}
			}
			return Ok(sol);
		}
	}
	Err("universe levels do not converge: a level would have to be larger than itself".to_string())
}
