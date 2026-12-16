//! Kernel tests. They build terms by hand: the kernel is what re-checks whatever the
//! elaborator emits, so these are the contract the elaborator has to meet.

use super::check::Ctx;
use super::level::{Level, LevelConstraint, solve};
use super::nbe::{Env, Head, Value};
use super::term::{Branch, Prim, T, Term};
use super::{Kernel, Res};
use std::rc::Rc;

// ------------------------------------------------------------ helpers

/// run on a big stack: the kernel recurses on nested terms
fn run(f: impl FnOnce() + Send + 'static) {
	std::thread::Builder::new()
		.stack_size(128 << 20)
		.spawn(f)
		.unwrap()
		.join()
		.unwrap();
}

fn nat() -> T {
	Term::data("Nat", vec![])
}
fn boolean() -> T {
	Term::data("Bool", vec![])
}
fn tru() -> T {
	Term::con("Bool", 1, vec![])
}
fn fls() -> T {
	Term::con("Bool", 0, vec![])
}
fn ty(n: u32) -> T {
	Term::ty(Level::konst(n))
}
fn app(f: T, a: T) -> T {
	Rc::new(Term::App(f, a))
}
fn apps(f: T, args: Vec<T>) -> T {
	Term::app(f, args)
}
fn v(i: usize) -> T {
	Term::var(i)
}
fn lit(n: u64) -> T {
	Term::nat(n)
}
fn g(n: &str) -> T {
	Term::global(n, vec![])
}
fn prim(p: Prim, a: T, b: T) -> T {
	apps(Rc::new(Term::Prim(p)), vec![a, b])
}
fn add(a: T, b: T) -> T {
	prim(Prim::NatAdd, a, b)
}
fn mul(a: T, b: T) -> T {
	prim(Prim::NatMul, a, b)
}
fn succ(n: T) -> T {
	app(Term::con("Nat", 1, vec![]), n)
}
fn eq(a: T, x: T, y: T, lvl: u32) -> T {
	apps(Term::data("Equal", vec![Level::konst(lvl)]), vec![a, x, y])
}
fn refl(a: T, x: T, lvl: u32) -> T {
	apps(Term::con("Equal", 0, vec![Level::konst(lvl)]), vec![a, x])
}
fn split(data: &str, var: usize, branches: Vec<(usize, T)>) -> T {
	Rc::new(Term::Split {
		data: data.into(),
		var,
		branches: branches
			.into_iter()
			.map(|(ctor, body)| Branch { ctor, body })
			.collect(),
	})
}
fn using(e: T, hints: Vec<T>) -> T {
	Rc::new(Term::Using(e, hints))
}
fn void() -> T {
	Term::data("Void", vec![])
}
fn lams(names: &[&str], body: T) -> T {
	names.iter().rev().fold(body, |b, x| Term::lam(x, b))
}

fn fails<X>(r: Res<X>, needle: &str) {
	match r {
		Ok(_) => panic!("expected an error containing {needle:?}, but it succeeded"),
		Err(e) => assert!(
			e.0.contains(needle),
			"expected {needle:?} in the error, got: {}",
			e.0
		),
	}
}

fn eval(k: &mut Kernel, t: &T) -> super::nbe::V {
	k.eval(&Env::new(vec![]), t).unwrap()
}

fn ck(k: &mut Kernel, t: &T, ty: &T) -> Res<()> {
	let c = Ctx::new(vec![]);
	let tv = eval(k, ty);
	k.check(&c, t, &tv)
}

fn same(k: &mut Kernel, a: &T, b: &T) {
	let (x, y) = (eval(k, a), eval(k, b));
	k.conv(0, &x, &y).unwrap();
}

// ------------------------------------------------------------ levels

#[test]
fn level_solver_least_solution() {
	let cs = vec![
		LevelConstraint {
			lhs: Level::konst(1),
			rhs: Level::meta(0),
			why: "a".into(),
		},
		LevelConstraint {
			lhs: Level::meta(0).add(1),
			rhs: Level::meta(1),
			why: "b".into(),
		},
	];
	let s = solve(&cs).unwrap();
	assert_eq!(s[&0], Level::konst(1));
	assert_eq!(s[&1], Level::konst(2));
}

#[test]
fn level_constraint_raises_the_variable_on_the_right() {
	// u <= ?a and w <= ?b: unrelated universes must not be merged
	let (u, w) = (Level::param(0), Level::param(1));
	let cs = vec![
		LevelConstraint {
			lhs: u.clone(),
			rhs: Level::meta(0),
			why: "".into(),
		},
		LevelConstraint {
			lhs: w.clone(),
			rhs: Level::meta(1),
			why: "".into(),
		},
	];
	let s = solve(&cs).unwrap();
	assert_eq!(s[&0], u);
	assert_eq!(s[&1], w);
}

#[test]
fn level_join_on_the_right_raises_one_variable() {
	let cs = vec![LevelConstraint {
		lhs: Level::param(0),
		rhs: Level::meta(0).max(&Level::meta(1)),
		why: "".into(),
	}];
	let s = solve(&cs).unwrap();
	assert!(s.values().any(|l| *l == Level::param(0)));
}

#[test]
fn level_upper_bound_on_an_unconstrained_variable_is_zero() {
	let cs = vec![LevelConstraint {
		lhs: Level::meta(0),
		rhs: Level::konst(3),
		why: "".into(),
	}];
	let s = solve(&cs).unwrap();
	assert!(s.get(&0).is_none_or(|l| *l == Level::zero()));
	let cs = vec![
		LevelConstraint {
			lhs: Level::konst(5),
			rhs: Level::meta(0),
			why: "".into(),
		},
		LevelConstraint {
			lhs: Level::meta(0),
			rhs: Level::konst(3),
			why: "".into(),
		},
	];
	assert!(solve(&cs).is_err());
}

#[test]
fn level_cycles_are_errors() {
	let cs = vec![LevelConstraint {
		lhs: Level::meta(0).add(1),
		rhs: Level::meta(0),
		why: "".into(),
	}];
	assert!(solve(&cs).is_err());
}

#[test]
fn levels_compare_by_normal_form() {
	let (u, w) = (Level::param(0), Level::param(1));
	assert!(u.leq_rigid(&u.add(1)));
	assert!(!u.add(1).leq_rigid(&u));
	assert!(u.leq_rigid(&u.max(&w)));
	assert!(!u.max(&w).leq_rigid(&u));
	assert!(Level::konst(2).leq_rigid(&u.add(2)));
	assert!(!u.leq_rigid(&Level::konst(5)));
	assert!(u.max(&u).leq_rigid(&u) && u.leq_rigid(&u.max(&u)));
}

// ------------------------------------------------------------ universes

#[test]
fn no_type_in_type() {
	run(|| {
		let mut k = Kernel::new();
		let c = Ctx::new(vec![]);
		let one = eval(&mut k, &ty(1));
		k.check(&c, &ty(0), &one).unwrap();
		let zero = eval(&mut k, &ty(0));
		fails(k.check(&c, &ty(0), &zero), "universe level");
		// cumulative: Nat : Type 5
		let five = eval(&mut k, &ty(5));
		k.check(&c, &nat(), &five).unwrap();
		// with a level parameter: Type u : Type (u+1) but not Type u : Type u
		let cp = Ctx::new(vec![Level::param(0)]);
		let tu = Term::ty(Level::param(0));
		let up1 = k.eval(&cp.env, &Term::ty(Level::param(0).succ())).unwrap();
		let uu = k.eval(&cp.env, &tu).unwrap();
		k.check(&cp, &tu, &up1).unwrap();
		fails(k.check(&cp, &tu, &uu), "universe level");
	});
}

fn declare_id(k: &mut Kernel) {
	let u = Level::param(0);
	// id : (A : Type u) -> A -> A
	k.add_def(
		"id",
		1,
		Term::pi("A", Term::ty(u), Term::pi("x", v(0), v(1))),
		lams(&["A", "x"], v(0)),
	)
	.unwrap();
}

#[test]
fn polymorphic_identity_at_several_levels() {
	run(|| {
		let mut k = Kernel::new();
		declare_id(&mut k);
		let id = |l: u32| Term::global("id", vec![Level::konst(l)]);
		ck(&mut k, &apps(id(0), vec![nat(), lit(3)]), &nat()).unwrap();
		// id.{1} (Type 0) Nat : Type 0
		ck(&mut k, &apps(id(1), vec![ty(0), nat()]), &ty(0)).unwrap();
		ck(&mut k, &apps(id(2), vec![ty(1), ty(0)]), &ty(1)).unwrap();
		// at level 0 it cannot take a type of types
		fails(
			ck(&mut k, &apps(id(0), vec![ty(0), nat()]), &ty(0)),
			"universe level",
		);
		// and it can be applied to itself one level up
		let id_ty0 = Term::pi("A", ty(0), Term::pi("x", v(0), v(1)));
		ck(&mut k, &apps(id(1), vec![id_ty0.clone(), id(0)]), &id_ty0).unwrap();
	});
}

#[test]
fn level_inference_variables_are_solved() {
	run(|| {
		let mut k = Kernel::new();
		declare_id(&mut k);
		let c = Ctx::new(vec![]);
		// id.{?0} (Type 0): the argument forces 1 <= ?0
		let t = app(Term::global("id", vec![Level::meta(0)]), ty(0));
		k.infer(&c, &t).unwrap();
		let sol = k.solve_levels().unwrap();
		assert_eq!(sol[&0], Level::konst(1));
	});
}

#[test]
fn equal_over_types() {
	run(|| {
		let mut k = Kernel::new();
		ck(&mut k, &refl(ty(0), nat(), 1), &eq(ty(0), nat(), nat(), 1)).unwrap();
		fails(
			ck(&mut k, &refl(ty(0), nat(), 0), &eq(ty(0), nat(), nat(), 0)),
			"universe level",
		);
		fails(
			ck(
				&mut k,
				&refl(ty(0), nat(), 1),
				&eq(ty(0), nat(), boolean(), 1),
			),
			"cannot convert",
		);
	});
}

// ------------------------------------------------------------ Nat arithmetic

fn nat_eq_def(k: &mut Kernel, name: &str, nvars: usize, lhs: T, rhs: T) -> Res<()> {
	// name : (x0 .. : Nat) -> Equal Nat lhs rhs  =  \x0 .. . Refl Nat lhs
	let mut ty_ = eq(nat(), lhs.clone(), rhs, 0);
	let mut body = refl(nat(), lhs, 0);
	for i in (0..nvars).rev() {
		ty_ = Term::pi(&format!("x{i}"), nat(), ty_);
		body = Term::lam(&format!("x{i}"), body);
	}
	k.add_def(name, 0, ty_, body)
}

#[test]
fn ring_laws_need_no_proof() {
	run(|| {
		let mut k = Kernel::new();
		let (a, b, c) = (v(2), v(1), v(0));
		nat_eq_def(&mut k, "add_comm", 2, add(v(1), v(0)), add(v(0), v(1))).unwrap();
		nat_eq_def(&mut k, "mul_comm", 2, mul(v(1), v(0)), mul(v(0), v(1))).unwrap();
		nat_eq_def(
			&mut k,
			"add_assoc",
			3,
			add(add(a.clone(), b.clone()), c.clone()),
			add(a.clone(), add(b.clone(), c.clone())),
		)
		.unwrap();
		nat_eq_def(
			&mut k,
			"mul_assoc",
			3,
			mul(mul(a.clone(), b.clone()), c.clone()),
			mul(a.clone(), mul(b.clone(), c.clone())),
		)
		.unwrap();
		nat_eq_def(
			&mut k,
			"distrib",
			3,
			mul(a.clone(), add(b.clone(), c.clone())),
			add(mul(a.clone(), b.clone()), mul(a.clone(), c.clone())),
		)
		.unwrap();
		nat_eq_def(&mut k, "add_zero", 1, add(v(0), lit(0)), v(0)).unwrap();
		nat_eq_def(&mut k, "zero_add", 1, add(lit(0), v(0)), v(0)).unwrap();
		nat_eq_def(&mut k, "mul_one", 1, mul(v(0), lit(1)), v(0)).unwrap();
		nat_eq_def(
			&mut k,
			"succ_add",
			2,
			add(succ(v(1)), v(0)),
			succ(add(v(1), v(0))),
		)
		.unwrap();
		// (n + 1) * (n + 1) = n*n + 2*n + 1
		let n1 = add(v(0), lit(1));
		nat_eq_def(
			&mut k,
			"square",
			1,
			mul(n1.clone(), n1),
			add(mul(v(0), v(0)), add(mul(lit(2), v(0)), lit(1))),
		)
		.unwrap();
		// but not everything is true
		fails(
			nat_eq_def(&mut k, "bad", 2, add(v(1), v(0)), mul(v(1), v(0))),
			"cannot convert",
		);
		fails(
			nat_eq_def(&mut k, "bad2", 1, add(v(0), lit(1)), v(0)),
			"cannot convert",
		);
	});
}

#[test]
fn nat_is_arbitrary_precision() {
	run(|| {
		let mut k = Kernel::new();
		let big = |s: &str| Rc::new(Term::Lit(super::term::Lit::Nat(s.parse().unwrap())));
		let t = refl(nat(), big("18446744073709551616"), 0);
		ck(
			&mut k,
			&t,
			&eq(
				nat(),
				add(big("18446744073709551615"), lit(1)),
				big("18446744073709551616"),
				0,
			),
		)
		.unwrap();
		let sq = "340282366920938463463374607431768211456";
		let t = refl(nat(), big(sq), 0);
		ck(
			&mut k,
			&t,
			&eq(
				nat(),
				mul(big("18446744073709551616"), big("18446744073709551616")),
				big(sq),
				0,
			),
		)
		.unwrap();
	});
}

#[test]
fn nat_primitives_are_total() {
	run(|| {
		let t = |p: Prim, a, b, r| {
			ck(
				&mut Kernel::new(),
				&refl(nat(), lit(r), 0),
				&eq(nat(), prim(p, lit(a), lit(b)), lit(r), 0),
			)
		};
		t(Prim::NatSub, 3, 5, 0).unwrap();
		t(Prim::NatSub, 5, 3, 2).unwrap();
		t(Prim::NatDiv, 7, 2, 3).unwrap();
		t(Prim::NatMod, 7, 2, 1).unwrap();
		t(Prim::NatDiv, 7, 0, 0).unwrap();
		t(Prim::NatMod, 7, 0, 7).unwrap();
	});
}

// ------------------------------------------------------------ hints

#[test]
fn using_hints_are_rewrite_rules() {
	run(|| {
		let mut k = Kernel::new();
		k.add_axiom("f", 0, Term::pi("_", nat(), nat()), false)
			.unwrap();
		k.add_axiom("fz", 0, eq(nat(), app(g("f"), lit(0)), lit(5), 0), false)
			.unwrap();
		// f (n + 1) = n for every n
		k.add_axiom(
			"fs",
			0,
			Term::pi("n", nat(), eq(nat(), app(g("f"), succ(v(0))), v(0), 0)),
			false,
		)
		.unwrap();

		// f 0 + 1 = 6 holds by rewriting with fz, and not without it
		let goal = eq(nat(), add(app(g("f"), lit(0)), lit(1)), lit(6), 0);
		fails(
			k.add_def("h0", 0, goal.clone(), refl(nat(), lit(6), 0)),
			"cannot convert",
		);
		k.add_def("h1", 0, goal, using(refl(nat(), lit(6), 0), vec![g("fz")]))
			.unwrap();

		// a quantified lemma: f 3 = 2
		let goal = eq(nat(), app(g("f"), lit(3)), lit(2), 0);
		k.add_def(
			"h2",
			0,
			goal.clone(),
			using(refl(nat(), lit(2), 0), vec![g("fs")]),
		)
		.unwrap();
		// the hint is scoped: it is gone afterwards
		assert!(k.hints.is_empty());
		fails(
			k.add_def("h3", 0, goal, refl(nat(), lit(2), 0)),
			"cannot convert",
		);

		// a hint must be an equation
		fails(
			k.add_def("h4", 0, nat(), using(lit(1), vec![g("f")])),
			"hint must prove an equation",
		);
	});
}

// ------------------------------------------------------------ data types

fn vec_ty(a: T, n: T) -> T {
	apps(Term::data("Vec", vec![]), vec![a, n])
}

fn declare_vec(k: &mut Kernel) {
	// Vec (A : Type) : Nat -> Type, with A a parameter and the length an index
	k.add_data(
		"Vec",
		0,
		Term::pi("A", ty(0), Term::pi("n", nat(), ty(0))),
		vec![true, false],
		vec![
			("Nil".into(), Term::pi("A", ty(0), vec_ty(v(0), lit(0)))),
			(
				"Cons".into(),
				Term::pi(
					"A",
					ty(0),
					Term::pi(
						"n",
						nat(),
						Term::pi(
							"x",
							v(1),
							Term::pi("xs", vec_ty(v(2), v(1)), vec_ty(v(3), succ(v(2)))),
						),
					),
				),
			),
		],
	)
	.unwrap();
}

fn declare_append(k: &mut Kernel) {
	// append : (A : Type) (n m : Nat) -> Vec A n -> Vec A m -> Vec A (add n m)
	let ty_ = Term::pi(
		"A",
		ty(0),
		Term::pi(
			"n",
			nat(),
			Term::pi(
				"m",
				nat(),
				Term::pi(
					"xs",
					vec_ty(v(2), v(1)),
					Term::pi("ys", vec_ty(v(3), v(1)), vec_ty(v(4), add(v(3), v(2)))),
				),
			),
		),
	);
	// Nil -> ys ; Cons k x rest -> Cons A (add k m) x (append A k m rest ys)
	let cons_body = apps(
		Term::con("Vec", 1, vec![]),
		vec![
			v(7),
			add(v(2), v(5)),
			v(1),
			apps(g("append"), vec![v(7), v(2), v(5), v(0), v(3)]),
		],
	);
	let body = lams(
		&["A", "n", "m", "xs", "ys"],
		split("Vec", 1, vec![(0, v(0)), (1, cons_body)]),
	);
	k.add_def("append", 0, ty_, body).unwrap();
}

fn nil() -> T {
	app(Term::con("Vec", 0, vec![]), nat())
}
fn cons(n: u64, x: u64, rest: T) -> T {
	apps(
		Term::con("Vec", 1, vec![]),
		vec![nat(), lit(n), lit(x), rest],
	)
}

#[test]
fn indexed_family_append() {
	run(|| {
		let mut k = Kernel::new();
		declare_vec(&mut k);
		declare_append(&mut k);
		let v1 = cons(0, 7, nil());
		let v2 = cons(1, 8, cons(0, 9, nil()));
		let r = apps(
			g("append"),
			vec![nat(), lit(1), lit(2), v1.clone(), v2.clone()],
		);
		ck(&mut k, &r, &vec_ty(nat(), lit(3))).unwrap();
		fails(ck(&mut k, &r, &vec_ty(nat(), lit(2))), "type mismatch");
		// and it computes
		same(&mut k, &r, &cons(2, 7, cons(1, 8, cons(0, 9, nil()))));
		// a length lie is rejected
		let bad = apps(g("append"), vec![nat(), lit(2), lit(2), v1, v2]);
		fails(ck(&mut k, &bad, &vec_ty(nat(), lit(4))), "type mismatch");
	});
}

#[test]
fn append_with_symbolic_lengths() {
	run(|| {
		let mut k = Kernel::new();
		declare_vec(&mut k);
		declare_append(&mut k);
		// append A n 0 xs nil : Vec A (add n 0), which is Vec A n
		let ty_ = Term::pi(
			"n",
			nat(),
			Term::pi("xs", vec_ty(nat(), v(0)), vec_ty(nat(), v(1))),
		);
		let body = lams(
			&["n", "xs"],
			apps(g("append"), vec![nat(), v(1), lit(0), v(0), nil()]),
		);
		k.add_def("snoc_nil", 0, ty_, body).unwrap();
		// (n + m) and (m + n) are the same length (commutativity needs no proof)
		let ty_ = Term::pi(
			"n",
			nat(),
			Term::pi(
				"m",
				nat(),
				Term::pi(
					"xs",
					vec_ty(nat(), v(1)),
					Term::pi("ys", vec_ty(nat(), v(1)), vec_ty(nat(), add(v(2), v(3)))),
				),
			),
		);
		let body = lams(
			&["n", "m", "xs", "ys"],
			apps(g("append"), vec![nat(), v(3), v(2), v(1), v(0)]),
		);
		k.add_def("swap_len", 0, ty_, body).unwrap();
	});
}

#[test]
fn data_declarations_are_checked() {
	run(|| {
		let mut k = Kernel::new();
		// strict positivity
		let bad = Term::pi(
			"_",
			Term::pi("_", Term::data("Bad", vec![]), nat()),
			Term::data("Bad", vec![]),
		);
		fails(
			k.add_data("Bad", 0, ty(0), vec![], vec![("MkBad".into(), bad)]),
			"strictly positive",
		);
		// a function whose codomain is the type is fine
		let ok = Term::pi(
			"_",
			Term::pi("_", nat(), Term::data("Tree", vec![])),
			Term::data("Tree", vec![]),
		);
		k.add_data("Tree", 0, ty(0), vec![], vec![("Node".into(), ok)])
			.unwrap();
		// a nested occurrence needs the nested type to use its parameter positively: `Box a`
		// holds a function out of `a`, so `Bad2 = MkBad2 (Wrap Bad2)` through `Wrap a = MkWrap (Box a)`
		let box_ = Term::pi(
			"A",
			ty(0),
			Term::pi(
				"_",
				Term::pi("_", Term::var(0), nat()),
				apps(Term::data("Box", vec![]), vec![Term::var(1)]),
			),
		);
		k.add_data(
			"Box",
			0,
			Term::pi("A", ty(0), ty(0)),
			vec![true],
			vec![("MkBox".into(), box_)],
		)
		.unwrap();
		let wrap = Term::pi(
			"A",
			ty(0),
			Term::pi(
				"_",
				apps(Term::data("Box", vec![]), vec![Term::var(0)]),
				apps(Term::data("Wrap", vec![]), vec![Term::var(1)]),
			),
		);
		k.add_data(
			"Wrap",
			0,
			Term::pi("A", ty(0), ty(0)),
			vec![true],
			vec![("MkWrap".into(), wrap)],
		)
		.unwrap();
		let bad2 = Term::pi(
			"_",
			apps(Term::data("Wrap", vec![]), vec![Term::data("Bad2", vec![])]),
			Term::data("Bad2", vec![]),
		);
		fails(
			k.add_data("Bad2", 0, ty(0), vec![], vec![("MkBad2".into(), bad2)]),
			"strictly positive",
		);
		// field universes are at most the family's
		let big = Term::pi("_", ty(0), Term::data("Big", vec![]));
		fails(
			k.add_data("Big", 0, ty(0), vec![], vec![("MkBig".into(), big)]),
			"universe level",
		);
		// ... so a family in Type 1 may hold a Type 0
		let big1 = Term::pi("_", ty(0), Term::data("Big1", vec![]));
		k.add_data("Big1", 0, ty(1), vec![], vec![("MkBig1".into(), big1)])
			.unwrap();
		// the result passes the parameters unchanged
		let wrong = Term::pi("A", ty(0), apps(Term::data("Foo", vec![]), vec![nat()]));
		fails(
			k.add_data(
				"Foo",
				0,
				Term::pi("A", ty(0), ty(0)),
				vec![true],
				vec![("MkFoo".into(), wrong)],
			),
			"pass the parameters",
		);
		// the result must be the family
		fails(
			k.add_data("Baz", 0, ty(0), vec![], vec![("MkBaz".into(), nat())]),
			"applied to",
		);
		// a failed declaration leaves nothing behind
		assert!(!k.datas.contains_key("Bad") && !k.datas.contains_key("Foo"));
		// parameters and indices in any order: an index first
		k.add_data(
			"Rev",
			0,
			Term::pi("n", nat(), Term::pi("A", ty(0), ty(0))),
			vec![false, true],
			vec![(
				"MkRev".into(),
				Term::pi(
					"A",
					ty(0),
					apps(Term::data("Rev", vec![]), vec![lit(0), v(0)]),
				),
			)],
		)
		.unwrap();
	});
}

// ------------------------------------------------------------ Split: proofs by matching

fn declare_sym(k: &mut Kernel) {
	// sym : (A : Type) (a b : A) -> Equal A a b -> Equal A b a
	let sym_ty = Term::pi(
		"A",
		ty(0),
		Term::pi(
			"a",
			v(0),
			Term::pi(
				"b",
				v(1),
				Term::pi("p", eq(v(2), v(1), v(0), 0), eq(v(3), v(1), v(2), 0)),
			),
		),
	);
	// ctx [A a b p]; the Refl branch has no fields: Refl A a
	let body = lams(
		&["A", "a", "b", "p"],
		split("Equal", 0, vec![(0, refl(v(3), v(2), 0))]),
	);
	k.add_def("sym", 0, sym_ty, body).unwrap();
}

#[test]
fn sym_by_matching() {
	run(|| {
		let mut k = Kernel::new();
		declare_sym(&mut k);
		let t = apps(
			g("sym"),
			vec![nat(), lit(1), lit(1), refl(nat(), lit(1), 0)],
		);
		ck(&mut k, &t, &eq(nat(), lit(1), lit(1), 0)).unwrap();
		// a split that misses the only constructor is an error
		let ty_ = Term::pi(
			"p",
			eq(nat(), lit(1), lit(1), 0),
			eq(nat(), lit(1), lit(1), 0),
		);
		fails(
			k.add_def("nope", 0, ty_, Term::lam("p", split("Equal", 0, vec![]))),
			"missing case",
		);
	});
}

#[test]
fn trans_and_cong_by_matching() {
	run(|| {
		let mut k = Kernel::new();
		// trans : (A : Type) (a b c : A) -> Equal A a b -> Equal A b c -> Equal A a c
		let ty_ = Term::pi(
			"A",
			ty(0),
			Term::pi(
				"a",
				v(0),
				Term::pi(
					"b",
					v(1),
					Term::pi(
						"c",
						v(2),
						Term::pi(
							"p",
							eq(v(3), v(2), v(1), 0),
							Term::pi("q", eq(v(4), v(2), v(1), 0), eq(v(5), v(4), v(3), 0)),
						),
					),
				),
			),
		);
		// ctx [A a b c p q]; split p (b := a), then split q (c := a); goal Equal A a a
		let inner = split("Equal", 0, vec![(0, refl(v(5), v(4), 0))]);
		let outer = split("Equal", 1, vec![(0, inner)]);
		k.add_def(
			"trans",
			0,
			ty_,
			lams(&["A", "a", "b", "c", "p", "q"], outer),
		)
		.unwrap();

		// cong : (f : Nat -> Nat) (a b : Nat) -> Equal Nat a b -> Equal Nat (f a) (f b)
		let ty_ = Term::pi(
			"f",
			Term::pi("_", nat(), nat()),
			Term::pi(
				"a",
				nat(),
				Term::pi(
					"b",
					nat(),
					Term::pi(
						"p",
						eq(nat(), v(1), v(0), 0),
						eq(nat(), app(v(3), v(2)), app(v(3), v(1)), 0),
					),
				),
			),
		);
		let body = lams(
			&["f", "a", "b", "p"],
			split("Equal", 0, vec![(0, refl(nat(), app(v(3), v(2)), 0))]),
		);
		k.add_def("cong", 0, ty_, body).unwrap();
	});
}

#[test]
fn uip_by_matching() {
	run(|| {
		let mut k = Kernel::new();
		// uip : (A : Type) (a b : A) (p q : Equal A a b) -> Equal (Equal A a b) p q
		let ty_ = Term::pi(
			"A",
			ty(0),
			Term::pi(
				"a",
				v(0),
				Term::pi(
					"b",
					v(1),
					Term::pi(
						"p",
						eq(v(2), v(1), v(0), 0),
						Term::pi(
							"q",
							eq(v(3), v(2), v(1), 0),
							eq(eq(v(4), v(3), v(2), 0), v(1), v(0), 0),
						),
					),
				),
			),
		);
		// ctx [A a b p q]. split p: b := a, p := Refl. split q: the index equation `a = a`
		// is deleted (K); q := Refl. Goal: Equal (Equal A a b) p q.
		let goal = refl(eq(v(4), v(3), v(2), 0), v(1), 0);
		let inner = split("Equal", 0, vec![(0, goal)]);
		let outer = split("Equal", 1, vec![(0, inner)]);
		k.add_def("uip", 0, ty_, lams(&["A", "a", "b", "p", "q"], outer))
			.unwrap();
	});
}

#[test]
fn impossible_cases_are_left_out() {
	run(|| {
		let mut k = Kernel::new();
		// absurd : Equal Nat 0 1 -> Void  (0 and 1 are different constructors)
		k.add_def(
			"absurd",
			0,
			Term::pi("p", eq(nat(), lit(0), lit(1), 0), void()),
			Term::lam("p", split("Equal", 0, vec![])),
		)
		.unwrap();
		// the same for Bool
		let ty_ = Term::pi("p", eq(boolean(), tru(), fls(), 0), void());
		k.add_def(
			"absurd_bool",
			0,
			ty_,
			Term::lam("p", split("Equal", 0, vec![])),
		)
		.unwrap();
		// n = S n has no solution: a variable under its own constructor is a cycle
		let ty_ = Term::pi(
			"n",
			nat(),
			Term::pi("p", eq(nat(), v(0), succ(v(0)), 0), void()),
		);
		k.add_def(
			"no_cycle",
			0,
			ty_,
			lams(&["n", "p"], split("Equal", 0, vec![])),
		)
		.unwrap();
		// Void has no constructors at all
		k.add_def(
			"elim_void",
			0,
			Term::pi("v", void(), nat()),
			Term::lam("v", split("Void", 0, vec![])),
		)
		.unwrap();
		// a case that is possible cannot be left out
		let ty_ = Term::pi("p", eq(nat(), lit(1), lit(1), 0), void());
		fails(
			k.add_def(
				"not_absurd",
				0,
				ty_,
				Term::lam("p", split("Equal", 0, vec![])),
			),
			"missing case",
		);
		// and an impossible one cannot be given a branch
		let ty_ = Term::pi("p", eq(nat(), lit(0), lit(1), 0), void());
		fails(
			k.add_def(
				"with_branch",
				0,
				ty_,
				Term::lam("p", split("Equal", 0, vec![(0, v(0))])),
			),
			"impossible",
		);
	});
}

#[test]
fn undecidable_indices_ask_for_generalizing() {
	run(|| {
		let mut k = Kernel::new();
		k.add_axiom("f", 0, Term::pi("_", nat(), nat()), false)
			.unwrap();
		// Equal Nat (f n) 0: unifying `f n` with 0 is stuck
		let ty_ = Term::pi(
			"n",
			nat(),
			Term::pi("p", eq(nat(), app(g("f"), v(0)), lit(0), 0), void()),
		);
		fails(
			k.add_def(
				"stuck",
				0,
				ty_,
				lams(&["n", "p"], split("Equal", 0, vec![])),
			),
			"Generalize the index",
		);
	});
}

#[test]
fn split_on_sigma_has_one_branch() {
	run(|| {
		let mut k = Kernel::new();
		// swap : (_ : Nat) * Bool -> (_ : Bool) * Nat = \p. split p (a, b) -> (b, a)
		let sig = |a: T, b: T| Term::sigma("_", a, b);
		let ty_ = Term::pi("p", sig(nat(), boolean()), sig(boolean(), nat()));
		// ctx [p a b]
		let body = Term::lam(
			"p",
			split("", 0, vec![(0, Rc::new(Term::Pair(v(0), v(1))))]),
		);
		k.add_def("swap", 0, ty_, body).unwrap();
		let r = app(g("swap"), Rc::new(Term::Pair(lit(3), tru())));
		same(&mut k, &r, &Rc::new(Term::Pair(tru(), lit(3))));
	});
}

#[test]
fn case_eliminator_with_a_motive() {
	run(|| {
		let mut k = Kernel::new();
		// pred : Nat -> Nat via Case with motive \_. Nat
		let case = Rc::new(Term::Case {
			data: "Nat".into(),
			scrut: v(0),
			motive: Term::lam("_", nat()),
			branches: vec![
				Branch {
					ctor: 0,
					body: lit(0),
				},
				Branch {
					ctor: 1,
					body: v(0),
				},
			],
		});
		k.add_def("pred", 0, Term::pi("n", nat(), nat()), Term::lam("n", case))
			.unwrap();
		same(&mut k, &app(g("pred"), lit(5)), &lit(4));
		same(&mut k, &app(g("pred"), lit(0)), &lit(0));

		// sym again, with Case: motive \b' p'. Equal A b' a
		let sym_ty = Term::pi(
			"A",
			ty(0),
			Term::pi(
				"a",
				v(0),
				Term::pi(
					"b",
					v(1),
					Term::pi("p", eq(v(2), v(1), v(0), 0), eq(v(3), v(1), v(2), 0)),
				),
			),
		);
		// ctx [A a b p], the motive binds [b' p']
		let motive = Term::lam("b'", Term::lam("p'", eq(v(5), v(1), v(4), 0)));
		let case = Rc::new(Term::Case {
			data: "Equal".into(),
			scrut: v(0),
			motive,
			branches: vec![Branch {
				ctor: 0,
				body: refl(v(3), v(2), 0),
			}],
		});
		k.add_def("sym_case", 0, sym_ty, lams(&["A", "a", "b", "p"], case))
			.unwrap();

		// a wrong branch is caught
		let wrong = Rc::new(Term::Case {
			data: "Nat".into(),
			scrut: v(0),
			motive: Term::lam("_", boolean()),
			branches: vec![
				Branch {
					ctor: 0,
					body: lit(0),
				},
				Branch {
					ctor: 1,
					body: tru(),
				},
			],
		});
		fails(
			k.add_def(
				"wrong",
				0,
				Term::pi("n", nat(), boolean()),
				Term::lam("n", wrong),
			),
			"type mismatch",
		);
		// a missing branch is caught
		let missing = Rc::new(Term::Case {
			data: "Nat".into(),
			scrut: v(0),
			motive: Term::lam("_", nat()),
			branches: vec![Branch {
				ctor: 0,
				body: lit(0),
			}],
		});
		fails(
			k.add_def(
				"missing",
				0,
				Term::pi("n", nat(), nat()),
				Term::lam("n", missing),
			),
			"exactly one branch",
		);
	});
}

// ------------------------------------------------------------ laziness and folding

#[test]
fn branches_are_lazy() {
	run(|| {
		let mut k = Kernel::new();
		// loop : Nat = loop
		k.add_def("loop", 0, nat(), g("loop")).unwrap();
		// f : Bool -> Nat = \b. split b { False -> loop ; True -> 1 }
		let body = Term::lam("b", split("Bool", 0, vec![(0, g("loop")), (1, lit(1))]));
		k.add_def("f", 0, Term::pi("b", boolean(), nat()), body)
			.unwrap();
		// taking the True branch must not run the zero-field False branch
		same(&mut k, &app(g("f"), tru()), &lit(1));
		// taking the other one loops, and fuel (or the depth guard) stops it
		k.fuel_limit = 20_000;
		k.refuel();
		let r = k.eval(&Env::new(vec![]), &app(g("f"), fls()));
		assert!(r.is_err(), "an infinite computation must be stopped");
	});
}

fn declare_double(k: &mut Kernel) {
	// double : Nat -> Nat = \n. split n { Zero -> 0 ; Succ k -> Succ (Succ (double k)) }
	let succ_branch = succ(succ(app(g("double"), v(0))));
	let body = Term::lam("n", split("Nat", 0, vec![(0, lit(0)), (1, succ_branch)]));
	k.add_def("double", 0, Term::pi("n", nat(), nat()), body)
		.unwrap();
}

#[test]
fn recursive_calls_in_branches_do_not_loop() {
	run(|| {
		let mut k = Kernel::new();
		declare_double(&mut k);
		same(&mut k, &app(g("double"), lit(21)), &lit(42));

		// applied to a variable it is stuck on its case: it stays folded
		let env = Env::new(vec![]).push(super::nbe::var(0));
		let x = k.eval(&env, &app(g("double"), v(0))).unwrap();
		assert!(
			matches!(&*x, Value::Neutral(Head::Global(n, _), _) if &**n == "double"),
			"a stuck recursive call stays folded"
		);
		// quoting it terminates
		let q = k.quote(1, &x).unwrap();
		assert_eq!(q.to_string(), "double #0");
		// same-head shortcut: double x = double x, double x != double y
		k.conv(1, &x, &x.clone()).unwrap();
		let env2 = Env::new(vec![])
			.push(super::nbe::var(0))
			.push(super::nbe::var(1));
		let y = k.eval(&env2, &app(g("double"), v(0))).unwrap();
		assert!(k.conv(2, &x, &y).is_err());
	});
}

#[test]
fn refined_variables_make_stuck_definitions_run() {
	run(|| {
		let mut k = Kernel::new();
		declare_double(&mut k);
		// h : (n : Nat) -> Equal Nat n 2 -> Equal Nat (double n) 4
		//   = \n p. split p { Refl -> Refl Nat 4 }
		// params [Nat, n], index [2]: unifying n with 2 refines n := 2, so `double n` runs to 4
		let ty_ = Term::pi(
			"n",
			nat(),
			Term::pi(
				"p",
				eq(nat(), v(0), lit(2), 0),
				eq(nat(), app(g("double"), v(1)), lit(4), 0),
			),
		);
		let body = lams(
			&["n", "p"],
			split("Equal", 0, vec![(0, refl(nat(), lit(4), 0))]),
		);
		k.add_def("h", 0, ty_, body).unwrap();
	});
}

#[test]
fn eta_for_functions_and_pairs() {
	run(|| {
		let mut k = Kernel::new();
		k.add_axiom("f", 0, Term::pi("_", nat(), nat()), false)
			.unwrap();
		let fty = Term::pi("_", nat(), nat());
		let lhs = Term::lam("x", app(g("f"), v(0)));
		ck(
			&mut k,
			&refl(fty.clone(), lhs.clone(), 0),
			&eq(fty, lhs, g("f"), 0),
		)
		.unwrap();
		// (fst p, snd p) = p
		let sig = Term::sigma("_", nat(), boolean());
		let pair = Rc::new(Term::Pair(
			Rc::new(Term::Fst(v(0))),
			Rc::new(Term::Snd(v(0))),
		));
		let ty_ = Term::pi("p", sig.clone(), eq(sig.clone(), pair, v(0), 0));
		k.add_def(
			"surjective_pairing",
			0,
			ty_,
			Term::lam("p", refl(sig, v(0), 0)),
		)
		.unwrap();
	});
}

#[test]
fn builtin_equality_tests_on_literals() {
	run(|| {
		let mut k = Kernel::new();
		let int = |n: i64| Rc::new(Term::Lit(super::term::Lit::Int(n)));
		ck(
			&mut k,
			&refl(boolean(), tru(), 0),
			&eq(boolean(), prim(Prim::IntEq, int(3), int(3)), tru(), 0),
		)
		.unwrap();
		ck(
			&mut k,
			&refl(boolean(), fls(), 0),
			&eq(boolean(), prim(Prim::IntEq, int(3), int(4)), fls(), 0),
		)
		.unwrap();
		let c = |ch: char| Rc::new(Term::Lit(super::term::Lit::Char(ch)));
		ck(
			&mut k,
			&refl(boolean(), tru(), 0),
			&eq(boolean(), prim(Prim::CharEq, c('a'), c('a')), tru(), 0),
		)
		.unwrap();
	});
}

#[test]
fn ill_typed_terms_are_rejected() {
	run(|| {
		let mut k = Kernel::new();
		fails(ck(&mut k, &lit(1), &boolean()), "type mismatch");
		fails(
			ck(&mut k, &app(lit(1), lit(2)), &nat()),
			"not a function type",
		);
		fails(
			k.add_def("bad", 0, nat(), Term::lam("x", v(0))),
			"lambda cannot have type",
		);
		fails(k.add_def("bad2", 0, lit(3), lit(3)), "not a type");
		fails(ck(&mut k, &g("nope"), &nat()), "unknown definition");
	});
}

// ------------------------------------------------------------ soundness: things that must fail

#[test]
fn refinements_do_not_leak_and_false_theorems_fail() {
	run(|| {
		let mut k = Kernel::new();
		// without a split there is no refinement: a = b is not provable by Refl
		let ty_ = Term::pi("a", nat(), Term::pi("b", nat(), eq(nat(), v(1), v(0), 0)));
		fails(
			k.add_def("bogus", 0, ty_, lams(&["a", "b"], refl(nat(), v(1), 0))),
			"cannot convert",
		);
		assert!(k.refinements.is_empty());

		// n = 0 -> Succ n = 2 is false: the refinement n := 0 gives Succ 0 = 1
		let ty_ = Term::pi(
			"n",
			nat(),
			Term::pi(
				"p",
				eq(nat(), v(0), lit(0), 0),
				eq(nat(), succ(v(1)), lit(2), 0),
			),
		);
		let body = lams(
			&["n", "p"],
			split("Equal", 0, vec![(0, refl(nat(), lit(2), 0))]),
		);
		fails(k.add_def("false1", 0, ty_.clone(), body), "type mismatch");
		assert!(
			k.refinements.is_empty(),
			"a failed branch must not leave refinements behind"
		);
		// ... and the true version is accepted
		let ty_ = Term::pi(
			"n",
			nat(),
			Term::pi(
				"p",
				eq(nat(), v(0), lit(1), 0),
				eq(nat(), succ(v(1)), lit(2), 0),
			),
		);
		let body = lams(
			&["n", "p"],
			split("Equal", 0, vec![(0, refl(nat(), lit(2), 0))]),
		);
		k.add_def("true1", 0, ty_, body).unwrap();

		// a bogus absurd: Equal Nat 1 1 -> Void must not be provable
		let ty_ = Term::pi("p", eq(nat(), lit(1), lit(1), 0), void());
		fails(
			k.add_def(
				"bogus_absurd",
				0,
				ty_,
				Term::lam("p", split("Equal", 0, vec![])),
			),
			"missing case",
		);

		// a split names the wrong data type
		let ty_ = Term::pi("n", nat(), nat());
		fails(
			k.add_def(
				"wrong_data",
				0,
				ty_,
				Term::lam("n", split("Bool", 0, vec![(0, lit(0)), (1, lit(1))])),
			),
			"the split names",
		);

		// the same constructor twice
		let ty_ = Term::pi("b", boolean(), nat());
		fails(
			k.add_def(
				"dup",
				0,
				ty_,
				Term::lam(
					"b",
					split("Bool", 0, vec![(0, lit(0)), (0, lit(1)), (1, lit(2))]),
				),
			),
			"two branches",
		);
	});
}

#[test]
fn nat_poly_conversion_is_not_too_generous() {
	run(|| {
		let mut k = Kernel::new();
		// a + b = a + c is not provable for variables
		let ty_ = Term::pi(
			"a",
			nat(),
			Term::pi(
				"b",
				nat(),
				Term::pi("c", nat(), eq(nat(), add(v(2), v(1)), add(v(2), v(0)), 0)),
			),
		);
		fails(
			k.add_def(
				"cancel",
				0,
				ty_.clone(),
				lams(&["a", "b", "c"], refl(nat(), add(v(2), v(1)), 0)),
			),
			"cannot convert",
		);
		// 2 * a = a + a holds, 2 * a = a + 1 does not
		nat_eq_def(&mut k, "dbl", 1, mul(lit(2), v(0)), add(v(0), v(0))).unwrap();
		fails(
			nat_eq_def(&mut k, "dbl_bad", 1, mul(lit(2), v(0)), add(v(0), lit(1))),
			"cannot convert",
		);
	});
}

#[test]
fn global_heads_compare_levels_up_to_inference() {
	run(|| {
		let mut k = Kernel::new();
		declare_id(&mut k);
		// id.{?0} and id.{2} are the same head once ?0 = 2: conversion records the equation
		// instead of comparing the level arguments structurally
		let a = eval(&mut k, &Term::global("id", vec![Level::meta(0)]));
		let b = eval(&mut k, &Term::global("id", vec![Level::konst(2)]));
		k.conv(0, &a, &b).unwrap();
		let sol = k.solve_levels().unwrap();
		assert_eq!(sol[&0], Level::konst(2));
		// two rigid, different levels are different
		let c = eval(&mut k, &Term::global("id", vec![Level::konst(3)]));
		assert!(k.conv(0, &b, &c).is_err());
		assert!(
			k.constraints.is_empty(),
			"a failed comparison leaves no constraints behind"
		);
	});
}

// ------------------------------------------------------------ dictionaries

#[test]
fn a_recursive_dictionary_is_opaque_except_to_selection() {
	run(|| {
		let mut k = Kernel::new();
		// a one-field record R, with the field `Nat -> Nat`
		let nat_to_nat = Term::pi("_", nat(), nat());
		k.add_data(
			"R",
			0,
			ty(0),
			vec![],
			vec![(
				"Mk".into(),
				Term::pi("f", nat_to_nat.clone(), Term::data("R", vec![])),
			)],
		)
		.unwrap();
		// sel : R -> Nat -> Nat = \d. split d { Mk f -> f }
		let sel_ty = Term::pi("d", Term::data("R", vec![]), nat_to_nat.clone());
		k.add_def(
			"sel",
			0,
			sel_ty,
			Term::lam("d", split("R", 0, vec![(0, v(0))])),
		)
		.unwrap();
		// d : R = Mk (\n. split n { 0 -> 0 ; S k -> sel d k })   (it refers to itself)
		let field = Term::lam(
			"n",
			split(
				"Nat",
				0,
				vec![(0, lit(0)), (1, apps(g("sel"), vec![g("d"), v(0)]))],
			),
		);
		let body = app(Term::con("R", 0, vec![]), field);
		k.add_def_with("d", 0, Term::data("R", vec![]), body, true)
			.unwrap();
		// selection unfolds it: sel d 3 computes (through three recursive selections)
		same(&mut k, &apps(g("sel"), vec![g("d"), lit(3)]), &lit(0));
		// ordinary forcing does not: the dictionary stays a neutral global, so a traversal ends
		let dv = eval(&mut k, &g("d"));
		assert!(matches!(&*dv, Value::Neutral(Head::Global(n, _), _) if &**n == "d"));
		let q = k.quote(0, &dv).unwrap();
		assert_eq!(q.to_string(), "d");
		// under a binder, with a variable argument: still terminates
		let env = Env::new(vec![]).push(super::nbe::var(0));
		let x = k.eval(&env, &apps(g("sel"), vec![g("d"), v(0)])).unwrap();
		k.quote(1, &x).unwrap();
	});
}

#[test]
fn open_levels_resolve_transitively() {
	use super::level::solve_open;
	// a <= b, b <= a (equal), b <= 0: both are 0, however the solutions were reached
	let le = |a: Level, b: Level| LevelConstraint {
		lhs: a,
		rhs: b,
		why: String::new(),
	};
	let cs = vec![
		le(Level::meta(0), Level::meta(1)),
		le(Level::meta(1), Level::meta(0)),
		le(Level::konst(0), Level::meta(0)),
		le(Level::meta(0), Level::konst(0)),
	];
	let s = solve_open(&cs).unwrap();
	for m in [0u32, 1] {
		let l = s
			.get(&m)
			.cloned()
			.unwrap_or_else(|| Level::meta(m))
			.subst_solved(&s);
		assert!(l.leq_rigid(&Level::zero()), "?{m} is 0");
	}
}

fn lc(lhs: Level, rhs: Level) -> LevelConstraint {
	LevelConstraint {
		lhs,
		rhs,
		why: String::new(),
	}
}

/// the solution of variable `m`, with everything solved substituted
fn solved(sol: &std::collections::HashMap<u32, Level>, m: u32) -> Level {
	let mut l = Level::meta(m);
	for _ in 0..=sol.len() {
		l = l.subst_solved(sol);
	}
	l
}

#[test]
fn equal_open_levels_are_one_level() {
	use super::level::solve_open;
	// ?0 = ?1 and nothing bounds them: both stay free, and are the same variable
	let cs = [lc(Level::meta(0), Level::meta(1)), lc(Level::meta(1), Level::meta(0))];
	let sol = solve_open(&cs).unwrap();
	assert_eq!(solved(&sol, 0), solved(&sol, 1));
	assert_eq!(solved(&sol, 0).metas().len(), 1, "one free variable stands for both");
	// a bound on either is a bound on both
	let mut with_bound = cs.to_vec();
	with_bound.push(lc(Level::konst(2), Level::meta(1)));
	let sol = solve_open(&with_bound).unwrap();
	assert_eq!(solved(&sol, 0), Level::konst(2));
	assert_eq!(solved(&sol, 1), Level::konst(2));
	// an offset is not equality: ?0 <= ?1 and ?1 + 1 <= ?0 cannot both hold
	let cs = [
		lc(Level::meta(0), Level::meta(1)),
		lc(Level::meta(1), Level::meta(0)),
		lc(Level::meta(1).add(1), Level::meta(0)),
	];
	assert!(solve_open(&cs).is_err(), "a level cannot be larger than itself");
	// a rigid bound above two equal variables
	let cs = [
		lc(Level::meta(0), Level::meta(1)),
		lc(Level::meta(1), Level::meta(0)),
		lc(Level::meta(0), Level::konst(3)),
		lc(Level::konst(5), Level::meta(1)),
	];
	assert!(solve_open(&cs).is_err(), "5 <= ?1 = ?0 <= 3 is impossible");
}

#[test]
fn a_long_run_of_equal_open_levels_solves() {
	use super::level::solve_open;
	// what a string literal of n characters produces: a ?i = ?(i+1) for each, one bound at the end
	let n = 3000u32;
	let mut cs = Vec::new();
	for i in 0..n {
		cs.push(lc(Level::meta(i), Level::meta(i + 1)));
		cs.push(lc(Level::meta(i + 1), Level::meta(i)));
	}
	cs.push(lc(Level::konst(1), Level::meta(n)));
	let sol = solve_open(&cs).unwrap();
	for m in [0, 1, n / 2, n] {
		assert_eq!(solved(&sol, m), Level::konst(1), "?{m}");
	}
}
