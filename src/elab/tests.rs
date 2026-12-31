// hope to god i didnt miss anything

use super::Elab;
use crate::parser::{SourceRegistry, parse};

fn run(f: impl FnOnce() + Send + 'static) {
	std::thread::Builder::new()
		.stack_size(256 << 20)
		.spawn(f)
		.unwrap()
		.join()
		.unwrap();
}

fn elab(src: &str) -> Elab {
	let mut reg = SourceRegistry::new();
	let id = reg.add("test.iota", src.to_string());
	let prog = match parse(&mut reg, id, false) {
		Ok(p) => p,
		Err(ds) => panic!(
			"parse failed: {:?}",
			ds.iter().map(|d| &d.message).collect::<Vec<_>>()
		),
	};
	let mut e = Elab::new();
	e.elab_program(&prog);
	e
}

fn ok(src: &str) -> Elab {
	let e = elab(src);
	assert!(
		e.errors.is_empty(),
		"unexpected errors: {:#?}",
		e.errors.iter().map(|x| &x.msg).collect::<Vec<_>>()
	);
	e
}

fn fails(src: &str, needle: &str) {
	let mut reg = SourceRegistry::new();
	let id = reg.add("test.iota", src.to_string());
	let prog = match parse(&mut reg, id, false) {
		Ok(p) => p,
		Err(ds) => {
			let all: Vec<String> = ds.iter().map(|d| d.message.clone()).collect();
			assert!(
				all.iter().any(|m| m.contains(needle)),
				"expected {needle:?} in parse errors {all:#?}"
			);
			return;
		}
	};
	let mut e = Elab::new();
	e.elab_program(&prog);
	assert!(
		!e.errors.is_empty(),
		"expected an error containing {needle:?}, but everything elaborated"
	);
	let all: Vec<String> = e
		.errors
		.iter()
		.map(|x| format!("{} {}", x.msg, x.help.clone().unwrap_or_default()))
		.collect();
	assert!(
		all.iter().any(|m| m.contains(needle)),
		"expected {needle:?} in {all:#?}"
	);
}

fn nlevels(e: &Elab, name: &str) -> u32 {
	e.k.globals
		.get(name)
		.unwrap_or_else(|| panic!("`{name}` is not in the kernel"))
		.nlevels
}

fn has(e: &Elab, name: &str) -> bool {
	e.k.globals.contains_key(name)
}

#[test]
fn identity_with_an_implicit_type_parameter() {
	run(|| {
		let e = ok("module Main |=\n\
			let id : [a : Type] -> a -> a\n    = @ x -> x ;\n;\n\
			let n\n    : Nat\n    = id 3\n;\n\
			let b\n    : Bool\n    = id Bool:True\n;\n");
		// `a` is a universe-polymorphic implicit parameter: one level parameter
		assert_eq!(nlevels(&e, "Main:id"), 1);
		assert!(has(&e, "Main:n") && has(&e, "Main:b"));
		// `id 3` at expected type Nat makes the literal a Nat (the expected type is propagated)
		let body = e.k.globals["Main:n"].body.clone().unwrap().to_string();
		assert!(body.contains("id") && body.contains('3'), "{body}");
	});
}

#[test]
fn number_literals_are_int_unless_a_nat_is_expected() {
	run(|| {
		let e = ok("module Main |=\n\
			let i\n    : Int\n    = 5\n;\n\
			let n\n    : Nat\n    = 5\n;\n");
		assert!(has(&e, "Main:i") && has(&e, "Main:n"));
		fails(
			"module Main |=\nlet n\n    : Nat\n    = -1\n;\n",
			"negative",
		);
		fails(
			"module Main |=\nlet b\n    : Bool\n    = 5\n;\n",
			"type mismatch",
		);
	});
}

#[test]
fn higher_order_pattern_unification() {
	run(|| {
		ok("module Main |=\n\
			let app : [a : Type] -> [b : Type] -> (a -> b) -> a -> b\n    = @ f, x -> f x ;\n;\n\
			let compose : [a : Type] -> [b : Type] -> [c : Type] -> (b -> c) -> (a -> b) -> a -> c\n    = @ f, g, x -> f (g x) ;\n;\n\
			let r\n    : Nat\n    = app Nat:Succ 1\n;\n\
			let s\n    : Nat\n    = compose Nat:Succ Nat:Succ 1\n;\n");
	});
}

#[test]
fn first_order_approximation_against_a_rigid_head() {
	run(|| {
		// wrap 1 : ?f ?a  against  List Nat: ?f := List, ?a := Nat
		ok("module Main |=\n\
			let List : (a : Type) -> Type\n    = Nil + Cons\n& Nil : List a\n& Cons : (a * List a) -> List a\n;\n\
			let wrap : [f : Type -> Type] -> [a : Type] -> a -> f a\n    = _\n;\n\
			let w\n    : List Nat\n    = wrap 1\n;\n");
	});
}

#[test]
fn universe_polymorphism_and_levels() {
	run(|| {
		let e = ok("module Main |=\n\
			let id : [a : Type] -> a -> a\n    = @ x -> x ;\n;\n\
			let u0\n    : Type 0\n    = id Nat\n;\n\
			let u1\n    : Type 1\n    = id (Type 0)\n;\n\
			let t1\n    : Type 1\n    = Type 0\n;\n");
		assert_eq!(nlevels(&e, "Main:id"), 1);
		// levels that occur only in a body default to 0: u0 is not polymorphic
		assert_eq!(nlevels(&e, "Main:u0"), 0);
		// there is no Type : Type
		fails(
			"module Main |=\nlet bad\n    : Type 0\n    = Type 0\n;\n",
			"universe level",
		);
		fails(
			"module Main |=\nlet bad\n    : Type 1\n    = Type 1\n;\n",
			"universe level",
		);
	});
}

#[test]
fn type_n_literal_and_bare_type() {
	run(|| {
		let e = ok("module Main |=\n\
			let f : [a : Type] -> a -> Type 0\n    = @ x -> Nat ;\n;\n\
			let g\n    : Type 2\n    = Type 1\n;\n");
		assert_eq!(nlevels(&e, "Main:f"), 1);
	});
}

#[test]
fn ring_laws_need_no_proof() {
	run(|| {
		let e = ok("module Main |=\n\
			let add_comm : [a : Nat] -> [b : Nat] -> Equal Nat (Nat:add a b) (Nat:add b a)\n    = Equal:Refl\n;\n\
			let mul_comm : [a : Nat] -> [b : Nat] -> Equal Nat (Nat:mul a b) (Nat:mul b a)\n    = Equal:Refl\n;\n\
			let distrib : [a : Nat] -> [b : Nat] -> [c : Nat] -> Equal Nat (Nat:mul a (Nat:add b c)) (Nat:add (Nat:mul a b) (Nat:mul a c))\n    = Equal:Refl\n;\n\
			let one_plus_one\n    : Equal Nat (Nat:add 1 1) 2\n    = Equal:Refl\n;\n");
		assert!(has(&e, "Main:add_comm") && has(&e, "Main:distrib"));
		// a, b, c were inferred to be Nats from their use; they are erased implicit binders
		let ty = e.k.globals["Main:add_comm"].ty.to_string();
		assert!(ty.contains("Nat"), "{ty}");
		// but a false equation is rejected
		fails(
			"module Main |=\nlet bad : [a : Nat] -> [b : Nat] -> Equal Nat (Nat:add a b) (Nat:mul a b)\n    = Equal:Refl\n;\n",
			"type mismatch",
		);
	});
}

const VEC: &str =
	"let Vec : (n : Nat) -> (a : Type) -> Type\n    = Nil + Cons\n& Nil : Vec 0 a\n& Cons : (a * Vec n a) -> Vec (Nat:Succ n) a\n;\n";

#[test]
fn indexed_family_with_implicit_index() {
	run(|| {
		let e = ok(&format!(
			"module Main |=\n{VEC}\
			let v0\n    : Vec 0 Nat\n    = Vec:Nil\n;\n\
			let v2\n    : Vec 2 Nat\n    = Vec:Cons (1 * Vec:Cons (2 * Vec:Nil))\n;\n"
		));
		// the index is position 0, the element type a parameter, in this order
		let d = &e.k.datas["Main:Vec"];
		assert_eq!(d.mask, vec![false, true]);
		assert_eq!(d.ctors.len(), 2);
		// `n` in `Cons` is an auto-bound erased implicit field, then the one explicit field
		assert_eq!(d.ctors[1].nfields, 2);
		assert_eq!(d.ctors[0].nfields, 0);
		// the length is checked
		fails(
			&format!(
				"module Main |=\n{VEC}let bad\n    : Vec 3 Nat\n    = Vec:Cons (1 * Vec:Nil)\n;\n"
			),
			"type mismatch",
		);
		fails(
			&format!("module Main |=\n{VEC}let bad\n    : Vec 1 Nat\n    = Vec:Nil\n;\n"),
			"type mismatch",
		);
	});
}

#[test]
fn dependent_function_types() {
	run(|| {
		ok(&format!(
			"module Main |=\n{VEC}\
			let same\n    : (n : Nat) -> Vec n Nat -> Vec n Nat\n    = @ n, v -> v ;\n;\n\
			let r\n    : Vec 1 Nat\n    = same 1 (Vec:Cons (7 * Vec:Nil))\n;\n"
		));
	});
}

#[test]
fn data_types_with_parameters_and_recursion() {
	run(|| {
		let e = ok("module Main |=\n\
			let List : (a : Type) -> Type\n    = Nil + Cons\n& Nil : List a\n& Cons : (a * List a) -> List a\n;\n\
			let Maybe : (a : Type) -> Type\n    = Val + None\n& Val : a -> Maybe a\n& None : Maybe a\n;\n\
			let xs\n    : List Nat\n    = List:Cons (1 * List:Cons (2 * List:Nil))\n;\n\
			let m\n    : Maybe Bool\n    = Maybe:Val Bool:True\n;\n\
			let n\n    : Maybe Bool\n    = Maybe:None\n;\n");
		assert_eq!(e.k.datas["Main:List"].mask, vec![true]);
		// the element type lives in the universe of the family: one level parameter
		assert_eq!(e.k.datas["Main:List"].nlevels, 1);
		assert_eq!(e.k.datas["Main:Maybe"].ctors.len(), 2);
		// a list of the wrong element type
		fails(
			"module Main |=\nlet List : (a : Type) -> Type\n    = Nil + Cons\n& Nil : List a\n& Cons : (a * List a) -> List a\n;\n\
			let bad\n    : List Bool\n    = List:Cons (1 * List:Nil)\n;\n",
			"type mismatch",
		);
	});
}

#[test]
fn aliases_and_type_level_names() {
	run(|| {
		let e = ok("module Main |=\n\
			let Pair : (a : Type) -> (b : Type) -> Type = @a, b -> a * b; ;\n\
			let Name : Type = Nat;\n\
			let p\n    : Pair Nat Bool\n    = 1 * Bool:True\n;\n\
			let n\n    : Name\n    = 4\n;\n\
			let t\n    : Type 0\n    = Nat * Bool\n;\n");
		// an alias is a definition that unfolds, not a data type
		assert!(!e.k.datas.contains_key("Main:Pair") && has(&e, "Main:Pair"));
		// the product is a pair where a term is expected, a type where a type is
		fails(
			"module Main |=\nlet bad\n    : Nat * Bool\n    = 1\n;\n",
			"type mismatch",
		);
	});
}

#[test]
fn recursion_is_monomorphic_and_resolves_to_the_global() {
	run(|| {
		let e = ok("module Main |=\n\
			let forever : [a : Type] -> a\n    = forever\n;\n\
			let spin\n    : Nat\n    = spin\n;\n");
		let d = &e.k.globals["Main:forever"];
		assert_eq!(d.nlevels, 1);
		assert_eq!(d.arity, 1);
		// the self reference became the global applied to the type parameter
		let body = d.body.clone().unwrap().to_string();
		assert!(
			body.contains("Main:forever") && body.contains("a"),
			"{body}"
		);
	});
}

#[test]
fn items_are_order_independent() {
	run(|| {
		ok("module Main |=\n\
			let later\n    : Nat\n    = early\n;\n\
			let early\n    : Nat\n    = 7\n;\n\
			let uses_type\n    : Box Nat\n    = Box:MkBox 3\n;\n\
			let Box : (a : Type) -> Type\n    = MkBox\n& MkBox : a -> Box a\n;\n");
	});
}

#[test]
fn externs_become_axioms() {
	run(|| {
		let e = ok("module Main |=\nlet ext : [a : Type] -> a -> Nat\n    = _\n;\n\
			let use_it\n    : Nat\n    = ext Bool:True\n;\n");
		assert!(e.k.globals["Main:ext"].body.is_none());
		assert_eq!(nlevels(&e, "Main:ext"), 1);
	});
}

#[test]
fn elaboration_errors() {
	run(|| {
		fails(
			"module Main |=\nlet x\n    : Nat\n    = nope\n;\n",
			"unbound name `nope`",
		);
		fails(
			"module Main |=\nlet x\n    : Nat\n    = Bool:True\n;\n",
			"type mismatch",
		);
		fails(
			"module Main |=\nlet x\n    : Nat\n    = 1 2\n;\n",
			"too many arguments",
		);
		// an infinite type
		fails(
			"module Main |=\nlet w\n    : Nat\n    = @ x -> x x ;\n;\n",
			"infinite type",
		);
		// an argument that cannot be inferred
		fails(
			"module Main |=\nlet e\n    : Nat\n    = (@ x -> x ;) _\n;\n",
			"cannot infer",
		);
		// a name defined twice
		fails(
			"module Main |=\nlet x\n    : Nat\n    = 1\n;\nlet x\n    : Nat\n    = 2\n;\n",
			"already defined",
		);
		// a constructor result of the wrong family
		fails(
			"module Main |=\nlet T : (a : Type) -> Type\n    = A + B\n& A : T a\n& B : Nat\n;\n",
			"must be `T`",
		);
		// two constructors with several fields
		fails("module Main |=\nlet T : Type\n    = A\n& A : Nat -> Nat -> T\n;\n", "one field");
	});
}

#[test]
fn the_kernel_has_the_last_word() {
	run(|| {
		// every accepted definition is in the kernel with its elaborated, closed term
		let e = ok("module Main |=\nlet k : [a : Type] -> [b : Type] -> a -> b -> a\n    = @ x, y -> x ;\n;\n");
		let d = &e.k.globals["Main:k"];
		assert_eq!(d.arity, 4);
	});
}

mod unifier {
	use super::run;
	use crate::dtt::check::Ctx;
	use crate::dtt::level::{Level, LevelConstraint, solve_open};
	use crate::dtt::nbe::{Elim, Head, V, Value, lit_nat, var};
	use crate::dtt::term::{Prim, Qty};
	use crate::elab::{Elab, ErrKind};
	use std::rc::Rc;

	fn nat(e: &mut Elab) -> V {
		e.eval_closed(&crate::dtt::term::Term::data("Nat", vec![]))
			.unwrap()
	}

	/// a context `x y : Nat`
	fn xy(e: &mut Elab) -> Ctx {
		let n = nat(e);
		Ctx::new(vec![])
			.bind("x", n.clone(), Qty::Many)
			.bind("y", n, Qty::Many)
	}

	fn succ(e: &mut Elab, v: V) -> V {
		e.k.mk_con(&"Nat".into(), 1, vec![], vec![v]).unwrap()
	}

	fn meta_app(id: usize, args: Vec<V>) -> V {
		Rc::new(Value::Neutral(
			Head::Meta(id),
			args.into_iter().map(Elim::App).collect(),
		))
	}

	#[test]
	fn miller_pattern_is_solved_by_abstraction() {
		run(|| {
			let mut e = Elab::new();
			let cx = xy(&mut e);
			let (_, m) = e.fresh_meta(&cx); // ?m x y
			// ?m x y =?= y + x   gives   ?m := \x y. y + x
			let rhs = e.k.prim(Prim::NatAdd, var(1), var(0)).unwrap();
			e.unify(2, &m, &rhs).unwrap();
			let solved = e.k.force(&m).unwrap();
			assert!(e.k.try_conv(2, &solved, &rhs));
			// applied to other arguments the solution computes
			let nm = e.k.metas.len() - 1;
			let sol = e.k.metas[nm].sol.clone().unwrap();
			let a = e.k.apply(&sol, lit_nat(1u32)).unwrap();
			let r = e.k.apply(&a, lit_nat(2u32)).unwrap(); // x := 1, y := 2: y + x
			assert!(e.k.try_conv(0, &r, &lit_nat(3u32)));
		});
	}

	#[test]
	fn scope_escape_and_occurs_check() {
		run(|| {
			let mut e = Elab::new();
			let cx = xy(&mut e);
			// ?m x =?= y: y is not in the spine
			let n = nat(&mut e);
			let cx1 = Ctx::new(vec![]).bind("x", n, Qty::Many);
			let (_, m) = e.fresh_meta(&cx1); // ?m x
			let err = e.unify(2, &m, &var(1)).unwrap_err();
			assert_eq!(err.kind, ErrKind::Scope);
			// ?k =?= Succ ?k
			let (_, k) = e.fresh_meta(&Ctx::new(vec![]));
			let sk = succ(&mut e, k.clone());
			let err = e.unify(0, &k, &sk).unwrap_err();
			assert_eq!(err.kind, ErrKind::Occurs);
			let _ = cx;
		});
	}

	#[test]
	fn pruning_removes_out_of_scope_arguments() {
		run(|| {
			let mut e = Elab::new();
			let cx2 = xy(&mut e);
			let (_, nv) = e.fresh_meta(&cx2); // ?n x y
			let n = nat(&mut e);
			let cx1 = Ctx::new(vec![]).bind("x", n, Qty::Many);
			let (_, mv) = e.fresh_meta(&cx1); // ?m x
			let nid = e.k.metas.len() - 2;
			// ?m x =?= Succ (?n x y): y is out of scope, so ?n is pruned to a meta of x alone
			let rhs = succ(&mut e, nv.clone());
			e.unify(2, &mv, &rhs).unwrap();
			assert!(
				e.k.metas[nid].sol.is_some(),
				"?n was pruned (solved in terms of a new metavariable)"
			);
			let forced = e.k.force(&nv).unwrap();
			// what is left is a metavariable applied to x only
			match &*forced {
				Value::Neutral(Head::Meta(_), sp) => assert_eq!(sp.len(), 1),
				_ => panic!("expected a metavariable applied to x"),
			}
		});
	}

	#[test]
	fn arithmetic_cancellation() {
		run(|| {
			let mut e = Elab::new();
			let cx = Ctx::new(vec![]);
			// Succ ?n =?= 3
			let (_, n) = e.fresh_meta(&cx);
			let sn = succ(&mut e, n.clone());
			e.unify(0, &sn, &lit_nat(3u32)).unwrap();
			let f = e.k.force(&n).unwrap();
			assert!(e.k.try_conv(0, &f, &lit_nat(2u32)));
			// ?m + 2 =?= 5
			let (_, m) = e.fresh_meta(&cx);
			let sum = e.k.prim(Prim::NatAdd, m.clone(), lit_nat(2u32)).unwrap();
			e.unify(0, &sum, &lit_nat(5u32)).unwrap();
			let f = e.k.force(&m).unwrap();
			assert!(e.k.try_conv(0, &f, &lit_nat(3u32)));
			// Succ ?p =?= 0 has no solution
			let (_, p) = e.fresh_meta(&cx);
			let sp = succ(&mut e, p);
			assert!(e.unify(0, &sp, &lit_nat(0u32)).is_err());
		});
	}

	#[test]
	fn offset_arithmetic_cancels_shared_terms() {
		run(|| {
			let mut e = Elab::new();
			let nt = nat(&mut e);
			let cx = Ctx::new(vec![]).bind("k", nt, Qty::Many);
			let k = var(0);
			// ?n + 1 =?= Succ k  ==>  ?n = k
			let (_, n) = e.fresh_meta(&cx);
			let sum = e.k.prim(Prim::NatAdd, n.clone(), lit_nat(1u32)).unwrap();
			let sk = succ(&mut e, k.clone());
			e.unify(1, &sum, &sk).unwrap();
			let f = e.k.force(&n).unwrap();
			assert!(e.k.try_conv(1, &f, &k));
			// ?m + 2 =?= k + 3  ==>  ?m = k + 1
			let (_, m) = e.fresh_meta(&cx);
			let l = e.k.prim(Prim::NatAdd, m.clone(), lit_nat(2u32)).unwrap();
			let r = e.k.prim(Prim::NatAdd, k.clone(), lit_nat(3u32)).unwrap();
			e.unify(1, &l, &r).unwrap();
			let f = e.k.force(&m).unwrap();
			let want = e.k.prim(Prim::NatAdd, k.clone(), lit_nat(1u32)).unwrap();
			assert!(e.k.try_conv(1, &f, &want));
			// ?p + 1 =?= 0 has no solution
			let (_, p) = e.fresh_meta(&cx);
			let s1 = e.k.prim(Prim::NatAdd, p, lit_nat(1u32)).unwrap();
			assert!(e.unify(1, &s1, &lit_nat(0u32)).is_err());
		});
	}

	#[test]
	fn first_order_approximation_is_not_used_against_a_flexible_head() {
		run(|| {
			let mut e = Elab::new();
			let cx = Ctx::new(vec![]);
			let (_, a) = e.fresh_meta(&cx);
			let (_, b) = e.fresh_meta(&cx);
			let (f, g) = (e.k.metas.len(), e.k.metas.len() + 1);
			e.k.metas.push(crate::dtt::MetaEntry {
				ty: Rc::new(Value::Type(Level::zero())),
				sol: None,
			});
			e.k.metas.push(crate::dtt::MetaEntry {
				ty: Rc::new(Value::Type(Level::zero())),
				sol: None,
			});
			e.meta_spans.push(None);
			e.meta_spans.push(None);
			// ?f ?a =?= ?g ?b is undecided: nothing may be solved, in particular ?f is not
			// forced to the identity
			let (lhs, rhs) = (meta_app(f, vec![a]), meta_app(g, vec![b]));
			e.unify(0, &lhs, &rhs).unwrap();
			assert!(e.k.metas[f].sol.is_none() && e.k.metas[g].sol.is_none());
			assert_eq!(e.postponed.len(), 1);
			// against a rigid head it is decided: ?f ?a =?= List Nat
			let n = nat(&mut e);
			let list = Rc::new(Value::Data("List".into(), vec![], vec![n.clone()]));
			let (h, c) = (e.k.metas.len(), e.k.metas.len() + 1);
			let _ = c;
			e.k.metas.push(crate::dtt::MetaEntry {
				ty: Rc::new(Value::Type(Level::zero())),
				sol: None,
			});
			e.meta_spans.push(None);
			let (_, a2) = e.fresh_meta(&cx);
			let lhs = meta_app(h, vec![a2.clone()]);
			e.unify(0, &lhs, &list).unwrap();
			let fa = e.k.force(&a2).unwrap();
			assert!(e.k.try_conv(0, &fa, &n), "?a := Nat");
			assert!(e.k.metas[h].sol.is_some(), "?f := List");
		});
	}

	#[test]
	fn a_refined_variable_in_a_spine_is_still_a_variable() {
		run(|| {
			let mut e = Elab::new();
			let cx = xy(&mut e);
			let (_, m) = e.fresh_meta(&cx); // ?m x y
			// a split branch refined x := 3; the spine, read as written, is still a pattern
			e.k.refinements.push((0, lit_nat(3u32)));
			let rhs = var(1);
			e.unify(2, &m, &rhs).unwrap();
			assert!(
				e.postponed.is_empty(),
				"the spine was accepted as a pattern, not postponed"
			);
			assert!(e.k.metas.last().unwrap().sol.is_some());
			e.k.refinements.clear();
		});
	}

	#[test]
	fn speculative_unification_can_be_undone() {
		run(|| {
			let mut e = Elab::new();
			let cx = Ctx::new(vec![]);
			let (_, a) = e.fresh_meta(&cx);
			let mark = e.mark();
			e.unify(0, &a, &lit_nat(4u32)).unwrap();
			assert!(e.k.metas.last().unwrap().sol.is_some());
			e.rollback(mark);
			assert!(e.k.metas.last().unwrap().sol.is_none());
		});
	}

	fn le(a: Level, b: Level) -> LevelConstraint {
		LevelConstraint {
			lhs: a,
			rhs: b,
			why: String::new(),
		}
	}

	#[test]
	fn bounded_levels_take_their_least_solution_free_ones_stay_free() {
		// a <= m: m := a, with a free
		let s = solve_open(&[le(Level::meta(0), Level::meta(1))]).unwrap();
		assert_eq!(s.get(&1), Some(&Level::meta(0)));
		assert!(!s.contains_key(&0), "a is free");
		// 1 <= m, m + 1 <= n
		let s = solve_open(&[
			le(Level::konst(1), Level::meta(0)),
			le(Level::meta(0).add(1), Level::meta(1)),
		])
		.unwrap();
		assert_eq!(s[&0], Level::konst(1));
		assert_eq!(s[&1], Level::konst(2));
		// m <= 3 with nothing else: m := 0
		let s = solve_open(&[le(Level::meta(0), Level::konst(3))]).unwrap();
		assert_eq!(s.get(&0), Some(&Level::zero()));
		// equal free variables are one parameter: a <= b and b <= a
		let s = solve_open(&[
			le(Level::meta(0), Level::meta(1)),
			le(Level::meta(1), Level::meta(0)),
		])
		.unwrap();
		let a = s.get(&0).cloned().unwrap_or_else(|| Level::meta(0));
		let b = s.get(&1).cloned().unwrap_or_else(|| Level::meta(1));
		let (ra, rb) = (a.subst_solved(&s), b.subst_solved(&s));
		assert!(
			ra.leq_rigid(&rb) && rb.leq_rigid(&ra),
			"a and b are the same level"
		);
		// a cycle with a strict step has no solution
		assert!(solve_open(&[le(Level::meta(0).add(1), Level::meta(0))]).is_err());
		// a parameter is rigid
		assert!(solve_open(&[le(Level::param(0).add(1), Level::param(0))]).is_err());
	}
}

#[test]
fn a_failed_item_leaves_nothing_behind() {
	run(|| {
		let e = elab(
			"module Main |=\n\
			let good\n    : Nat\n    = 1\n;\n\
			let bad\n    : Nat\n    = Bool:True\n;\n\
			let Broken : Type\n    = A\n& A : Nat\n;\n\
			let after\n    : Nat\n    = good\n;\n",
		);
		assert_eq!(
			e.errors.len(),
			2,
			"{:?}",
			e.errors.iter().map(|x| &x.msg).collect::<Vec<_>>()
		);
		assert!(has(&e, "Main:good") && has(&e, "Main:after"));
		assert!(!has(&e, "Main:bad") && !e.k.datas.contains_key("Main:Broken"));
		assert!(!e.globals.contains_key("Broken") && !e.globals.contains_key("Main:bad"));
		// and the kernel's transient state is clean
		assert!(e.k.constraints.is_empty() && e.k.refinements.is_empty() && !e.k.open_levels);
	});
}

#[test]
fn the_prelude_elaborates() {
	run(|| {
		let src = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/prelude/mod.iota"))
			.unwrap();
		let mut reg = SourceRegistry::new();
		let id = reg.add("prelude/mod.iota", src);
		let prog = parse(&mut reg, id, false).expect("the prelude parses");
		let mut e = Elab::new();
		e.elab_program(&prog);
		let msgs: Vec<&String> = e.errors.iter().map(|x| &x.msg).collect();
		assert!(e.errors.is_empty(), "the Prelude has errors: {msgs:#?}");
		// the classes, instances and definitions are all in the kernel
		assert!(e.classes.len() >= 13, "{} classes", e.classes.len());
		assert!(e.instances.values().map(|v| v.len()).sum::<usize>() >= 82);
		assert!(e.k.globals.len() >= 290);
	});
}

#[test]
#[ignore]
fn elab_survey() {
	run(|| {
		let src = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/prelude/mod.iota"))
			.unwrap();
		let mut reg = SourceRegistry::new();
		let id = reg.add("prelude/mod.iota", src);
		let prog = parse(&mut reg, id, false).expect("the prelude parses");
		let total = match &prog.0[0].item {
			crate::parser::TopLevel::Module(_, body) => body.len(),
			_ => 0,
		};
		let mut e = Elab::new();
		e.elab_program(&prog);
		let mut groups: std::collections::BTreeMap<String, usize> = Default::default();
		for er in &e.errors {
			let key: String = er.msg.chars().take(70).collect();
			*groups.entry(key).or_default() += 1;
		}
		let src2 =
			std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/prelude/mod.iota"))
				.unwrap();
		for er in &e.errors {
			if er.msg.contains("converge")
				|| er.msg.contains("nested too")
				|| er.msg.contains("hash_mix")
				|| er.msg.contains("local")
				|| er.msg.contains("cannot infer")
				|| er.msg.contains("kernel")
			{
				let line = er
					.span
					.map(|sp| src2[..sp.start.min(src2.len())].matches('\n').count() + 1);
				let text = line.and_then(|l| src2.lines().nth(l - 1)).unwrap_or("");
				println!(
					"  line {:?}: {} | {}",
					line,
					er.msg.chars().take(400).collect::<String>(),
					text.trim()
				);
			}
		}
		let defs = e.k.globals.len();
		println!(
			"{} items, {} errors, {} kernel globals",
			total,
			e.errors.len(),
			defs
		);
		let mut v: Vec<_> = groups.into_iter().collect();
		v.sort_by(|a, b| b.1.cmp(&a.1));
		for (m, n) in v.iter().take(25) {
			println!("{n:4}  {m}");
		}
	});
}

mod matching {
	use super::*;

	const VEC: &str =
		"let Vec : (n : Nat) -> (a : Type) -> Type\n    = Nil + Cons\n& Nil : Vec 0 a\n& Cons : (a * Vec n a) -> Vec (Nat:Succ n) a\n;\n";
	const LIST: &str = "let List : (a : Type) -> Type\n    = Nil + Cons\n& Nil : List a\n& Cons : (a * List a) -> List a\n;\n";

	fn m(body: &str) -> String {
		format!("module Main |=\n{body}")
	}

	#[test]
	fn append_on_an_indexed_family() {
		run(|| {
			let e = ok(&m(&format!(
				"{VEC}\
				let append : [a : Type] -> [n : Nat] -> [k : Nat] -> Vec n a -> Vec k a -> Vec (Nat:add n k) a\n    = @\n        ? Vec:Nil, ys -> ys\n        ? Vec:Cons (x * xs), ys -> Vec:Cons (x * append xs ys)\n    ;\n;\n\
				let two\n    : Vec 2 Nat\n    = append (Vec:Cons (1 * Vec:Nil)) (Vec:Cons (2 * Vec:Nil))\n;\n"
			)));
			// the kernel re-checked the Split tree
			let body = e.k.globals["Main:append"].body.clone().unwrap().to_string();
			assert!(body.contains("split"), "{body}");
			assert_eq!(e.k.globals["Main:append"].arity, 5);
		});
	}

	#[test]
	fn the_goal_is_refined_in_each_branch() {
		run(|| {
			// the result type mentions `n`: in the Nil branch it is Vec 0 a, in Cons Vec (S k) a
			ok(&m(&format!(
				"{VEC}\
				let id_vec : [a : Type] -> [n : Nat] -> Vec n a -> Vec n a\n    = @\n        ? Vec:Nil -> Vec:Nil\n        ? Vec:Cons (x * xs) -> Vec:Cons (x * id_vec xs)\n    ;\n;\n"
			)));
			// a wrong branch is rejected by the refined goal
			fails(
				&m(&format!(
					"{VEC}\
					let bad : [a : Type] -> [n : Nat] -> Vec n a -> Vec n a\n    = @\n        ? Vec:Nil -> Vec:Nil\n        ? Vec:Cons (x * xs) -> xs\n    ;\n;\n"
				)),
				"type mismatch",
			);
		});
	}

	#[test]
	fn impossible_cases_are_omitted_or_marked() {
		run(|| {
			// Nil cannot have length S n: it may be left out ...
			ok(&m(&format!(
				"{VEC}\
				let head : [a : Type] -> [n : Nat] -> Vec (Nat:Succ n) a -> a\n    = @\n        ? Vec:Cons (x * _) -> x\n    ;\n;\n"
			)));
			// ... or written with `_`
			ok(&m(&format!(
				"{VEC}\
				let head : [a : Type] -> [n : Nat] -> Vec (Nat:Succ n) a -> a\n    = @\n        ? Vec:Cons (x * _) -> x\n        ? Vec:Nil -> _\n    ;\n;\n"
			)));
			// `_` for a possible case is an error
			fails(
				&m(&format!(
					"{VEC}\
					let bad : [a : Type] -> [n : Nat] -> Vec n a -> Nat\n    = @\n        ? Vec:Nil -> 0\n        ? Vec:Cons (x * _) -> _\n    ;\n;\n"
				)),
				"possible",
			);
			// an impossible case with a real right-hand side is an error
			fails(
				&m(&format!(
					"{VEC}\
					let bad : [a : Type] -> [n : Nat] -> Vec (Nat:Succ n) a -> Nat\n    = @\n        ? Vec:Cons (x * _) -> 1\n        ? Vec:Nil -> 0\n    ;\n;\n"
				)),
				"must be `_`",
			);
			// the case that is possible cannot be omitted
			fails(
				&m(&format!(
					"{VEC}\
					let bad : [a : Type] -> [n : Nat] -> Vec n a -> Nat\n    = @\n        ? Vec:Nil -> 0\n    ;\n;\n"
				)),
				"not covered",
			);
		});
	}

	#[test]
	fn proofs_by_matching() {
		run(|| {
			ok(&m(
				"let sym : [a : Type] -> [x : a] -> [y : a] -> Equal a x y -> Equal a y x\n    = @\n        ? Equal:Refl -> Equal:Refl\n    ;\n;\n\
				let trans : [a : Type] -> [x : a] -> [y : a] -> [z : a] -> Equal a x y -> Equal a y z -> Equal a x z\n    = @\n        ? Equal:Refl, q -> q\n    ;\n;\n\
				let absurd\n    : Equal Nat 0 1 -> Void\n    = @\n        ? Equal:Refl -> _\n    ;\n;\n\
				let no_cycle : [n : Nat] -> Equal Nat n (Nat:Succ n) -> Void\n    = @\n        ? Equal:Refl -> _\n    ;\n;\n",
			));
			// a proof of something possible is not an absurdity
			fails(
				&m(
					"let bad\n    : Equal Nat 1 1 -> Void\n    = @\n        ? Equal:Refl -> _\n    ;\n;\n",
				),
				"possible",
			);
		});
	}

	#[test]
	fn undecidable_indices_ask_for_generalizing() {
		run(|| {
			fails(
				&m("let f\n    : Nat -> Nat\n    = _\n;\n\
				let bad : [n : Nat] -> Equal Nat (f n) 0 -> Nat\n    = @\n        ? Equal:Refl -> 1\n    ;\n;\n"),
				"Generalize the index",
			);
		});
	}

	#[test]
	fn numbers_lists_and_nested_patterns() {
		run(|| {
			let e = ok(&m(&format!(
				"{LIST}\
				let pred\n    : Nat -> Nat\n    = @\n        ? 0 -> 0\n        ? Nat:Succ n -> n\n    ;\n;\n\
				let three\n    : Nat -> Bool\n    = @\n        ? 3 -> Bool:True\n        ? _ -> Bool:False\n    ;\n;\n\
				let second : [a : Type] -> List a -> List a\n    = @\n        ? List:Cons (_ * List:Cons (x * _)) -> List:Cons (x * List:Nil)\n        ? _ -> List:Nil\n    ;\n;\n\
				let len : [a : Type] -> List a -> Nat\n    = @\n        ? List:Nil -> 0\n        ? List:Cons (_ * xs) -> Nat:Succ (len xs)\n    ;\n;\n"
			)));
			assert!(has(&e, "Main:pred") && has(&e, "Main:second") && has(&e, "Main:len"));
		});
	}

	#[test]
	fn pair_and_sum_patterns() {
		run(|| {
			ok(&m(
				"let swap : [a : Type] -> [b : Type] -> (a * b) -> (b * a)\n    = @\n        ? (x * y) -> y * x\n    ;\n;\n\
				let either\n    : (Nat + Bool) -> Nat\n    = @\n        ? (n +) -> n\n        ? (+ b) -> 0\n    ;\n;\n\
				let nested\n    : ((Nat * Bool) * Nat) -> Nat\n    = @\n        ? ((n * _) * m) -> Nat:add n m\n    ;\n;\n",
			));
			// the right-hand sides really use the right variables
			fails(
				&m(
					"let wrong : [a : Type] -> [b : Type] -> (a * b) -> a\n    = @\n        ? (x * y) -> y\n    ;\n;\n",
				),
				"type mismatch",
			);
		});
	}

	#[test]
	fn literal_tests_need_a_catch_all() {
		run(|| {
			ok(&m(
				"let is_zero\n    : Int -> Bool\n    = @\n        ? 0 -> Bool:True\n        ? _ -> Bool:False\n    ;\n;\n\
				let vowel\n    : Char -> Bool\n    = @\n        ? 'a' -> Bool:True\n        ? 'e' -> Bool:True\n        ? _ -> Bool:False\n    ;\n;\n",
			));
			fails(
				&m(
					"let bad\n    : Int -> Bool\n    = @\n        ? 0 -> Bool:True\n        ? 1 -> Bool:False\n    ;\n;\n",
				),
				"catch-all",
			);
			fails(
				&m("let bad\n    : Char -> Bool\n    = @\n        ? 'a' -> Bool:True\n    ;\n;\n"),
				"catch-all",
			);
		});
	}

	#[test]
	fn the_type_level_tuple() {
		run(|| {
			// the README's Tuple: a type-level function by matching, recursive
			let e = ok(&m(
				"let Tuple : (n : Nat) -> (a : Type) -> Type = @\n    ? Nat:Zero, _ -> Unit\n    ? Nat:Succ k, a -> a * Tuple k a\n; ;\n\
				let t0\n    : Tuple 0 Int\n    = Unit:Unit\n;\n\
				let t2\n    : Tuple 2 Int\n    = 1 * (2 * Unit:Unit)\n;\n",
			));
			assert!(has(&e, "Main:Tuple"));
			// the length is part of the type
			fails(
				&m(
					"let Tuple : (n : Nat) -> (a : Type) -> Type = @\n    ? Nat:Zero, _ -> Unit\n    ? Nat:Succ k, a -> a * Tuple k a\n; ;\n\
				let bad\n    : Tuple 2 Int\n    = 1 * Unit:Unit\n;\n",
				),
				"type mismatch",
			);
		});
	}

	#[test]
	fn a_match_without_a_known_type() {
		run(|| {
			// the argument and result types are metavariables, solved by the patterns and the use
			ok(&m(
				"let r\n    : Nat\n    = (@ ? Bool:True -> Nat:Zero ? Bool:False -> Nat:Succ Nat:Zero ;) Bool:True\n;\n",
			));
		});
	}

	#[test]
	fn compiled_matches_compute() {
		run(|| {
			let mut e = ok(&m(&format!(
				"{LIST}				let len : [a : Type] -> List a -> Nat\n    = @\n        ? List:Nil -> 0\n        ? List:Cons (_ * xs) -> Nat:Succ (len xs)\n    ;\n;\n\
				let cat : [a : Type] -> List a -> List a -> List a\n    = @\n        ? List:Nil, ys -> ys\n        ? List:Cons (x * xs), ys -> List:Cons (x * cat xs ys)\n    ;\n;\n\
				let pred\n    : Nat -> Nat\n    = @\n        ? 0 -> 0\n        ? Nat:Succ n -> n\n    ;\n;\n\
				let is_a\n    : Char -> Bool\n    = @\n        ? 'a' -> Bool:True\n        ? _ -> Bool:False\n    ;\n;\n\
				let swap : [a : Type] -> [b : Type] -> (a * b) -> (b * a)\n    = @\n        ? (x * y) -> y * x\n    ;\n;\n\
				let three\n    : Nat\n    = len (cat (List:Cons (1 * List:Cons (2 * List:Nil))) (List:Cons (3 * List:Nil)))\n;\n\
				let p5\n    : Nat\n    = pred 5\n;\n\
				let ya\n    : Bool\n    = is_a 'a'\n;\n\
				let yb\n    : Bool\n    = is_a 'b'\n;\n\
				let sw\n    : (Bool * Nat)\n    = swap (4 * Bool:True)\n;\n"
			)));
			let mut value = |name: &str| {
				let t = crate::dtt::term::Term::global(name, vec![]);
				let v = e.k.eval(&crate::dtt::nbe::Env::new(vec![]), &t).unwrap();
				e.k.quote(0, &v).unwrap().to_string()
			};
			assert_eq!(value("Main:three"), "3");
			assert_eq!(value("Main:p5"), "4");
			assert_eq!(value("Main:ya"), "Bool#1");
			assert_eq!(value("Main:yb"), "Bool#0");
			assert!(value("Main:sw").contains("Bool#1") && value("Main:sw").contains('4'));
		});
	}

	#[test]
	fn match_errors() {
		run(|| {
			// missing case
			fails(
				&m("let f\n    : Bool -> Nat\n    = @\n        ? Bool:True -> 1\n    ;\n;\n"),
				"`False`",
			);
			// a clause that can never match
			fails(
				&m(
					"let f\n    : Bool -> Nat\n    = @\n        ? x -> 1\n        ? Bool:True -> 2\n    ;\n;\n",
				),
				"never match",
			);
			// a constructor of the wrong type
			fails(
				&m(
					"let f\n    : Nat -> Nat\n    = @\n        ? Bool:True -> 1\n        ? _ -> 0\n    ;\n;\n",
				),
				"builds `Bool`",
			);
			// arity: a field where there is none, and none where there is one
			fails(
				&m(
					"let f\n    : Bool -> Nat\n    = @\n        ? Bool:True x -> 1\n        ? _ -> 0\n    ;\n;\n",
				),
				"no field",
			);
			fails(
				&m(
					"let f\n    : Nat -> Nat\n    = @\n        ? Nat:Succ -> 1\n        ? _ -> 0\n    ;\n;\n",
				),
				"has a field",
			);
			// a variable bound twice
			fails(
				&m("let f\n    : (Nat * Nat) -> Nat\n    = @\n        ? (x * x) -> x\n    ;\n;\n"),
				"bound twice",
			);
			// not a constructor / unknown
			fails(
				&m("let f\n    : Nat -> Nat\n    = @\n        ? Nat:Nope n -> n\n    ;\n;\n"),
				"unknown constructor",
			);
			// clauses of different widths
			fails(
				&m(
					"let f\n    : Nat -> Nat -> Nat\n    = @\n        ? 0, 0 -> 0\n        ? _ -> 1\n    ;\n;\n",
				),
				"pattern(s)",
			);
			// too many patterns for the type
			fails(
				&m(
					"let f\n    : Nat -> Nat\n    = @\n        ? 0, 0 -> 0\n        ? _, _ -> 1\n    ;\n;\n",
				),
				"takes 2 argument",
			);
			// a number at Bool
			fails(
				&m(
					"let f\n    : Bool -> Nat\n    = @\n        ? 1 -> 1\n        ? _ -> 0\n    ;\n;\n",
				),
				"cannot match",
			);
		});
	}

	#[test]
	fn pattern_variables_are_visible_by_name_and_match_variables_are_hidden() {
		run(|| {
			// a pattern variable shadows an outer definition of the same name
			ok(&m("let x\n    : Bool\n    = Bool:True\n;\n\
				let f\n    : Nat -> Nat\n    = @\n        ? x -> x\n    ;\n;\n"));
		});
	}
}

mod classes {
	use super::*;
	use crate::elab::{Binder, GEntry};

	const PRE: &str = "module Main |=\n\
		let List : (a : Type) -> Type\n    = Nil + Cons\n& Nil : List a\n& Cons : (a * List a) -> List a\n;\n\
		let Maybe : (a : Type) -> Type\n    = Val + None\n& Val : a -> Maybe a\n& None : Maybe a\n;\n\
		class Sized a |=\n    let size\n        : a -> Nat\n    ;\n;\n\
		instance Sized Bool |=\n    let size\n        : Bool -> Nat\n        = @\n            ? Bool:True -> 1\n            ? Bool:False -> 0\n        ;\n    ;\n;\n\
		instance Sized (List a) |=\n    let size : [a : Sized] -> List a -> Nat\n        = @\n            ? List:Nil -> 0\n            ? List:Cons (x * xs) -> Nat:add (size x) (size xs)\n        ;\n    ;\n;\n";

	fn with(rest: &str) -> String {
		format!("{PRE}{rest}")
	}

	fn value(e: &mut Elab, name: &str) -> String {
		let t = crate::dtt::term::Term::global(name, vec![]);
		let v = e.k.eval(&crate::dtt::nbe::Env::new(vec![]), &t).unwrap();
		e.k.quote(0, &v).unwrap().to_string()
	}

	#[test]
	fn a_class_is_a_record_with_selectors() {
		run(|| {
			let e = ok(PRE);
			// the record type, with one constructor and one field per method
			let d = &e.k.datas["Main:Sized"];
			assert_eq!(d.ctors.len(), 1);
			assert_eq!(d.ctors[0].nfields, 1);
			assert_eq!(d.mask, vec![true]);
			// the selector: {a} -> [Sized a] -> a -> Nat, as implicit, instance, explicit
			match &e.globals["Main:size"] {
				GEntry::Def { binders, .. } => {
					assert_eq!(binders, &vec![Binder::Implicit, Binder::Instance])
				}
				_ => panic!("not a definition"),
			}
			// instances are globals that build the dictionary, and are opaque
			let inst = &e.k.globals["Main:Sized@Bool"];
			assert!(inst.dict && inst.opaque);
		});
	}

	#[test]
	fn dictionaries_are_found_once_the_types_are_known() {
		run(|| {
			let mut e = ok(&with(
				"let one\n    : Nat\n    = size Bool:True\n;\n\
				let two\n    : Nat\n    = size (List:Cons (Bool:True * List:Cons (Bool:True * List:Nil)))\n;\n\
				let three\n    : Nat\n    = size (List:Cons (List:Cons (Bool:True * List:Nil) * List:Cons (List:Nil * List:Nil)))\n;\n",
			));
			// the dictionary was selected by the kernel: instances compute
			assert_eq!(value(&mut e, "Main:one"), "1");
			assert_eq!(value(&mut e, "Main:two"), "2");
			assert_eq!(value(&mut e, "Main:three"), "1");
		});
	}

	#[test]
	fn an_instance_infers_its_context_from_its_methods() {
		run(|| {
			let e = ok(PRE);
			// instance Sized (List a): a type variable and a dictionary for `Sized a`
			let ty = e.k.globals["Main:Sized@List a"].ty.to_string();
			assert!(ty.contains("Sized"), "{ty}");
			let d = &e.k.globals["Main:Sized@List a"];
			assert_eq!(d.arity, 2, "one type variable and one dictionary");
			// the instance for Bool has no context
			assert_eq!(e.k.globals["Main:Sized@Bool"].arity, 0);
		});
	}

	#[test]
	fn the_recursive_dictionary_does_not_loop() {
		run(|| {
			// `size xs` inside the List instance is a goal for the instance being defined
			let mut e = ok(&with(
				"let n\n    : Nat\n    = size (List:Cons (Bool:True * List:Nil))\n;\n",
			));
			assert_eq!(value(&mut e, "Main:n"), "1");
			// quoting a dictionary applied to a variable terminates (it is opaque)
			let env = crate::dtt::nbe::Env::new(vec![])
				.push(crate::dtt::nbe::var(0))
				.push(crate::dtt::nbe::var(1));
			let t = crate::dtt::term::Term::app(
				crate::dtt::term::Term::global("Main:Sized@List a", vec![]),
				vec![
					crate::dtt::term::Term::var(1),
					crate::dtt::term::Term::var(0),
				],
			);
			let v = e.k.eval(&env, &t).unwrap();
			e.k.quote(2, &v).unwrap();
		});
	}

	#[test]
	fn extern_instances_are_axioms() {
		run(|| {
			let e = ok(&with(
				"instance Sized Int |=\n    let size\n        : Int -> Nat\n        = _\n    ;\n;\n\
				let k\n    : Nat\n    = size 7\n;\n",
			));
			// the method is an axiom, referred to by the dictionary
			let ax = &e.k.globals["Main:Sized@Int:size"];
			assert!(ax.body.is_none());
			assert_eq!(ax.nlevels, 0);
			// an extern method of an instance with a context is rejected
			fails(
				&with(
					"instance Sized (Maybe a) |=\n    let size : [a : Sized] -> Maybe a -> Nat\n        = _\n    ;\n;\n",
				),
				"extern method",
			);
		});
	}

	#[test]
	fn higher_kinded_classes() {
		run(|| {
			let mut e = ok(&with(
				"class Mappable f |=\n    let fmap : [a : Type] -> [b : Type] -> (a -> b) -> f a -> f b\n    ;\n;\n\
				instance Mappable List |=\n    let fmap : [a : Type] -> [b : Type] -> (a -> b) -> List a -> List b\n        = @\n            ? g, List:Nil -> List:Nil\n            ? g, List:Cons (x * xs) -> List:Cons (g x * fmap g xs)\n        ;\n    ;\n;\n\
				instance Mappable Maybe |=\n    let fmap : [a : Type] -> [b : Type] -> (a -> b) -> Maybe a -> Maybe b\n        = @\n            ? g, Maybe:Val x -> Maybe:Val (g x)\n            ? g, Maybe:None -> Maybe:None\n        ;\n    ;\n;\n\
				let l\n    : List Nat\n    = fmap Nat:Succ (List:Cons (1 * List:Cons (2 * List:Nil)))\n;\n\
				let m\n    : Maybe Bool\n    = fmap (@ n -> Bool:True ;) (Maybe:Val 3)\n;\n\
				let count\n    : Nat\n    = size (fmap (@ n -> Bool:True ;) (List:Cons (5 * List:Nil)))\n;\n",
			));
			// the class parameter has an arrow kind, inferred from the method types
			let d = &e.k.datas["Main:Mappable"];
			assert_eq!(d.mask, vec![true]);
			let sel = &e.globals["Main:fmap"];
			match sel {
				GEntry::Def { binders, .. } => {
					assert_eq!(
						binders,
						&vec![
							Binder::Implicit,
							Binder::Instance,
							Binder::Implicit,
							Binder::Implicit
						]
					)
				}
				_ => panic!(),
			}
			assert_eq!(value(&mut e, "Main:count"), "1");
		});
	}

	#[test]
	fn constraints_on_a_definitions_own_variables_are_inferred() {
		run(|| {
			let e = ok(&with(
				"let double_size : [a : Type] -> a -> Nat\n    = @ x -> Nat:add (size x) (size x) ;\n;\n\
				let stated : [a : Sized] -> a -> Nat\n    = @ x -> size x ;\n;\n\
				let use_it\n    : Nat\n    = double_size Bool:True\n;\n",
			));
			// double_size has a dictionary binder that its header did not state
			match &e.globals["Main:double_size"] {
				GEntry::Def { binders, .. } => {
					assert_eq!(binders, &vec![Binder::Implicit, Binder::Instance])
				}
				_ => panic!(),
			}
			match &e.globals["Main:stated"] {
				GEntry::Def { binders, .. } => {
					assert_eq!(binders, &vec![Binder::Implicit, Binder::Instance])
				}
				_ => panic!(),
			}
			// two inferred constraints at once
			let e2 = ok(&with(
				"class Weighted a |=\n    let weight\n        : a -> Nat\n    ;\n;\n\
				instance Weighted Bool |=\n    let weight\n        : Bool -> Nat\n        = @\n            ? Bool:True -> 5\n            ? Bool:False -> 0\n        ;\n    ;\n;\n\
				let both : [a : Type] -> a -> Nat\n    = @ x -> Nat:add (size x) (weight x) ;\n;\n\
				let r\n    : Nat\n    = both Bool:True\n;\n",
			));
			match &e2.globals["Main:both"] {
				GEntry::Def { binders, .. } => assert_eq!(
					binders.iter().filter(|b| **b == Binder::Instance).count(),
					2
				),
				_ => panic!(),
			}
		});
	}

	#[test]
	fn explicit_constraints_with_several_classes() {
		run(|| {
			ok(&with(
				"class Weighted a |=\n    let weight\n        : a -> Nat\n    ;\n;\n\
				instance Weighted Bool |=\n    let weight\n        : Bool -> Nat\n        = @\n            ? Bool:True -> 5\n            ? Bool:False -> 0\n        ;\n    ;\n;\n\
				let both : [a : Sized, Weighted] -> a -> Nat\n    = @ x -> Nat:add (size x) (weight x) ;\n;\n\
				let r\n    : Nat\n    = both Bool:True\n;\n",
			));
		});
	}

	#[test]
	fn a_stuck_method_call_on_a_variable_stays_folded() {
		run(|| {
			// `size xs` for a variable `xs : List a` is stuck on a match, and refers to itself
			// through the dictionary: it must stay a folded call, or comparing and printing it
			// expands forever
			ok(&with(
				"let same : [a : Type] -> (xs : List a) -> Equal Nat (size xs) (size xs)\n    = @ xs -> Equal:Refl ;\n;\n\
				let again : [a : Type] -> (xs : List a) -> Equal Nat (size xs) (size xs)\n    = same\n;\n",
			));
		});
	}

	#[test]
	fn a_dictionary_wanted_inside_a_match_branch() {
		run(|| {
			ok(&with(
				"let total : [a : Type] -> List a -> Nat\n    = @\n        ? List:Nil -> 0\n        ? List:Cons (x * xs) -> Nat:add (size x) (total xs)\n    ;\n;\n\
				let t\n    : Nat\n    = total (List:Cons (Bool:True * List:Nil))\n;\n",
			));
		});
	}

	#[test]
	fn class_methods_with_binders_of_their_own() {
		run(|| {
			ok(&with(
				"class Container f |=\n    let empty : [a : Type] -> f a\n    ;\n    let insert : [a : Type] -> a -> f a -> f a\n    ;\n;\n\
				instance Container List |=\n    let empty : [a : Type] -> List a\n        = List:Nil\n    ;\n    let insert : [a : Type] -> a -> List a -> List a\n        = @ x, xs -> List:Cons (x * xs) ;\n    ;\n;\n\
				let l\n    : List Bool\n    = insert Bool:True empty\n;\n",
			));
		});
	}

	#[test]
	fn missing_instances_methods_and_other_errors() {
		run(|| {
			// no instance for Nat
			fails(
				&with("let bad\n    : Nat\n    = size Nat:Zero\n;\n"),
				"no instance of `Sized Nat`",
			);
			// an instance missing a method
			fails(
				&with(
					"class Two a |=\n    let one\n        : a -> Nat\n    ;\n    let two\n        : a -> Nat\n    ;\n;\n\
					instance Two Bool |=\n    let one\n        : Bool -> Nat\n        = @ b -> 1 ;\n    ;\n;\n",
				),
				"missing the method `two`",
			);
			// a method that is not in the class
			fails(
				&with(
					"instance Sized Char |=\n    let size\n        : Char -> Nat\n        = _\n    ;\n    let extra\n        : Char -> Nat\n        = _\n    ;\n;\n",
				),
				"not a method of class",
			);
			// a method of the wrong type
			fails(
				&with(
					"instance Sized Char |=\n    let size\n        : Char -> Bool\n        = _\n    ;\n;\n",
				),
				"requires",
			);
			// the same instance twice
			fails(
				&with(
					"instance Sized Bool |=\n    let size\n        : Bool -> Nat\n        = @ b -> 0 ;\n    ;\n;\n",
				),
				"already declared",
			);
			// an ambiguous dictionary
			fails(&with("let bad\n    : Nat\n    = size _\n;\n"), "ambiguous");
			// unknown class
			fails(
				&with(
					"instance Nope Bool |=\n    let size\n        : Bool -> Nat\n        = _\n    ;\n;\n",
				),
				"unknown class",
			);
		});
	}

	#[test]
	fn not_decided_features_say_so() {
		run(|| {
			// several parameters
			fails(
				"module Main |=\nclass E a b |=\n    let m\n        : a -> b\n    ;\n;\n",
				"exactly one parameter",
			);
		});
	}
}

#[test]
fn an_extern_instance_with_an_alias_result() {
	run(|| {
		// the alias `String = List Char` mentions a universe parameter; equal levels must
		// resolve transitively
		ok(
			"module Main |=\nlet List : (a : Type) -> Type\n    = Nil + Cons\n& Nil : List a\n& Cons : (a * List a) -> List a\n;\nlet String : Type = List Char;\n\
			class Showable a |=\n    let show\n        : a -> String\n    ;\n;\n\
			instance Showable Int |=\n    let show\n        : Int -> String\n        = _\n    ;\n;\n\
			instance Showable Float |=\n    let show\n        : Float -> String\n        = _\n    ;\n;\n",
		);
	});
}

mod with_clauses {
	use super::*;

	const PRE: &str = "module Main |=\n\
		let List : (a : Type) -> Type\n    = Nil + Cons\n& Nil : List a\n& Cons : (a * List a) -> List a\n;\n\
		let Maybe : (a : Type) -> Type\n    = Val + None\n& Val : a -> Maybe a\n& None : Maybe a\n;\n\
		let comp : [a : Type] -> [b : Type] -> [c : Type] -> (b -> c) -> (a -> b) -> a -> c\n    = @ f, g, x -> f (g x) ;\n;\n\
		class Sized a |=\n    let size\n        : a -> Nat\n    ;\n;\n\
		instance Sized Bool |=\n    let size\n        : Bool -> Nat\n        = @\n            ? Bool:True -> 1\n            ? Bool:False -> 0\n        ;\n    ;\n;\n";

	fn with(rest: &str) -> String {
		format!("{PRE}{rest}")
	}

	fn value(e: &mut Elab, name: &str) -> String {
		let t = crate::dtt::term::Term::global(name, vec![]);
		let v = e.k.eval(&crate::dtt::nbe::Env::new(vec![]), &t).unwrap();
		e.k.quote(0, &v).unwrap().to_string()
	}

	#[test]
	fn independent_helpers_are_lifted_to_globals() {
		run(|| {
			// the shape of the Prelude's hash_mix
			let mut e = ok(&with(
				"let hash\n    : Nat -> Nat\n    = comp m2 m1\n\
				& m1\n    : Nat -> Nat\n    = Nat:add 1\n\
				& m2\n    : Nat -> Nat\n    = @ h -> Nat:mul h 2 ;\n;\n\
				let r\n    : Nat\n    = hash 3\n;\n",
			));
			// each is a global of its own, named after its parent
			assert!(has(&e, "Main:hash&m1") && has(&e, "Main:hash&m2") && has(&e, "Main:hash"));
			assert_eq!(value(&mut e, "Main:r"), "8");
			// and they are scoped to the parent: other items do not see them
			assert!(e.local_defs.is_empty());
			fails(
				&with(
					"let hash\n    : Nat -> Nat\n    = m1\n& m1\n    : Nat -> Nat\n    = Nat:add 1 ;\nlet other\n    : Nat -> Nat\n    = m1\n;\n",
				),
				"unbound name `m1`",
			);
		});
	}

	#[test]
	fn a_recursive_polymorphic_helper() {
		run(|| {
			// std/search's `idx` and `go`: the helper has a type parameter of its own
			let mut e = ok(&with(
				"let idx : [a : Type] -> List a -> Nat -> Maybe a\n    = @ xs, n -> go xs n ;\n\
				& go : [b : Type] -> List b -> Nat -> Maybe b\n    = @\n        ? List:Nil, _ -> Maybe:None\n        ? List:Cons (x * _), 0 -> Maybe:Val x\n        ? List:Cons (_ * xs), Nat:Succ n -> go xs n\n    ;\n;\n\
				let found\n    : Maybe Nat\n    = idx (List:Cons (5 * List:Cons (6 * List:Nil))) 1\n;\n\
				let missing\n    : Maybe Nat\n    = idx (List:Cons (5 * List:Nil)) 4\n;\n",
			));
			assert!(has(&e, "Main:idx&go"));
			// the helper is polymorphic in its own type variable: one level parameter
			assert_eq!(nlevels(&e, "Main:idx&go"), 1);
			assert!(value(&mut e, "Main:found").contains('6'));
			assert!(value(&mut e, "Main:missing").contains("Maybe"));
		});
	}

	#[test]
	fn helpers_may_use_each_other_in_any_order() {
		run(|| {
			let mut e = ok(&with(
				"let f\n    : Nat -> Nat\n    = twice_succ\n\
				& twice_succ\n    : Nat -> Nat\n    = comp step step\n\
				& step\n    : Nat -> Nat\n    = Nat:add 10 ;\n\
				let r\n    : Nat\n    = f 1\n;\n",
			));
			assert_eq!(value(&mut e, "Main:r"), "21");
		});
	}

	#[test]
	fn helpers_of_helpers() {
		run(|| {
			let mut e = ok(&with(
				"let outer\n    : Nat -> Nat\n    = mid\n\
				& mid\n    : Nat -> Nat\n    = comp inner inner\n\
				& inner\n    : Nat -> Nat\n    = Nat:add 1 ;\n\
				let r\n    : Nat\n    = outer 0\n;\n",
			));
			assert_eq!(value(&mut e, "Main:r"), "2");
			let e = ok(&with(
				"let top\n    : Nat -> Nat\n    = mid\n\
				& mid\n    : Nat -> Nat\n    = deep\n\
				& deep\n    : Nat -> Nat\n    = Nat:add 1\n\
				  & deeper\n    : Nat -> Nat\n    = Nat:add 2 ;\n",
			));
			let _ = e;
		});
	}

	#[test]
	fn a_helper_shadows_a_top_level_name() {
		run(|| {
			let mut e = ok(&with(
				"let x\n    : Bool\n    = Bool:True\n;\n\
				let f\n    : Nat\n    = x\n& x\n    : Nat\n    = 7 ;\n\
				let g\n    : Bool\n    = x\n;\n",
			));
			assert_eq!(value(&mut e, "Main:f"), "7");
			assert_eq!(value(&mut e, "Main:g"), "Bool#1");
		});
	}

	#[test]
	fn a_constraint_is_inferred_inside_a_helper_and_for_the_parent() {
		run(|| {
			// the helper needs `Sized` of its own variable: inferred for it
			let mut e = ok(&with(
				"let total\n    : Nat\n    = go Bool:True\n\
				& go : [a : Type] -> a -> Nat\n    = @ x -> Nat:add (size x) (size x) ;\n;\n",
			));
			assert_eq!(value(&mut e, "Main:total"), "2");
			// and for the parent, whose retry must re-elaborate its helpers without
			// finding them already defined
			let mut e = ok(&with(
				"let twice : [a : Type] -> a -> Nat\n    = @ x -> add_self (size x) ;\n\
				& add_self\n    : Nat -> Nat\n    = Nat:add 1\n\
				& unused : [b : Type] -> b -> Nat\n    = @ y -> size y ;\n;\n\
				let r\n    : Nat\n    = twice_it Bool:True\n;\n\
				let twice_it : [a : Type] -> a -> Nat\n    = @ x -> size x ;\n;\n",
			));
			assert_eq!(value(&mut e, "Main:r"), "1");
			// the parent needed `Sized a`, inferred by a second elaboration; its helpers were
			// re-elaborated, not duplicated or left over from the first attempt
			match &e.globals["Main:twice"] {
				crate::elab::GEntry::Def { binders, .. } => {
					assert!(binders.contains(&crate::elab::Binder::Instance))
				}
				_ => panic!(),
			}
			assert!(has(&e, "Main:twice&add_self") && has(&e, "Main:twice&unused"));
			assert_eq!(e.created.len(), 0);
		});
	}

	#[test]
	fn a_helper_may_call_its_parent() {
		run(|| {
			// the recursion goes through the helper: count -> go -> count
			let mut e = ok(&with(
				r#"let count
    : Nat -> Nat
    = @
        ? Nat:Zero -> 0
        ? Nat:Succ n -> go n
    ;
& go
    : Nat -> Nat
    = @ n -> Nat:add 1 (count n) ;
;
let r
    : Nat
    = count 3
;
"#,
			));
			assert!(has(&e, "Main:count&go") && has(&e, "Main:count"));
			assert_eq!(value(&mut e, "Main:r"), "3");
			// the helpers stay scoped to the parent, and nothing is left behind
			assert!(e.local_defs.is_empty() && e.clause_families.is_empty());
			assert_eq!(e.group_depth, 0);
			assert_eq!(e.created.len(), 0);
			fails(
				&with(
					r#"let count
    : Nat -> Nat
    = @ n -> go n ;
& go
    : Nat -> Nat
    = @ n -> count n ;
;
let other
    : Nat -> Nat
    = go
;
"#,
				),
				"unbound name `go`",
			);
		});
	}

	#[test]
	fn helpers_may_call_each_other() {
		run(|| {
			// a cycle among the helpers that does not involve the parent
			let mut e = ok(&with(
				r#"let parity
    : Nat -> Bool
    = @ n -> is_even n ;
& is_even
    : Nat -> Bool
    = @
        ? Nat:Zero -> Bool:True
        ? Nat:Succ n -> is_odd n
    ;
& is_odd
    : Nat -> Bool
    = @
        ? Nat:Zero -> Bool:False
        ? Nat:Succ n -> is_even n
    ;
;
let four
    : Bool
    = parity 4
;
let five
    : Bool
    = parity 5
;
"#,
			));
			assert!(has(&e, "Main:parity&is_even") && has(&e, "Main:parity&is_odd"));
			assert_eq!(value(&mut e, "Main:four"), "Bool#1");
			assert_eq!(value(&mut e, "Main:five"), "Bool#0");
			assert!(e.local_defs.is_empty() && e.clause_families.is_empty());
		});
	}

	#[test]
	fn a_cycle_that_reaches_the_parent_through_another_helper() {
		run(|| {
			// parent -> a -> b -> parent, and `c`, which only `a` uses, is independent
			let mut e = ok(&with(
				r#"let f
    : Nat -> Nat
    = @
        ? Nat:Zero -> 0
        ? Nat:Succ n -> a n
    ;
& a
    : Nat -> Nat
    = @ n -> Nat:add (c n) (b n) ;
& b
    : Nat -> Nat
    = @ n -> f n ;
& c
    : Nat -> Nat
    = @ n -> 1 ;
;
let r
    : Nat
    = f 3
;
"#,
			));
			// f 3 = a 2 = 1 + f 2 = 1 + a 1 = 1 + 1 + f 1 = 2 + a 0 = 2 + 1 + f 0
			assert_eq!(value(&mut e, "Main:r"), "3");
			assert!(has(&e, "Main:f&a") && has(&e, "Main:f&b") && has(&e, "Main:f&c"));
		});
	}

	#[test]
	fn the_parent_and_its_helpers_inside_a_group_of_top_level_definitions() {
		run(|| {
			// f is mutually recursive with g, and its helper calls f as well
			let mut e = ok(&with(
				r#"let f
    : Nat -> Nat
    = @
        ? Nat:Zero -> 0
        ? Nat:Succ n -> h n
    ;
& h
    : Nat -> Nat
    = @
        ? Nat:Zero -> f 0
        ? Nat:Succ m -> g (Nat:Succ m)
    ;
;
let g
    : Nat -> Nat
    = @
        ? Nat:Zero -> 1
        ? Nat:Succ n -> f n
    ;
;
let r
    : Nat
    = f 3
;
let s
    : Nat
    = g 0
;
"#,
			));
			// f 3 = h 2 = g 2 = f 1 = h 0 = f 0 = 0
			assert_eq!(value(&mut e, "Main:r"), "0");
			assert_eq!(value(&mut e, "Main:s"), "1");
			assert!(e.local_defs.is_empty() && e.clause_families.is_empty());
			assert_eq!(e.group_depth, 0);
		});
	}

	#[test]
	fn constraints_are_inferred_for_recursive_helpers() {
		run(|| {
			// `pong` needs `Sized b` (it is not written), and so does `ping`
			let e = ok(&with(
				r#"let ping : [a : Type] -> a -> Nat -> Nat
    = @ x, n -> pong x (Nat:add n (size x)) ;
& pong : [b : Type] -> b -> Nat -> Nat
    = @ y, n -> ping y n ;
;
"#,
			));
			for name in ["Main:ping", "Main:ping&pong"] {
				match &e.globals[name] {
					crate::elab::GEntry::Def { binders, .. } => assert!(
						binders.contains(&crate::elab::Binder::Instance),
						"{name} takes a `Sized` dictionary"
					),
					_ => panic!(),
				}
			}
		});
	}

	#[test]
	fn recursive_helpers_need_type_annotations() {
		run(|| {
			fails(
				&with(
					r#"let f
    : Nat -> Nat
    = @ n -> h n ;
& h
    = @ n -> f n ;
;
"#,
				),
				"no type annotation",
			);
			fails(
				&with(
					r#"let f
    = @ n -> h n ;
& h
    : Nat -> Nat
    = @ n -> f n ;
;
"#,
				),
				"no type annotation",
			);
		});
	}

	#[test]
	fn an_error_in_a_recursive_helper_leaves_nothing_behind() {
		run(|| {
			// a type error in a helper that calls its parent
			let e = elab(&with(
				r#"let f
    : Nat -> Nat
    = @ n -> h n ;
& h
    : Nat -> Nat
    = @ n -> Bool:True ;
;
let after
    : Nat
    = 1
;
"#,
			));
			assert!(!e.errors.is_empty());
			assert!(!has(&e, "Main:f") && !has(&e, "Main:f&h") && has(&e, "Main:after"));
			assert!(e.k.globals.keys().all(|k| !k.contains('&')));
			assert!(e.globals.keys().all(|k| !k.contains('&')));
			assert!(e.local_defs.is_empty() && e.clause_families.is_empty());
			assert_eq!(e.group_depth, 0);
			assert!(e.k.constraints.is_empty() && !e.k.open_levels);
		});
	}

	#[test]
	fn errors() {
		run(|| {
			// the same name twice
			fails(
				&with(
					"let f\n    : Nat -> Nat\n    = a\n& a\n    : Nat -> Nat\n    = Nat:add 1\n& a\n    : Nat -> Nat\n    = Nat:add 2 ;\n",
				),
				"defined twice",
			);
			// a type error inside a helper is reported, and the helper does not survive it
			let e = elab(&with(
				"let f\n    : Nat\n    = h\n& h\n    : Nat\n    = Bool:True ;\n",
			));
			assert!(!e.errors.is_empty());
			assert!(!has(&e, "Main:f&h") && !has(&e, "Main:f"));
			assert!(e.k.globals.keys().all(|k| !k.contains('&')));
		});
	}
}

mod on_the_prelude {
	use super::*;

	fn elab_with_prelude(main: &str) -> Elab {
		let src = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/prelude/mod.iota"))
			.unwrap();
		let mut reg = SourceRegistry::new();
		let id = reg.add("prelude/mod.iota", src);
		let prelude = parse(&mut reg, id, false).expect("the prelude parses");
		let id2 = reg.add("main.iota", main.to_string());
		let program = parse(&mut reg, id2, false)
			.unwrap_or_else(|ds| panic!("{:?}", ds.iter().map(|d| &d.message).collect::<Vec<_>>()));
		let mut e = Elab::new();
		e.elab_program(&prelude);
		assert!(
			e.errors.is_empty(),
			"{:?}",
			e.errors.iter().map(|x| &x.msg).collect::<Vec<_>>()
		);
		e.elab_program(&program);
		e
	}

	fn norm(e: &mut Elab, name: &str) -> String {
		let t = crate::dtt::term::Term::global(name, vec![]);
		let v = e.k.eval(&crate::dtt::nbe::Env::new(vec![]), &t).unwrap();
		e.k.quote(0, &v).unwrap().to_string()
	}

	fn same(e: &mut Elab, a: &str, b: &str) {
		let (ta, tb) = (
			crate::dtt::term::Term::global(a, vec![]),
			crate::dtt::term::Term::global(b, vec![]),
		);
		let env = crate::dtt::nbe::Env::new(vec![]);
		let (va, vb) = (e.k.eval(&env, &ta).unwrap(), e.k.eval(&env, &tb).unwrap());
		e.k.conv(0, &va, &vb)
			.unwrap_or_else(|er| panic!("`{a}` and `{b}` differ: {er}"));
	}

	#[test]
	fn prelude_functions_compute_in_the_kernel() {
		run(|| {
			let mut e = elab_with_prelude(
				"module Main |=\n\
				let xs\n    : List Int\n    = [1, 2, 3]\n;\n\
				let ys\n    : List Int\n    = [4, 5]\n;\n\
				let rev\n    : List Int\n    = reverse xs\n;\n\
				let rev_expected\n    : List Int\n    = [3, 2, 1]\n;\n\
				let cat\n    : List Int\n    = append xs ys\n;\n\
				let cat_expected\n    : List Int\n    = [1, 2, 3, 4, 5]\n;\n\
				let kept\n    : List Int\n    = filter (@ x -> Bool:True ;) xs\n;\n\
				let dropped\n    : List Int\n    = filter (@ x -> Bool:False ;) xs\n;\n\
				let nothing\n    : List Int\n    = []\n;\n\
				let swapped\n    : List Int\n    = foldr (@ x, acc -> append acc [x] ;) [] xs\n;\n\
				let mapped\n    : List Bool\n    = map (@ x -> Bool:True ;) xs\n;\n\
				let mapped_expected\n    : List Bool\n    = [Bool:True, Bool:True, Bool:True]\n;\n\
				let flat\n    : List Int\n    = flatten [xs, ys]\n;\n\
				let neg\n    : Bool\n    = not Bool:True\n;\n\
				let first\n    : Maybe Int\n    = head xs\n;\n",
			);
			assert!(
				e.errors.is_empty(),
				"{:?}",
				e.errors.iter().map(|x| &x.msg).collect::<Vec<_>>()
			);
			same(&mut e, "Main:rev", "Main:rev_expected");
			same(&mut e, "Main:cat", "Main:cat_expected");
			same(&mut e, "Main:kept", "Main:xs");
			same(&mut e, "Main:dropped", "Main:nothing");
			same(&mut e, "Main:swapped", "Main:rev_expected");
			same(&mut e, "Main:mapped", "Main:mapped_expected");
			same(&mut e, "Main:flat", "Main:cat_expected");
			assert_eq!(norm(&mut e, "Main:neg"), "Bool#0");
			// class dispatch through the Prelude's own instances: Functor List, Maybe
			assert!(norm(&mut e, "Main:first").contains("Maybe"));
		});
	}

	#[test]
	fn the_prelude_rejects_ill_typed_uses() {
		run(|| {
			let e = elab_with_prelude(
				"module Main |=\nlet bad\n    : List Int\n    = reverse Bool:True\n;\n",
			);
			assert!(
				e.errors.iter().any(|x| x.msg.contains("type mismatch")),
				"{:?}",
				e.errors.iter().map(|x| &x.msg).collect::<Vec<_>>()
			);
			let e = elab_with_prelude("module Main |=\nlet bad\n    : Bool\n    = not 3\n;\n");
			assert!(!e.errors.is_empty());
		});
	}
}

#[test]
#[ignore]
fn std_survey() {
	run(|| {
		let root = env!("CARGO_MANIFEST_DIR");
		let prelude_src = std::fs::read_to_string(format!("{root}/prelude/mod.iota")).unwrap();
		let mut entries: Vec<_> = std::fs::read_dir(format!("{root}/std"))
			.unwrap()
			.flatten()
			.map(|e| e.path())
			.collect();
		entries.sort();
		for path in entries {
			if path.extension().is_none_or(|x| x != "iota") {
				continue;
			}
			let mut reg = SourceRegistry::new();
			let pid = reg.add("prelude", prelude_src.clone());
			let prelude = parse(&mut reg, pid, false).unwrap();
			let src = std::fs::read_to_string(&path).unwrap();
			let id = reg.add("m", src.clone());
			let prog = match parse(&mut reg, id, false) {
				Ok(p) => p,
				Err(ds) => {
					println!(
						"{}: does not parse ({})",
						path.file_name().unwrap().to_string_lossy(),
						ds.first().map_or(String::new(), |d| d.message.clone())
					);
					continue;
				}
			};
			let mut e = Elab::new();
			e.elab_program(&prelude);
			let before = e.errors.len();
			e.elab_program(&prog);
			let errs = &e.errors[before..];
			println!(
				"{}: {} error(s)",
				path.file_name().unwrap().to_string_lossy(),
				errs.len()
			);
			let mut seen = std::collections::BTreeMap::new();
			for er in errs {
				*seen
					.entry(er.msg.chars().take(90).collect::<String>())
					.or_insert(0usize) += 1;
			}
			let mut v: Vec<_> = seen.into_iter().collect();
			v.sort_by(|a, b| b.1.cmp(&a.1));
			for (m, n) in v.iter().take(4) {
				println!("    {n:3}  {m}");
			}
		}
	});
}

mod unknown_scrutinee {
	use super::*;

	fn m(body: &str) -> String {
		format!("module Main |=\n{body}")
	}
	const LIST: &str = "let List : (a : Type) -> Type\n    = Nil + Cons\n& Nil : List a\n& Cons : (a * List a) -> List a\n;\n";
	// `@ ?` is itself a function; passed to `apply` its argument type is a metavariable
	// when the clauses are compiled (arguments are elaborated left to right)
	const APPLY: &str =
		"let apply : [a : Type] -> [b : Type] -> (a -> b) -> a -> b\n    = @ f -> @ x -> f x ;\n  ;\n;\n";

	#[test]
	fn match_argument_type_is_inferred_from_the_first_constructor() {
		run(|| {
			ok(&m(&format!(
				"{LIST}{APPLY}let is_nil : [a : Type] -> List a -> Bool\n    = @ xs -> apply (@\n        ? List:Nil -> Bool:True\n        ? List:Cons (_ * _) -> Bool:False\n      ;) xs ;\n;\n"
			)));
		});
	}

	#[test]
	fn pair_pattern_infers_a_product() {
		run(|| {
			ok(&m(&format!(
				"{APPLY}let fst_of : [a : Type] -> [b : Type] -> (a * b) -> a\n    = @ p -> apply (@\n        ? (x * _) -> x\n      ;) p ;\n;\n"
			)));
		});
	}

	#[test]
	fn recursive_call_through_an_inferred_match() {
		run(|| {
			ok(&m(&format!(
				"{LIST}{APPLY}let len : [a : Type] -> List a -> Nat\n    = @ xs -> apply (@\n        ? List:Nil -> 0\n        ? List:Cons (_ * t) -> Nat:Succ (len t)\n      ;) xs ;\n;\n"
			)));
		});
	}

	#[test]
	fn clashing_constructor_types_are_rejected() {
		run(|| {
			fails(
				&m(&format!(
					"{LIST}{APPLY}let bad : [a : Type] -> List a -> Nat\n    = @ xs -> apply (@\n        ? List:Nil -> 0\n        ? Bool:True -> 1\n      ;) xs ;\n;\n"
				)),
				"builds",
			);
		});
	}
}

mod totality {
	use super::*;

	fn m(body: &str) -> String {
		format!("module Main |=\n{body}")
	}

	#[test]
	fn structural_recursion_in_a_proof_is_accepted() {
		run(|| {
			ok(&m(
				"let z\n    : Nat -> Equal Nat 0 0\n    = @\n        ? 0 -> Equal:Refl\n        ? Nat:Succ k -> z k\n    ;\n;\n",
			));
		});
	}

	#[test]
	fn a_proof_that_does_not_decrease_is_rejected() {
		run(|| {
			fails(
				&m("let bad\n    : Nat -> Equal Nat 0 0\n    = @ n -> bad n ;\n;\n"),
				"must be total",
			);
			fails(
				&m(
					"let bad\n    : Nat -> Equal Nat 0 0\n    = @\n        ? 0 -> Equal:Refl\n        ? Nat:Succ k -> bad (Nat:Succ k)\n    ;\n;\n",
				),
				"structurally",
			);
		});
	}

	#[test]
	fn erased_binder_functions_are_held_to_the_same_rule() {
		run(|| {
			fails(
				&m("let bad\n    : (0 n : Nat) -> Nat\n    = @ n -> bad n ;\n;\n"),
				"must be total",
			);
		});
	}

	#[test]
	fn ordinary_functions_may_loop() {
		run(|| {
			ok(&m("let spin\n    : Nat -> Nat\n    = @ n -> spin n ;\n;\n"));
		});
	}
}

mod quantities {
	use super::*;

	fn m(body: &str) -> String {
		format!("module Main |=\n{body}")
	}

	#[test]
	fn an_erased_parameter_used_at_run_time_is_rejected() {
		run(|| {
			fails(
				&m("let bad\n    : (0 n : Nat) -> Nat\n    = @ n -> Nat:Succ n ;\n;\n"),
				"erased parameter",
			);
		});
	}

	#[test]
	fn an_erased_parameter_in_a_type_is_fine() {
		run(|| {
			ok(&m(
				"let Vec : (n : Nat) -> (a : Type) -> Type\n    = Nil + Cons\n& Nil : Vec 0 a\n& Cons : (a * Vec n a) -> Vec (Nat:Succ n) a\n;\nlet only : [a : Type] -> [n : Nat] -> Vec n a -> Nat\n    = @ v -> 0 ;\n;\n",
			));
		});
	}

	#[test]
	fn a_linear_parameter_must_be_used_once() {
		run(|| {
			fails(
				&m("let drop\n    : (1 x : Nat) -> Nat\n    = @ x -> 0 ;\n;\n"),
				"exactly once",
			);
			fails(
				&m("let twice\n    : (1 x : Nat) -> (Nat * Nat)\n    = @ x -> (x * x) ;\n;\n"),
				"exactly once",
			);
			ok(&m(
				"let keep\n    : (1 x : Nat) -> Nat\n    = @ x -> x ;\n;\n",
			));
		});
	}
}

mod and_patterns {
	use super::*;

	const VEC: &str =
		"let Vec : (n : Nat) -> (a : Type) -> Type\n    = Nil + Cons\n& Nil : Vec 0 a\n& Cons : (a * Vec n a) -> Vec (Nat:Succ n) a\n;\n";

	const OPT: &str = "let Opt : (a : Type) -> Type\n    = Val + Nil\n& Val : a -> Opt a\n& Nil : Opt a\n;\n";

	fn m(body: &str) -> String {
		format!("module Main |=\n{body}")
	}

	#[test]
	fn a_value_is_bound_whole_and_destructured() {
		run(|| {
			ok(&m(
				"let f\n    : (Nat * Nat) -> ((Nat * Nat) * Nat)\n    = @ ? whole $ (a * b) -> (whole * a) ;\n;\n",
			));
		});
	}

	#[test]
	fn any_number_of_patterns_can_share_a_value() {
		run(|| {
			ok(&m(
				"let f\n    : ((Nat * Nat) * Nat) -> Nat\n    = @ ? all $ (p * _) $ ((a * b) * c) -> a ;\n;\n",
			));
		});
	}

	#[test]
	fn conjuncts_are_merged_so_exhaustiveness_still_holds() {
		run(|| {
			ok(&m(&format!(
				"{OPT}let f\n    : Opt Nat -> Opt Nat\n    = @ ? m $ Opt:Val _ -> m\n        ? m $ Opt:Nil -> m\n    ;\n;\n"
			)));
			fails(
				&m(&format!(
					"{OPT}let f\n    : Opt Nat -> Nat\n    = @ ? m $ Opt:Val x -> x ;\n;\n"
				)),
				"not covered",
			);
		});
	}

	#[test]
	fn conjuncts_are_intersected_not_just_concatenated() {
		run(|| {
			// `Cons (h * _) $ Cons (_ * Cons (_ * _))` only matches lists of length >= 2,
			// so a later arm for the remaining non-empty lists is still reachable
			ok(&m(
				"let List : (a : Type) -> Type\n    = Nil + Cons\n& Nil : List a\n& Cons : (a * List a) -> List a\n;\nlet f\n    : List Nat -> Nat\n    = @ ? List:Nil -> 0\n        ? List:Cons (h * _) $ List:Cons (_ * List:Cons (_ * _)) -> h\n        ? List:Cons (_ * _) -> 1\n    ;\n;\n",
			));
			// ... while `Cons (h * _) $ Cons (_ * rest)` matches every non-empty list
			fails(
				&m(
					"let List : (a : Type) -> Type\n    = Nil + Cons\n& Nil : List a\n& Cons : (a * List a) -> List a\n;\nlet f\n    : List Nat -> Nat\n    = @ ? List:Nil -> 0\n        ? List:Cons (h * _) $ List:Cons (_ * rest) -> h\n        ? List:Cons (_ * _) -> 1\n    ;\n;\n",
				),
				"can never match",
			);
		});
	}

	#[test]
	fn conjuncts_that_cannot_hold_together_are_rejected() {
		run(|| {
			fails(
				&m(&format!(
					"{OPT}let f\n    : Opt Nat -> Nat\n    = @ ? Opt:Val _ $ Opt:Nil -> 0\n        ? _ -> 1\n    ;\n;\n"
				)),
				"can never apply",
			);
			fails(
				&m("let f\n    : Nat -> Nat\n    = @ ? 1 $ 2 -> 0\n        ? _ -> 1\n    ;\n;\n"),
				"can never apply",
			);
		});
	}

	#[test]
	fn a_variable_may_not_be_bound_by_two_conjuncts() {
		run(|| {
			fails(
				&m("let f\n    : (Nat * Nat) -> Nat\n    = @ ? x $ (x * y) -> y ;\n;\n"),
				"bound twice",
			);
		});
	}

	#[test]
	fn a_conjunct_must_fit_the_type_of_the_value() {
		run(|| {
			fails(
				&m("let f\n    : Nat -> Nat\n    = @ ? n $ (a * b) -> n ;\n;\n"),
				"cannot match a value of type",
			);
		});
	}

	#[test]
	fn the_alias_keeps_the_index_of_an_indexed_family() {
		run(|| {
			// `v` is the very vector that was split, so it still has type `Vec (S n) a`
			ok(&m(&format!(
				"{VEC}let same : [a : Type] -> [n : Nat] -> Vec (Nat:Succ n) a -> Vec (Nat:Succ n) a\n    = @ ? v $ Vec:Cons (x * _) -> v ;\n;\n"
			)));
			ok(&m(&format!(
				"{VEC}let hd : [a : Type] -> [n : Nat] -> Vec (Nat:Succ n) a -> a\n    = @ ? v $ Vec:Cons (x * _) -> x ;\n;\n"
			)));
		});
	}

	#[test]
	fn works_in_several_columns() {
		run(|| {
			ok(&m(
				"let f\n    : Nat -> Nat -> Nat\n    = @ ? n $ 0, m -> m\n        ? n, m $ 1 -> n\n        ? _, _ -> 0\n    ;\n;\n",
			));
		});
	}
}

#[test]
fn an_unannotated_function_is_generalized() {
	run(|| {
		// each use picks its own type
		ok("module Main |=\n\
			let ident = @ x -> x ;;\n\
			let compose = @ f, g, x -> f (g x) ;;\n\
			let a : Nat = ident 3\n;\n\
			let b : Bool = ident Bool:True\n;\n\
			let c : Nat = compose ident ident 2\n;\n");
		// its type is what the body makes it, not more general
		fails(
			"module Main |=\n\
			let inc = @ x -> Nat:Succ x ;;\n\
			let bad : Bool = inc 1\n;\n",
			"mismatch",
		);
	});
}

const FN_PRELUDE: &str = "module Main |=\n\
let Fn : Nat -> Type -> Type -> Type\n\
    = @\n\
        ? Nat:Zero,   a, b -> b\n\
        ? Nat:Succ n, a, b -> a -> Fn n a b\n\
    ;\n\
;\n";

#[test]
fn stuck_matches_are_unified_by_scrutinee_and_branches() {
	run(|| {
		// `Fn n ?a ?b =?= Fn n a b` must solve `?a` and `?b` from the branches. It used to
		// succeed without solving them, and `?a` was later defaulted to `Unit`.
		ok(&format!(
			"{FN_PRELUDE}\
let keep : [a : Type] -> [b : Type] -> (n : Nat) -> Fn n a b -> Fn n a b\n    = @ n, g -> g ;\n;\n\
let use_it : [a : Type] -> [b : Type] -> (n : Nat) -> Fn (Nat:Succ n) a b -> a -> Fn n a b\n    = @ n, g, x -> keep n (g x) ;\n;\n"
		));
		// and two stuck matches that really differ are not equal
		fails(
			&format!(
				"{FN_PRELUDE}\
let bad : [a : Type] -> [b : Type] -> (n : Nat) -> (m : Nat) -> Fn n a b -> Fn m a b\n    = @ n, m, g -> g ;\n;\n"
			),
			"type mismatch",
		);
	});
}

const ARGS_PRELUDE: &str = "module Main |=\n\
let Args : Type\n    = ArgsNil + ArgsCons\n& ArgsNil : Args\n& ArgsCons : (Type * Args) -> Args\n;\n\
let Fn : Args -> Type -> Type\n\
    = @\n\
        ? Args:ArgsNil,             b -> b\n\
        ? Args:ArgsCons (a * rest), b -> a -> Fn rest b\n\
    ;\n\
;\n";

const COMPN: &str = "\
let compn : [as : Args] -> [b : Type] -> [c : Type] -> (b -> c) -> Fn as b -> Fn as c\n\
    = @ f, g -> go as f g ;\n\
& go : [b : Type] -> [c : Type] -> (as : Args) -> (b -> c) -> Fn as b -> Fn as c\n\
    = @\n\
        ? Args:ArgsNil,             f, g -> f g\n\
        ? Args:ArgsCons (a * rest), f, g -> @ x -> go rest f (g x) ;\n\
    ;\n\
;\n";

#[test]
fn implicit_arity_is_found_by_narrowing() {
	run(|| {
		// the arity is read off the type of `g`, whether the result is bound or applied
		ok(&format!(
			"{ARGS_PRELUDE}{COMPN}\
let one : Nat = 1;\n\
let two : Nat = 2;\n\
let five : Nat = 5;\n\
let f0 : Nat = compn (Nat:mul two) five;\n\
let f1 : Nat -> Nat = compn (Nat:mul two) (Nat:add one);\n\
let f2 : Nat -> Nat -> Nat = compn (Nat:mul two) Nat:add;\n\
let f3 : Nat = compn (Nat:mul two) Nat:add one two;\n\
let p : Equal Nat (compn (Nat:mul 2) Nat:add 1 2) 6 = Equal:Refl;\n"
		));
		// a wrong claim about the result is still caught
		fails(
			&format!(
				"{ARGS_PRELUDE}{COMPN}\
let w : Equal Nat (compn (Nat:mul 2) Nat:add 1 2) 7 = Equal:Refl;\n"
			),
			"type mismatch",
		);
		// `idn` leaves the result type open: arities 0, 1 and 2 all fit, so the arity
		// defaults to one argument, which is what composition meant before it was variadic
		ok(&format!(
			"{ARGS_PRELUDE}{COMPN}let idn : [t : Type] -> t -> t = @ x -> x ;;\n\
let amb : Nat -> Nat -> Nat = compn idn Nat:add;\n\
let p : Equal Nat (amb 1 2) 3 = Equal:Refl;\n"
		));
	});
}

#[test]
fn composed_arguments_may_have_different_types() {
	run(|| {
		// `apply : Nat -> (Nat -> Nat) -> Nat` takes two arguments of different types
		let apply = "let apply : Nat -> (Nat -> Nat) -> Nat = @ n, f -> f n ;;\n";
		ok(&format!(
			"{ARGS_PRELUDE}{COMPN}{apply}\
let h : Nat -> (Nat -> Nat) -> Nat = compn (Nat:mul 2) apply;\n\
let p : Equal Nat (compn (Nat:mul 2) apply 5 (Nat:add 1)) 12 = Equal:Refl;\n\
let q : Equal Nat (h 5 (Nat:add 1)) 12 = Equal:Refl;\n"
		));
		// the argument types are checked: the second one is a function, not a number
		fails(
			&format!(
				"{ARGS_PRELUDE}{COMPN}{apply}\
let bad : Nat -> Nat -> Nat = compn (Nat:mul 2) apply;\n"
			),
			"cannot unify",
		);
	});
}

const NAMED_COMPN: &str = "\
let compn : [as : Args] -> [b : Type] -> [c : Type] -> (b -> c) -> Fn as b -> Fn as c\n\
    = @ f, g -> go as f g ;\n\
& go : [b : Type] -> [c : Type] -> (as : Args) -> (b -> c) -> Fn as b -> Fn as c\n\
    = @\n\
        ? Args:ArgsNil,             f, g -> f g\n\
        ? Args:ArgsCons (a * rest), f, g -> @ x -> go rest f (g x) ;\n\
    ;\n\
;\n";

#[test]
fn implicit_arguments_can_be_passed_by_name() {
	run(|| {
		let two = "Args:ArgsCons (Nat * Args:ArgsCons (Nat * Args:ArgsNil))";
		ok(&format!(
			"{ARGS_PRELUDE}{NAMED_COMPN}\
let a : Nat -> Nat -> Nat = compn [as = {two}] (Nat:mul 2) Nat:add;\n\
let b : Equal Nat (compn [as = {two}] (Nat:mul 2) Nat:add 1 2) 6 = Equal:Refl;\n\
let c : Equal Nat (compn [b = Nat] [as = {two}] [c = Nat] (Nat:mul 2) Nat:add 1 2) 6 = Equal:Refl;\n\
let d : Equal Nat (compn [as = Args:ArgsNil] (Nat:mul 2) 5) 10 = Equal:Refl;\n"
		));
		// a name that is not an implicit parameter of the function says which ones are
		fails(
			&format!(
				"{ARGS_PRELUDE}{NAMED_COMPN}let x : Nat = compn [nope = Nat] (Nat:mul 2) 5;\n"
			),
			"no implicit parameter `nope`",
		);
		fails(
			&format!(
				"{ARGS_PRELUDE}{NAMED_COMPN}let x : Nat = compn [nope = Nat] (Nat:mul 2) 5;\n"
			),
			"as, b, c",
		);
		// the same parameter twice
		fails(
			&format!(
				"{ARGS_PRELUDE}{NAMED_COMPN}let x : Nat = compn [as = Args:ArgsNil] [as = Args:ArgsNil] (Nat:mul 2) 5;\n"
			),
			"given twice",
		);
		// the value is checked against the parameter's type
		fails(
			&format!("{ARGS_PRELUDE}{NAMED_COMPN}let x : Nat = compn [as = 5] (Nat:mul 2) 5;\n"),
			"type mismatch",
		);
		// a wrong arity named by hand is still caught against the arguments
		fails(
			&format!(
				"{ARGS_PRELUDE}{NAMED_COMPN}let x : Nat -> Nat = compn [as = Args:ArgsNil] (Nat:mul 2) Nat:add;\n"
			),
			"",
		);
		// only a definition takes implicit arguments by name
		fails(
			&format!("{ARGS_PRELUDE}{NAMED_COMPN}let x : Nat = (@ f -> f 1 ;) [n = 2] (Nat:add 1);\n"),
			"named",
		);
	});
}

#[test]
fn a_list_is_not_mistaken_for_a_named_argument() {
	run(|| {
		ok(&format!(
			"{ARGS_PRELUDE}{NAMED_COMPN}let l : Args = Args:ArgsCons (Nat * Args:ArgsNil);\n\
let m : Equal Nat (compn (Nat:mul 2) (Nat:add 1) 1) 4 = Equal:Refl;\n"
		));
	});
}

#[test]
fn the_arguments_that_follow_settle_an_open_arity() {
	run(|| {
		// `idn` leaves the result type open, so the types alone fit arities 0, 1 and 2; the two
		// arguments that follow make it a call with two arguments
		ok(&format!(
			"{ARGS_PRELUDE}{COMPN}let idn : [t : Type] -> t -> t = @ x -> x ;;\n\
let p : Equal Nat (compn idn Nat:add 1 2) 3 = Equal:Refl;\n\
let q : Equal Nat (compn idn Nat:add 4 5) 9 = Equal:Refl;\n"
		));
		// with no arguments after, the old default (one argument) still holds
		ok(&format!(
			"{ARGS_PRELUDE}{COMPN}let idn : [t : Type] -> t -> t = @ x -> x ;;\n\
let amb : Nat -> Nat -> Nat = compn idn Nat:add;\n\
let p : Equal Nat (amb 1 2) 3 = Equal:Refl;\n"
		));
	});
}
