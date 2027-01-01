# The self-hosted compiler

This directory is the Iota compiler written in Iota.

| File                              | What it is                                                           |
| --------------------------------- | -------------------------------------------------------------------- |
| `src/parser/lexer.iota`           | module `Lexer`: source text to spanned tokens                        |
| `tests/parser/lexer_test.iota`    | its tests (run by `tests/run_tests.sh compiler`)                     |
| `src/parser/ast.iota`             | module `Ast`: the syntax tree and its printer                        |
| `src/parser/parser.iota`          | module `Parser`: tokens to `Ast:Program`                             |
| `tests/parser/parser_test.iota`   | its tests                                                            |
| `tools/parse_dump.iota`           | prints a file's AST, for `tests/ast_compare.py`                      |
| `src/lang.iota`                   | module `Lang`: the lang manifest (`prelude/lang.def`) and intrinsics |
| `src/visibility.iota`             | module `Visibility`: the explicit-exports check                      |
| `src/modules.iota`                | module `Modules`: loading a program and its imports                  |
| `tools/check_files.iota`          | loads files and checks them, for `tests/vis_compare.py`              |
| `tests/*/*_cases/`                | the programs of the visibility and modules tests                     |
| `DESIGN-dtt.md`                   | how the core type theory (`src/dtt/`) is represented and ported      |
| `src/dtt/level.iota`              | module `Levels`: universe levels and their solvers (`dtt/level.rs`)  |
| `tests/dtt/level_test.iota`       | its tests                                                            |
| `src/dtt/term.iota`               | module `Terms`: kernel terms and their printer (`dtt/term.rs`)       |
| `tests/dtt/term_test.iota`        | its tests                                                            |
| `src/dtt/value.iota`              | module `Values`: values, closures, environments (`dtt/nbe.rs`, types)|
| `src/dtt/kernel.iota`             | module `Kern`: the kernel tables and the monad `N` (fuel, depth)     |
| `tests/dtt/kernel_test.iota`      | its tests                                                            |
| `src/dtt/nbe.iota`                | module `Nbe`: evaluation, application, forcing, primitives, quoting  |
| `tests/dtt/nbe_test.iota`         | its tests                                                            |
| `src/dtt/namemap.iota`            | module `Names`: a persistent map keyed by name, on `IntMap`          |
| `tests/dtt/namemap_test.iota`     | its tests                                                            |
| `src/dtt/data.iota`               | module `Data`: declarations, strict positivity (`dtt/data.rs`)       |
| `tests/dtt/data_test.iota`        | its tests                                                            |
| `src/dtt/total.iota`              | module `Total`: totality and proof families (`dtt/total.rs`)         |
| `tests/dtt/total_test.iota`       | its tests                                                            |
| `src/dtt/quant.iota`              | module `Quant`: quantity checking (`dtt/quant.rs`)                   |
| `tests/dtt/quant_test.iota`       | its tests                                                            |
| `src/dtt/conv.iota`               | module `Conv`: conversion, hints, unifier (`dtt/conv.rs`)            |
| `tests/dtt/conv_test.iota`        | its tests                                                            |
| `src/dtt/check.iota`              | module `Check`: inference, checking, `Case`, `Split` (`dtt/check.rs`) |
| `tests/dtt/check_test.iota`       | its tests                                                            |
| `src/util/intmap.iota`            | module `IntMap`: a persistent map keyed by `Int`                     |
| `tests/util/intmap_test.iota`     | its tests                                                            |
| `src/elab/termutil.iota`          | module `TermUtil`: shifting, substitution, levels (`elab/termutil.rs`)|
| `tests/elab/termutil_test.iota`   | its tests                                                            |
| `src/types.iota`                  | module `Types`: erased types and `TypeInfo` (`types.rs`)             |
| `src/ir.iota`                     | module `Ir`: typed ANF IR, `Term`, type helpers (`ir.rs`)            |
| `src/arith.iota`                  | module `Arith`: type-level arithmetic (`arith.rs`)                   |
| `src/spec.iota`                   | module `Spec`: monomorphization (`spec.rs`)                          |
| `src/optimize.iota`               | module `Optimize`: optimization and lambda lifting (`optimize.rs` + `lift_spec.rs`) |
| `src/erase.iota`                  | module `Erase`: elaborator output to IR (`erase.rs`)                 |
| `src/ffi.iota`                    | module `Ffi`: FFI data types only (`ffi.rs`, data types)              |
| `src/rtprims.iota`                | module `RtPrims`: runtime primitives (`rtprims.rs`)                  |
| `src/backend/mir.iota`            | module `Mir`: monomorphic IR (`backend/mir.rs`)                      |
| `src/backend/abi.iota`            | module `Abi`: runtime symbol names (`backend/abi.rs`)                |
| `src/backend/codegen.iota`        | module `Codegen`: textual LLVM IR code generation (`backend/codegen.rs`) |
| `src/backend/lower_base.iota`     | module `LowerBase`: lowering state, types and canonicalization (`backend/lower.rs`, part 1) |
| `src/backend/lower.iota`          | module `Lower`: IR to MIR (`backend/lower.rs`, part 2; does not elaborate yet) |
| `src/backend/lazy.iota`           | module `Lazy`: lazy evaluation and strictness (`backend/lazy.rs`)    |
| `src/backend/pack.iota`           | module `Pack`: packed constructor fields (`backend/pack.rs`)         |
| `src/backend/refcount.iota`       | module `Refcount`: reference counting and reuse (`backend/refcount.rs`) |
| `src/backend/check.iota`          | module `BackendCheck`: MIR consistency checker (`backend/check.rs`)  |
| `main.iota`                       | module `Main`: self-hosted compiler driver and full pipeline         |

## Roadmap

Roughly in dependency order.

1. **Lexer** (done).
2. **AST and parser** (done). `tests/ast_compare.py` compares the parser with the Rust one on every
   `.iota` file of the repo (the AST dumps of `AST_DUMP_DIR=out cargo test ast_dump_repo`); all
   agree. Differences from `src/parser.rs`: expressions carry no spans (items and bindings do);
   constructors take one argument (a product); expressions and types are one type, `Expr`; a
   float keeps its source text; only the first error is
   reported. Both parsers lower the current `let`/`&` data syntax to the existing `TypeDef`
   sum-of-constructors AST shape, and lower `:Ctor` to a synthetic name starting with `:`;
   explicit `Type:Ctor` names stay as they are.
3. **Modules and visibility** (done): `src/lang.iota` (`src/lang.rs` and `prelude/lang.def`, read at
   run time), `src/visibility.iota` (`src/visibility.rs`) and `src/modules.iota` (the loader of `main.rs`).
   `tests/vis_compare.py` checks `tools/check_files.iota` against the Rust compiler on every program of
   the repo (same verdict on all of them), and `tests/visibility/visibility_test.iota` has the exact messages.
   Differences: privacy errors point at the binding, not at the name (no spans below items); the
   standard library is read from a directory (`std_root`) instead of being embedded; files are
   known by their normalized path, not their real path (`std/fs.iota` does not compile at this
   commit, so there is no `canonicalize`); the `IOTA_VIS_*` report hooks are not ported.
4. **Core type theory** (done): `dtt/` (terms, normalisation by evaluation, conversion,
   checking, universe levels, totality, quantities; about 5k lines). `DESIGN-dtt.md` says how
   terms, values and binders are represented and in what order the files are ported. Done so far:
   `src/dtt/level.iota` (`dtt/level.rs`: levels, `solve`, `solve_open` with variable merging and the
   incremental solver), `src/dtt/term.iota` (`dtt/term.rs`: `Term`, `Qty`, `Lit`, `Prim`, the
   constructors and the printer), and the groundwork of `nbe`: `src/dtt/value.iota` (the value types),
   `src/dtt/kernel.iota` (tables and the monad `N`), `src/dtt/namemap.iota`, and    `src/dtt/nbe.iota` itself
   (`dtt/nbe.rs`: `eval`, `apply`, `force`, `run_case`, `unfold_raw`, `dict_view`, primitives,
   `quote`, `show_value`), `src/dtt/data.iota` (`dtt/data.rs`: the declaration fields, occurrence,
   `max_var`, the application spine, `strictly_positive` and `param_positive`, the declaration
   checks `add_axiom`, `add_def_with`, `add_data` and `check_ctor`, and the built-in tables
   `install_builtins` and `new_kernel`), `src/dtt/total.iota` (`dtt/total.rs`: proof families,
   `must_be_total`, `check_totality`), `src/dtt/quant.iota` (`dtt/quant.rs`: `check_quantities`),
   `src/dtt/conv.iota` (`dtt/conv.rs`: conversion, subtyping, Nat polynomials, hints and `unify`), and
   `src/dtt/check.iota` (`dtt/check.rs`: `infer`, `check`, `infer_sort`, `eval_in`, `with_hints`,
   `infer_case`, `check_split`, `solve_levels`, `prim_type`).
   This completes the port of `src/dtt` (except `tests.rs`, whose cases are in the
   `*_test.iota` files). Next: the elaborator (`src/elab/`).
   - *Checked how:* `tests/dtt/level_test.iota` has the five unit tests of `level.rs` and the level cases of
     `src/dtt/tests.rs`, ported one for one, plus printing, substitution and merging. The Rust
     kernel has no dump of its results and the Rust may not change, so there is no
     `tests/*_compare.py` for it yet (one becomes possible when the elaborator can produce kernel
     terms from source). Instead the solvers were compared with the Rust ones through a throwaway
     hook in a *scratch copy* of the compiler (not committed) that read constraint sets and printed
     the Rust answer: 1,500 random sets and 300 sets biased toward solvable systems (many
     `?a <= ?b <= ?a` cycles, joins on the right, parameters), with `solve` and `solve_open`:
     no difference, no crash. About a third are unsatisfiable or divergent, which Rust and Iota
     both report as an error.
   - *`src/dtt/term.iota` checked how:* `tests/dtt/term_test.iota` prints one term per constructor and the
     awkward cases (shadowed names, variables out of scope, parentheses, characters). The printer
     was also compared with the Rust `Display` through the scratch hook: 300 random terms built
     from one generator that emitted both the Rust and the Iota constructors, covering all 21
     constructors, levels, every kind of literal (control characters, quotes, `é`, an emoji,
     negative numbers and floats) and free variables: no difference.
   - *Differences from `term.rs`:* constructors are `TVar`, `TPi`, ... (a `Type` constructor would
     clash with the universe) and take one product argument; a `Branch` is the pair
     `(ctor * body)`; `Lit:Nat` holds an `Int` (below), not a `BigUint`; a float prints with
     Iota's `show` (not checked against Rust's `Display` for whole numbers: `2.0` is `2` in Rust).
   - *`src/dtt/nbe.iota` checked how:* `tests/dtt/nbe_test.iota` has the evaluation-only cases of `src/dtt/tests.rs`
     (the others go through `check` or `conv`; the ones that compare with `conv`
     print the normal form the Rust test compares to), and cases for the guard against
     recursion that makes no progress, `dict_view`, metas and refinements. The evaluator was also
     compared with the Rust one through the scratch hook: random terms (closures, `let`, pairs,
     Nat primitives, splits on `Nat` and `Bool`, calls of recursive and stuck definitions),
     evaluated and quoted, in the same tables on both sides, same fuel: 350 untyped terms (about
     a third error, with the same message) and 460 well-typed ones, 810 in all, no difference.
     That comparison found one real bug (below), fixed before it was committed.
   - *Differences from `nbe.rs`:* a natural number is an `Int`, so `NatAdd`, `NatMul` and the
     successor of a literal report "natural number too large" where the result does not fit in
     2^31-1 (Rust has a `BigUint`); `same_shape`, which guards `unfold_raw` against a recursive
     call that cannot make progress, compares values structurally (equal literals and universes,
     closures with equal body terms and environments, via `Terms:key`) where Rust asks whether
     they are the same object (`Rc::ptr_eq`). The first version treated every closure as
     different, so `spin (@ x -> ..)` (`spin n = spin n`) looped until the depth limit where Rust
     keeps it folded; the Rust test for that is in `tests/dtt/nbe_test.iota`. A fresh value that happens
     to be equal to an active one is also kept folded here, where Rust unfolds it again until
     fuel runs out. The too-deep error does not say which term (`IOTA_DEBUG_DEEP`). A kernel error is a
     message in `Kern:NErr` together with the meter; `Kern:catch` is where one is recovered from.
   - *`src/dtt/data.iota` checked how:* `tests/dtt/data_test.iota` ports the positivity cases of
     `data_declarations_are_checked` in `src/dtt/tests.rs` (a function out of the family, a
     function into it, and the nested `Box`/`Wrap`/`Bad2`, `List` and `Rose` cases), plus the
     parameter mask (`data_nparams`, parameter positions and their order). It also ports the
     declaration cases of `data_declarations_are_checked` with `add_data`: the checks of
     positivity, field universes, constructor results, parameters unchanged, and rollback of
     a failed declaration; same index-first `Rev` case. On top of those it checks the shape
     and duplicate errors, `add_axiom`, `add_def` and `add_def_with` (body and type errors,
     rollback, stored body and dictionary flags), `level_params` and `ctx_err`. It also checks
     `install_builtins` and `new_kernel` (all data and axiom names, constructor counts and the
     parameter and field counts of `Equal` and `Sum`) and `prim_type` for all primitive kinds.
   - *Differences from `data.rs`:* the tables are `NameMap`s, and `visiting` is a list of
     `(name, parameter)` pairs. `occurs` and `max_var` are exported for the pieces that follow.
     The declaration checks are `K` actions (`src/dtt/conv.iota`); each removes what it inserted before
     it returns an error. `src/dtt/data.iota` imports `src/dtt/check.iota` and `src/dtt/check.iota` imports `src/dtt/data.iota`;
     the loader allows the cycle and the elaborator orders the definitions. `install_builtins`
     uses `add_data` and `add_axiom` in the kernel state; `new_kernel` runs it on an empty table
     with 2,000,000 fuel, as `Kernel::new` does. The universe-level check skips an empty list, as
     the Rust loop does.
   - *`src/dtt/total.iota` checked how:* `tests/dtt/total_test.iota` builds proof-returning and plain definitions
     (structural recursion, non-decreasing and erased recursion, and two mutually recursive
     proofs) and checks `is_proof_family`, `must_be_total` and the messages of `check_totality`.
     It takes the read-only tables as arguments, like `src/dtt/data.iota`; it does not need the kernel
     state monad.
   - *`src/dtt/quant.iota` checked how:* `tests/dtt/quant_test.iota` ports the `quantities` behavior of
     `src/elab/tests.rs`: erased use at run time, erased use in a type, proof-constructor
     arguments, linear dropped/twice/used once, a linear binder under a lambda, and an erased
     argument of a callee. It returns `Either String Unit`; a missing definition is accepted.
     It uses `Total:is_proof_family` and the `Data` accessors, and takes the read-only tables.
   - *`src/dtt/conv.iota` checked how:* `tests/dtt/conv_test.iota` runs conversion on literals, pairs and types,
     Nat addition and multiplication, a polynomial identity, `try_conv` rollback,
     `nat_residual`, hint creation and rewriting, `unify` (variable solution, refinement,
     clash, occurs cycle, stuck values, constructor/literal), `unify_all` and `subtype`. It
     prints one result per test, compared in both optimizer modes.
   - *Differences from `conv.rs`:* conversion and the unifier use the `K` state monad over the
     full `Kernel` (context, constraints, hints, meter, open-levels flag); `N` computations
     run through `lift_n`, which puts the meter back. Constraint truncation keeps constraints
     newest first: a mark is the list length, and rollback drops the prefix. Polynomial
     coefficients are `Int`, monomials are sorted lists of atom indices, and there is no
     `Rc::ptr_eq`, so values are compared structurally. The recursive conversion and unifier
     groups pass the recursive function as a callback to their helpers; this keeps each
     definition's universe-constraint set small enough to elaborate. `rewrite` and
     pattern-matching hints are ported with explicit binding lists instead of mutable slots.
   - *`src/dtt/check.iota` checked how:* `tests/dtt/check_test.iota` builds a small kernel table (`Nat`, `Bool`,
     `Void`, `Equal` with `Refl`, and the globals `id`, `P`, `f`, `fz`, `fs`) and runs cases
     for sorts and cumulativity, universe-level inference and `solve_levels`, polymorphic
     identity, equality over types, rewriting with `using`, primitives and literals, sigma
     splits, `Case` with lambda and plain motives, refinement rollback, and the error messages
     of the malformed cases. It prints one result per test, compared in both optimizer modes.
   - *Differences from `check.rs`:* the local context is `CheckCtx` (a product with accessors,
     kept newest first) so it does not clash with the kernel table `Ctx`. The mutually recursive
     checks (`infer`, `check`, `infer_case`, `check_split`, and their helpers) are ordinary
     top-level functions. The Iota elaborator takes about five minutes on this group; helper
     functions stay small to keep it tractable. `uses_var` and `closure_uses_arg` live here
     because `src/dtt/nbe.iota` did not need them yet; `prim_type` lives here because the earlier part
     of `src/dtt/data.iota` did not need it. `split_args` returns the parameter and index lists as a
     product. Error messages follow `check.rs`; the stuck-placeholder error for `TStuck` is
     raised by `infer`.
   - *Differences from `level.rs`:* constants and offsets are `Int` (saturating at 2^31-1), not
     `u32`; `Level.vars` is a sorted association list, not a `BTreeMap` (same order, so the same
     printing and the same choice of variable to raise); the maps are `IntMap`s, not `HashMap`s
     (see below), so the order in which constraints are re-examined can differ (the result does
     not); the progress callback of `solve_open_progress` is not ported; a system that diverges
     takes about a second and a few seconds' worth of memory churn before the error (Rust: a
     few milliseconds), because it runs all 10,000 rounds.
5. **Elaboration** (in progress): `elab/` (about 9k lines): unification, implicit arguments, classes,
   matching. Started with `src/elab/termutil.iota` (`elab/termutil.rs`: `map_children`, `shift`,
   `subst`, `map_levels`, `levels_of`), checked by `tests/elab/termutil_test.iota`. Next:
   `unify`, `expr`, `classes`, `matching`, `defs`. `trace.rs` (the `-e` progress output with a
   watchdog thread) is not ported yet; the Iota elaborator is pure state code, so synchronous
   progress lines will need to be threaded through `IO` when that module is added. `src/elab/mod.rs`
   (the `Elab` state and lookup helpers) will become the shared `elab` state module once `unify`
   reads its fields.
   - *Differences from `termutil.rs`:* constructor field arity is an explicit callback
     `Name -> Int -> Int` (the kernel's `field_count`, passed by the caller); a callback is an
     ordinary Iota function taking the child and its binder depth; `levels_of` is a direct
     traversal in the same order as `map_levels` instead of a mutable collector, and branches
     carry `(ctor * body)` pairs.
6. **Middle end** (port in `compiler/src/`): `types.iota`, `ir.iota`; `arith.iota`; `spec.iota`;
   `optimize.iota` (includes `lift_spec.rs`); `erase.iota`; `ffi.iota`; and `backend/`
   `mir.iota`, `lower_base.iota`, `lower.iota`, `lazy.iota`, `pack.iota`, `refcount.iota`,
   `check.iota`.
   - *Checked so far:* all of the files parse with `target/release/iota <file> --emit mir`.
     `types`, `ir`, `arith`, `spec`, `optimize`, `ffi`, `mir`, `lower_base`, `lower`, `lazy`,
     `pack`, `refcount`, `check` and `erase.iota` also elaborate (then stop at the expected
     missing `Main:main` for library modules). `erase.iota` elaborates cleanly under the Rust
     bootstrap compiler after the elaborator fixes (per-item fuel reset, recursive-unfold
     guard for accumulator recursion, dependency waits between passes, and faster
     universe-level solving and generalization). Its code has been audited against
     `src/erase.rs`.
   - *Known gaps:* `erase.iota` ports the state, walker, expression and arm lowering, constructor
     and primitive lowering, GADT branch pruning, dictionary specialization, and `TypeInfo`
     construction. `lower.iota`
     ports MIR lowering and elaborates, but no runtime MIR test has been run yet.
     `optimize.iota` ports float folding (including exponents), arity raising, beta/inlining,
     lifting, HOF specialization, partial-evaluation filtering, tail-style inlining and a
     one-step case-of-case pass; case-of-case duplicates small outer arms instead of creating
     join-point bindings. `spec.iota` prunes GADT arms. `lift_spec.rs` is merged into
     `optimize.iota` because the two Rust modules import each other and Iota has no cyclic
     imports. Diagnostics are plain strings/lists instead of `Diagnostic`. `ffi.iota` ports the
     data types, `collect`, `libraries`, `wrapper_name` and the C shim generation; a sample shim
     passes `clang -fsyntax-only`, but not every ABI case has been compiled against C.
   - *Bootstrap fixes needed for these files:* item-local transient resets and group retries in
     `src/elab/defs.rs`; global duplicate detection for universe-level constraints and a
     full-sweep solver for very large constraint sets in `src/dtt/level.rs`, `conv.rs`,
     `data.rs`, `mod.rs`, `check.rs` and `src/elab/classes.rs`, `mod.rs`. The 23 level unit
     tests pass.
7. **Codegen** (in progress): the Rust back end drives LLVM through `inkwell`, which Iota cannot call.
   `--emit llvm` already writes textual LLVM IR, so the self-hosted back end prints `.ll`
   text and runs `clang` through `std/process.iota`, together with `runtime/iota_rt.c`.
   `src/rtprims.iota`, `src/backend/abi.iota` and `src/backend/codegen.iota` port the runtime
   primitive table, the runtime symbol names and the code generator. `codegen.iota` returns
   the whole module as a `String` from `Codegen:emit` and covers the runtime representation,
   suspensions and thunks, closures and PAPs, reference counting, cases, primitives, string
   helpers, foreign calls and results, callbacks, CAFs and `iota_main`. All three files
   elaborate cleanly (codegen: about 15 seconds, 1,452 definitions).
   - *Known gaps:* the emitted `.ll` has not been compiled with `clang` or run against
     `runtime/iota_rt.c` yet (no LLVM toolchain in this environment). `compiler/main.iota` wires
     the pipeline (parse through `Codegen:emit`, C shim, runtime and `clang`), but it cannot
     elaborate yet: the merged self-hosted elaborator in `src/elab/elab.iota` still has type and
     definition-order errors under the Rust bootstrap compiler.
8. **Bootstrap**: stage 0 (Rust) builds `compiler/main.iota` into stage 1; stage 1 builds itself into
   stage 2; stage 1 and stage 2 must be identical.
9. **Celebrate**: Yippee :D

## Writing Iota that runs well

Two things found while porting `level.rs`, both from measurements of this compiler; they apply
to everything that follows.

* **A loop written with `cond` takes memory in proportion to its iterations; written as a `match`
  it is constant.** `cond` takes lazy arguments, so a recursive call in one of its branches is not
  a tail call. The same counting loop over 3,000,000 numbers uses 734 MB with `cond` and 11 MB
  (and runs 80 times faster) with the recursive call in a match arm, e.g. on a `Bool` argument
  (`? Bool:True, ... -> result ? Bool:False, ... -> loop ...`). Recursion that is as deep as a
  term is fine; a loop over rounds, passes or a list of unbounded length is not.
* **`std/hashmap.iota` loses memory under repeated updates**: 300,000 inserts into a map of 7 keys
  grew the process by about 700 bytes per insert (209 MB), even in a clean tail-recursive loop;
  `IntMap` (a bit trie, `src/util/intmap.iota`) did the same in constant memory in the solver (11 MB where
  `HashMap` took 311 MB to 1 GB and aborted at a 2 GB limit on some inputs). Cause not found; the
  Rust compiler and `std/hashmap.iota` were not touched. The kernel keys its maps by numbers
  (inference variables, constraints), so it uses `IntMap`; maps keyed by names will need a
  decision when `src/dtt/data.iota` is written.
* **One printer with a four-function cycle failed in the kernel** ("kernel: unknown definition") and
  the same printer with `show_with` as the only recursive function (the helpers take it as an
  argument) did not. A plain cycle of four small functions works, so the trigger is something
  else about that group (not found).
* **Closed constants are normalized at compile time, with a fuel budget per definition**, so a
  long test list built from map operations can fail with "evaluation ran out of fuel" while
  lowering. Keep each test constant small and split the rest (as `tests/dtt/namemap_test.iota` does).

