# Design note: porting `src/dtt/` (the core type theory)

Step 4 of the roadmap in `README.md`. `src/dtt/` is the kernel that re-checks everything the
elaborator emits: terms, normalisation by evaluation, conversion, checking, universe levels,
totality and quantities (about 5,000 lines without `tests.rs`). This note says how it is
represented in Iota, what is ported as it is and where the port deviates. The Rust is not
touched; every deviation is repeated in `README.md` next to the file it concerns.

## What is ported, in what order

Each piece is its own module and file, with a test under `compiler/tests/<area>/<name>_test.iota`, and is finished
(tests in both optimizer modes, committed) before the next one starts.

| Order | Rust            | Iota                 | Notes                                                       |
| ----- | --------------- | -------------------- | ----------------------------------------------------------- |
| 1     | `level.rs`      | `src/dtt/level.iota`         | levels, `solve`, `solve_open` (merging, incremental solver) |
| 2     | `term.rs`       | `src/dtt/term.iota`          | `Term`, `Qty`, `Lit`, `Prim`, the printer                   |
| 3     | `nbe.rs`        | `src/dtt/nbe.iota`           | values, evaluation, `force`, quoting, primitives            |
| 4     | `data.rs`       | `src/dtt/data.iota`          | positivity, declaration checks, built-ins (done)                   |
| 5     | `conv.rs`       | `src/dtt/conv.iota`          | conversion, subtyping, Nat polynomials, hints, `unify`      |
| 6     | `check.rs`      | `src/dtt/check.iota`         | `infer`, `check`, `Case`, `Split` (done)                    |
| 7     | `total.rs`      | `src/dtt/total.iota`         | totality, proof families (read-only tables)                 |
| 8     | `quant.rs`      | `src/dtt/quant.iota`         | quantities (uses `total` and the read-only tables)          |

The order is the dependency order (`nbe` needs the tables of `data` but only to read them; the
declarations that fill them come later, and the tests of `nbe` fill them by hand).

## Terms and binders

Kept as they are: **terms use de Bruijn indices** (`Var i`, 0 is the innermost binder) and
**values use de Bruijn levels** for variables (`Head:Var l`, counted from the outermost
binder). That split is what the evaluator, `Split` refinements (`(level, value)` pairs) and
quoting rely on, so changing it would change the algorithms, not just their syntax.

* `Term` has the same constructors as the Rust enum, in the same order. A branch of `Case` and
  `Split` is the pair `(ctor index * body)`; `Branch` is not a type of its own.
* A name is a `String` (the Rust `Rc<str>`). Names only matter for printing and for finding
  globals and data types.
* Quantities are `Qty = Zero + One + Many`.
* Constructors take **one** argument in Iota, so `Pi (Qty * Name * Term * Term)` and so on. This
  is the only change to the shape of a constructor.

### Values, closures, environments

`Value`, `Head`, `Elim` and `StuckCase` refer to each other, and Iota has no mutually recursive
types. They are tied through a type parameter, as `Ty e` was in `src/parser/ast.iota`: `Head v`, `Elim v`
and `StuckCase v` are defined over the type of values, and `Value` instantiates them at
itself, `Neutral (Head Value * List (Elim Value))`. A closure is the pair `(Env * Term)`; an
environment is a `List Value` with the *newest binding first*, so `Var i` is `nth i env`.

Deviation: the Rust environment is an `im::Vector` indexed from the back (`vals[len - 1 - i]`,
O(log n)); a list is O(i). Indices are small in practice and the list is persistent and cheap
to extend, which is what closures need. If `nth` shows up in a profile it can become a
balanced tree without touching the callers (they only use `lookup` and `push`).

## Numbers

* `Level` constants and offsets are `u32` with saturating addition in Rust. They are `Int` here,
  saturating at 2^31-1. The solver already gives up above 1,000,000, so nothing observable
  differs.
* `Lit:Nat` is a `BigUint` in Rust. It is an `Int` here, never negative. `Nat` is not the type
  for it: in Iota it is Peano (`Zero + Succ Nat`) represented as a machine word, and its
  arithmetic is a recursion on the first argument, where the kernel's `NatMul` and `NatDiv` on
  literals are constant time. So numbers up to 2^31-1 work and `src/dtt/nbe.iota` has to *check* every
  `NatAdd/NatMul/NatSub/NatDiv/NatMod` for overflow and report an error, not wrap (to be written
  there). Type-level numbers that large do not occur in the tests of the Rust kernel; the parser
  accepts up to 64 bits, so a literal between 2^31 and 2^64 is the one case that works in Rust
  and is an error here.
* `Lit:Int` is `i64` in Rust. The parser only produces literals that fit an `Int`, and the
  kernel only compares them (`IntEq`), so `Int` is enough.
* `Lit:Float` is an `f64`; it is `Float`. `FloatEq` compares with `eq`, as `==` does.

## Maps and ordered data

* `Level.vars` is a `BTreeMap<LVar, u32>`. Its order is observable (`Display`, and the
  solver raises the *first* variable of the right-hand side), so it is a **sorted association
  list**, `Param i` before `Meta j`, then by index. Levels have a handful of variables.
* The solver's `HashMap<u32, Level>`, and anything else keyed by a number (inference variables,
  constraints), is an `IntMap` (`src/util/intmap.iota`, a persistent bit trie), not `std/hashmap.iota`: in
  this compiler a loop that updates a `HashMap` loses memory in proportion to the updates (see
  `README.md`, "Writing Iota that runs well"). Where the iteration order of a `HashMap` could
  change a result in Rust it does not (`touched` only marks constraints to look at again), so the
  Iota order may differ. The kernel's `globals` and `datas` are keyed by name; what to use for
  them is settled in `src/dtt/data.iota`, with the same concern.

## The kernel is a state machine

Almost every Rust function is `&mut self` and returns `Res<_>`: it reads `globals`, `datas`,
`metas`, `refinements`, `hints`, and writes `fuel`, `depth`, `active`, `constraints` and meta
solutions. In Iota this becomes a state monad over a kernel value,

    let K : (a : Type) -> Type
        = K
    & K : (Kernel -> KResult a) -> K a
    ;
    let KResult : (a : Type) -> Type
        = KErr + KOk
    & KErr : (String * Kernel) -> KResult a
    & KOk : (a * Kernel) -> KResult a
    ;
    let Kernel : Type
        = Kernel
    & Kernel : (Ctx * List LevelConstraint * List Hint * Meter * Bool) -> Kernel
    ;

with `Functor/Applicative/Monad` instances like `Parsing` in the parser. Settled now:

* `Res<T>` is `Either String T`; a kernel error is a message (`KernelError` is a `String`).
* `fuel` is state (it is consumed globally). `depth` and `active` are *scoped* (restored after
  each call), so they are kept in the state too, with the same push and pop around the call, to
  keep the code close to the Rust.
* `globals`, `datas` and `hints` are read by the evaluator and written only when declarations
  are added, so they are fields of the kernel but read through accessors.

Settled while writing `src/dtt/kernel.iota`: `nbe.rs` only *reads* the tables (`globals`, `datas`, meta
solutions, refinements) and writes `fuel`, `depth` and `active`. So the monad of `src/dtt/nbe.iota` is
`N a = Ctx -> Meter -> NResult a`, a reader over the tables and a state of the three counters; the
tables are not in the state at all. `src/dtt/conv.iota` adds `K`, a state monad over the full kernel
state (context, constraints, hints, meter and the open-levels flag). `lift_n` runs an `N`
computation in the current `K` state and stores the resulting meter back in the kernel.

A failed `N` computation returns its meter with the error (`NErr (message * meter)`). The Rust
kernel is mutable, so an attempt that fails and is recovered from (`unify` falling back, and
the like) leaves its fuel spent; a monad whose errors dropped the state would silently refund
it. `Kern:catch` is the recovery point and keeps the meter. `Meter` and `Ctx` are plain products
with accessor functions (a record would be the same under another name).

Globals and data types are `Names` maps (`src/dtt/namemap.iota`: an `IntMap` on a hash of the name),
metas an `IntMap`, refinements a list with the newest first (the Rust searches from the back).

## Performance of the Iota code itself

From the level port: a loop must be a tail call in a `match` arm, never in a `cond` branch (the
latter uses memory in proportion to the iterations). From the parser port: elaboration is slow for big matches that return big types, and for
deeply nested lambdas. So: small functions, `cond` and accessors instead of wide matches
over `Term` (it has 21 constructors) with a fallback, no matching through `Maybe` on a big
sum, and no cyclic *values* (every recursive parser or evaluator step is a function).

For `src/dtt/conv.iota`, a mutually recursive group elaborated together can produce millions of
universe constraints, and the solver time and memory grow faster than the group size. The
conversion helpers pass the conversion function as a callback and stay in one chain with
`conv_plain` first. The polynomial reader and the unifier pass their recursive entry point as
a parameter, so their helpers are separate items that solve their constraints alone. Public
definitions (`conv`, `try_conv`, `unify`, `unify_all`, and others) stay visible after these
groups.

For `src/dtt/check.iota`, the checks call each other directly (no callback kit). This keeps the source
close to `check.rs`, but the Iota elaborator takes about five minutes for the one recursive group
of `infer`, `check`, `infer_case`, `check_split` and their helpers. The local context type is
named `CheckCtx` to avoid a clash with the kernel table type `Ctx`.

## How each piece is checked

* A test file per module, `# out:` header lines, run in default and aggressive modes.
* `src/dtt/tests.rs` is the contract of the kernel (1,500 lines of hand-built terms with the
  expected verdicts). Each piece ports the tests that exercise it, case for case, and names
  the Rust test in a comment. `level.rs` has its own five unit tests, ported too.
* The Rust kernel has no dump of its results that does not need a change to the Rust, which is
  not allowed here. For `src/dtt/level.iota` a throwaway hook in a *scratch copy* of the compiler
  (never committed) printed the Rust solver's answers on random constraint sets, and they
  were compared with the Iota solver's; the result is reported in `README.md`. A repo-level
  comparison like `tests/ast_compare.py` becomes possible once the elaborator (step 5) can
  produce kernel terms from source.
