# The self-hosted compiler

This directory is the Iota compiler written in Iota.

| File              | What it is                                       |
| ----------------- | ------------------------------------------------ |
| `lexer.iota`      | module `Lexer`: source text to spanned tokens    |
| `lexer_test.iota` | its tests (run by `tests/run_tests.sh compiler`) |

## Roadmap

Roughly in dependency order.

1. **Lexer** (done).
2. **AST and parser**: the types of `src/parser.rs` (3.2k lines) as Iota data types, then a
   recursive-descent parser over `List Spanned`. Compare with an AST dump.
3. **Modules and visibility**: `main.rs` import loading, `visibility.rs`, `lang.rs`, `prelude/lang.def`.
4. **Core type theory**: `dtt/` (terms, normalisation by evaluation, conversion, checking,
   universe levels, totality, quantities; about 5k lines). The largest single piece of design: it
   decides how terms and binders are represented (de Bruijn levels/indices, `Int` or `Nat`).
5. **Elaboration**: `elab/` (about 9k lines): unification, implicit arguments, classes, matching.
6. **Middle end**: `ir`, `erase`, `spec`, `lift_spec`, `optimize`, then `backend/` up to MIR and
   reference counting.
7. **Codegen**: the Rust back end drives LLVM through `inkwell`, which Iota cannot call.
   `--emit llvm` already writes textual LLVM IR, so the self-hosted back end can print `.ll`
   text and run `clang` through `std/process.iota`, together with `runtime/iota_rt.c`.
8. **Bootstrap**: stage 0 (Rust) builds `compiler/main.iota` into stage 1; stage 1 builds itself into
   stage 2; stage 1 and stage 2 must be identical.
9. **Celebrate**: Yippee :D
