# The self-hosted compiler

This directory is the Iota compiler written in Iota.

| File               | What it is                                                           |
| ------------------ | -------------------------------------------------------------------- |
| `lexer.iota`       | module `Lexer`: source text to spanned tokens                        |
| `lexer_test.iota`  | its tests (run by `tests/run_tests.sh compiler`)                     |
| `ast.iota`         | module `Ast`: the syntax tree and its printer                        |
| `parser.iota`      | module `Parser`: tokens to `Ast:Program`                             |
| `parser_test.iota` | its tests                                                            |
| `parse_dump.iota`  | prints a file's AST, for `tests/ast_compare.py`                      |
| `lang.iota`        | module `Lang`: the lang manifest (`prelude/lang.def`) and intrinsics |
| `visibility.iota`  | module `Visibility`: the explicit-exports check                      |
| `modules.iota`     | module `Modules`: loading a program and its imports                  |
| `check_files.iota` | loads files and checks them, for `tests/vis_compare.py`              |
| `*_cases/`         | the programs of the visibility and modules tests                     |

## Roadmap

Roughly in dependency order.

1. **Lexer** (done).
2. **AST and parser** (done). `tests/ast_compare.py` compares the parser with the Rust one on every
   `.iota` file of the repo (the AST dumps of `AST_DUMP_DIR=out cargo test ast_dump_repo`); all
   agree. Differences from `src/parser.rs`: expressions carry no spans (items and bindings do);
   constructors take one argument (a product); expressions and types are one type, `Expr`; a
   float keeps its source text; only the first error is
   reported.
3. **Modules and visibility** (done): `lang.iota` (`src/lang.rs` and `prelude/lang.def`, read at
   run time), `visibility.iota` (`src/visibility.rs`) and `modules.iota` (the loader of `main.rs`).
   `tests/vis_compare.py` checks `check_files.iota` against the Rust compiler on every program of
   the repo (same verdict on all of them), and `visibility_test.iota` has the exact messages.
   Differences: privacy errors point at the binding, not at the name (no spans below items); the
   standard library is read from a directory (`std_root`) instead of being embedded; files are
   known by their normalized path, not their real path (`std/fs.iota` does not compile at this
   commit, so there is no `canonicalize`); the `IOTA_VIS_*` report hooks are not ported.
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
