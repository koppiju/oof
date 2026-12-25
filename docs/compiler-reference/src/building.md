# Building the compiler

This page is for those who build `oofc` from its source code or work on it.

It needs Rust and a C compiler:

```sh
cd compiler
cargo build
cargo test               # needs a C compiler (cc) for the runtime and end-to-end tests
cargo test --workspace   # also the fuzzer and poof
```

The generated C code and the runtime are portable C11 (plus GCC/clang builtins); they are compiled with the system C
compiler `cc` (or `$CC`) on Linux (GCC or clang) and macOS (Apple clang, also on arm64).

The compiler can also be started from the source tree:

```sh
cargo run -- build program.oof -o program   # compile to an executable
cargo run -- check program.oof --report     # check only and print the instrumentation report
```

`cargo install --path tools/poof`, run in the root of the repository, installs the build tool [`poof`](poof.md).

## Repository layout

| Path | Content |
|---|---|
| `compiler/src/driver.rs` | the pipeline and the `build` / `check` command line |
| `compiler/src/datastructures` | span, IRs (`ir/ast.rs`, `ir/hir.rs`, `ir/mir.rs`), types/definitions/signatures (`types/`) |
| `compiler/src/passes` | numbered passes: `01_lexer`, `02_parser`, `03_resolver`, `04_type_checker`, `05_monomorphization` (instances of generic items), `06_mir_build` (incl. drop elaboration), `07_hbc` (hybrid borrow checking), `08_report`, `09_codegen` (C code generation) |
| `compiler/src/runtime` | the C runtime library `oofrt` |
| `compiler/src/lsp` | the language server (`oofc lsp`) |
| `compiler/src/utils` | diagnostics (`diag/`: plain and pretty rendering), item paths and locations |
| `compiler/tests` | tests; `tests/programs` contains end-to-end programs |
| `compiler/fuzz` | soundness fuzzer for hybrid borrow checking (`cargo run -p oof-fuzz`) |
| `tools/poof` | the build tool `poof`: `poof.toml` with settings and modes, `new`, `init`, `build`, `run`, `check`, `report`, `clean` (`cargo run -p poof`) |
| `docs/language-reference` | the language reference (mdBook) |
| `docs/compiler-reference` | the compiler reference (mdBook) |
| `docs/stdlib-reference` | the standard library reference (mdBook) |
| `tools/vsc-extension` | VS Code extension: syntax colouring, starts `oofc lsp` |
| `tools/vim-extension` | Vim / Neovim package: syntax colouring, indentation, starts `oofc lsp` (Neovim LSP, vim-lsp) |
