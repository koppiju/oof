# Building the compiler

This page is for those who build `oofc` from its source code or work on it.

It needs Rust, a C compiler, clang (the default backend compiles LLVM IR with it) and the SMT solver z3 (4.13.3 or later)
as a library, which proves the conditions the compiler's own facts do not:

| System | Command that installs z3 |
|---|---|
| Arch | `pacman -S z3` |
| Debian, Ubuntu | `apt install libz3-dev` |
| Fedora | `dnf install z3-devel` |
| macOS | `brew install z3` |
| Windows | `tools\install\install.ps1` downloads it |

Without a system z3, `cargo build --features bundled-z3` builds it from source and links it statically. That is slow and
needs CMake and a C++ compiler.

To run `cargo build` by hand on Windows, set the two variables that `install.ps1` sets: `Z3_LIBRARY_PATH_OVERRIDE` to the folder
`bin` of z3, and `RUSTFLAGS` to `-C link-self-contained=yes`. Without the second, Rust links with the
`x86_64-w64-mingw32-gcc` of LLVM-MinGW, which lacks the libraries of GCC (`unable to find library -lgcc_eh`).

```sh
cd compiler
cargo build
cargo run -- build program.oof -o program   # compile to an executable
cargo run -- check program.oof --report     # check only and print the instrumentation report
```

[Testing the compiler](testing.md) describes the tests. `tools/install/install.sh` (on Windows `install.ps1`) installs `oofc`, `poof` and the VS Code
extension from the source tree.

## Repository layout

| Path | Content |
|---|---|
| `compiler/src/driver.rs` | the pipeline and the `build` / `check` command line |
| `compiler/src/datastructures` | span, IRs (`ir/ast.rs`, `ir/hir.rs`, `ir/mir.rs`), types/definitions/signatures (`types/`) |
| `compiler/src/passes` | numbered passes: `01_lexer`, `02_parser`, `03_resolver`, `04_type_checker`, `05_monomorphization` (instances of generic items), `06_mir_build` (incl. drop elaboration), `07_hbc` (hybrid borrow checking), `08_report`, `09_c_parts` (the C parts: types, glue, data, entry; the build), `10_llvm` (LLVM IR of the functions) |
| `compiler/src/runtime` | the C runtime library `oofrt` |
| `compiler/src/lsp` | the language server (`oofc lsp`) |
| `compiler/src/utils` | diagnostics (`diag/`: plain and pretty rendering), item paths and locations |
| `compiler/tests` | tests; `tests/programs` contains end-to-end programs, `tests/commands` programs that tests run with arguments and input |
| `docs/language-reference` | the language reference (mdBook) |
| `docs/compiler-reference` | the compiler reference (mdBook) |
| `docs/stdlib-reference` | the standard library reference (mdBook) |
| `docs/poof-reference` | the reference of the build tool `poof` (mdBook) |
| `tools/poof` | the build tool `poof` (see the poof reference) |
| `tools/book-code` | collects hovers and errors of the book examples for the website |
| `tools/fuzz/soundness` | soundness fuzzer for hybrid borrow checking (`cargo run -p oof-fuzz`) |
| `tools/fuzz/differential` | differential fuzzer: compares optimized programs with fully checked ones |
| `tools/benches` | generator of large programs, for measuring compile time |
| `tools/vsc-extension` | VS Code extension: syntax colouring, starts `oofc lsp` |
