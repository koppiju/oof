# oof

oof is a statically typed systems programming language with ownership-based memory management and
**hybrid borrow checking**: references are always safe to use, but the compiler does not have to prove everything up
front. What it can prove costs nothing at run time, what it can refute is a compile error, and everything else is
checked at run time — and **every such check is reported**. Programs can start out as quick prototypes and be
tightened step by step until the report is empty, at which point their memory safety is established entirely at
compile time (and code can demand this with `@static`).

```oof
use std.io

@affine struct Node(
    i32 value,
    ?*Node next,        // owner of the next node
    ?&mut Node prev,    // link back to the previous node — cycles of links are fine
)

u8 main() {
    mut head := new Node(1, none, none)
    head.next = some(new Node(2, none, some(&mut *head)))
    io::println("%", head.next?!.value)
    0
}   // both nodes are destroyed together; the back link does not get in the way
```

Highlights:

- owners `*T`, freely aliasing links `&T` / `&mut T` (no lifetime annotations), optionals `?T`
- an instrumentation report listing every runtime check with its reason and a hint how to remove it
- safe concurrency with structured `context { }` blocks, shared-mutable (`sync`) variables and `lock` blocks
  (in design)
- error sets (`!E`, `catch`, `!`, `!!`), traits, `extend`, C interop

> **Preview branch.** This branch is a snapshot of unreleased work (towards 0.0.6–0.0.8: affine types by default, conditions on parameters and variables, tuples,
> language server features, f-strings, owning raw pointers, `poof`, the region and last-use analyses, …).
> Install everything on macOS or Linux with `tools/install/install.sh` (see `tools/install/README.md`).

## Status

oof is under active development and grows in versions (see [CHANGELOG.md](CHANGELOG.md)). Version **0.0.1** was the
first release of the new multi-pass compiler: the sequential core of the language with hybrid borrow checking,
the instrumentation report, static mode and a C backend. Version **0.0.2** adds lambdas, collecting `for` loops,
user-defined constructors and several syntax changes, **0.0.3** removes overflow checks the compiler can prove
unnecessary and gives heap objects only the header fields they use, and **0.0.4** adds the language server
(`oofc lsp`) with a VS Code extension and readable error output. Concurrency is included as a preview.

| Part | State in 0.0.4 |
|---|---|
| language reference | written; features of later versions are marked as planned |
| lexer, parser, name resolution, type checking | done |
| monomorphization, MIR construction, drop elaboration | done |
| hybrid borrow checking (runtime checks + static elimination), report, `--static` | done |
| C backend and runtime (`oofrt`) | done |
| language server (`oofc lsp`), VS Code extension | diagnostics and runtime checks in the editor |
| concurrency (`context`, `sync`, `lock`) | preview |

The repository grew out of `mini-oof`, a subset of oof built to demonstrate hybrid borrow checking; its compiler has
been fully replaced by the new pipeline.

## Usage

Building the compiler needs Rust, a C compiler, clang (the default backend compiles LLVM IR with it) and the SMT
solver z3 (4.13.3 or later) as a library, which proves the conditions the compiler's own facts do not (*preview*):
`pacman -S z3` (Arch), `apt install libz3-dev` (Debian/Ubuntu), `dnf install z3-devel` (Fedora) or `brew install z3`
(macOS). Without a system z3, `cargo build --features bundled-z3` builds it from source and links it statically
(slow: needs CMake and a C++ compiler).

```sh
cd compiler
cargo run -- build program.oof -o program   # compile to an executable
cargo run -- check program.oof --report     # check only and print the instrumentation report
cargo run -- lsp                            # language server (stdio), see docs/compiler-reference/src/editors.md
```

Options: `--report[=json]`, `--hbc=full` (keep every runtime check), `--static[=bounds]` (remaining runtime checks
are errors), `--ownership-repr=label` (alternative runtime representation of the ownership forest).

## Documentation

- [Language reference](docs/language-reference) — the language (mdBook: `mdbook serve docs/language-reference`)
- [Compiler reference](docs/compiler-reference) — `oofc`: commands, options, diagnostics, editor support
- [Standard library reference](docs/stdlib-reference) — the `std` modules and built-in operations
- [poof reference](docs/poof-reference) — the build tool `poof`: projects, `poof.toml`, modes, commands
- [Hybrid borrow checking](docs/language-reference/src/hbc/index.md) — the memory model
- [Concurrency](docs/language-reference/src/concurrency.md)
- [Differences to mini-oof](docs/language-reference/src/appendix/mini-oof.md)

## Building

```sh
cd compiler
cargo build
cargo test        # needs a C compiler (cc) and clang for the runtime and end-to-end tests
cargo test --release --test programs -- --ignored tsan   # the slow ThreadSanitizer run (clang)
```

See [Testing the compiler](docs/compiler-reference/src/testing.md) for the other test commands.

## Repository layout

| Path | Content |
|---|---|
| `compiler/src/driver.rs` | the pipeline and the `build` / `check` command line |
| `compiler/src/datastructures` | span, IRs (`ir/ast.rs`, `ir/hir.rs`, `ir/mir.rs`), types/definitions/signatures (`types/`) |
| `compiler/src/passes` | numbered passes: `01_lexer`, `02_parser`, `03_resolver`, `04_type_checker`, `05_monomorphization` (instances of generic items), `06_mir_build` (incl. drop elaboration), `07_hbc` (hybrid borrow checking), `08_report`, `09_c_parts` (the C parts: types, glue, data, entry; the build), `10_llvm` (LLVM IR of the functions) |
| `compiler/src/runtime` | the C runtime library `oofrt` |
| `compiler/src/lsp` | the language server (`oofc lsp`) |
| `compiler/src/utils` | diagnostics (`diag/`: plain and pretty rendering), item paths and locations |
| `compiler/tests` | tests; `tests/programs` contains end-to-end programs |
| `compiler/fuzz` | soundness fuzzer for hybrid borrow checking (`cargo run -p oof-fuzz`) |
| `docs/language-reference` | the language reference (mdBook) |
| `docs/compiler-reference` | the compiler reference (mdBook) |
| `docs/stdlib-reference` | the standard library reference (mdBook) |
| `docs/poof-reference` | the reference of the build tool `poof` (mdBook) |
| `tools/poof` | the build tool `poof` (see the poof reference) |
| `tools/vsc-extension` | VS Code extension: syntax colouring, starts `oofc lsp` |
