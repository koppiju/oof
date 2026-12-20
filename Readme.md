# oof

oof is a statically typed systems programming language with ownership-based memory management and
**hybrid borrow checking**: references are always safe to use, but the compiler does not have to prove everything up
front. What it can prove costs nothing at run time, what it can refute is a compile error, and everything else is
checked at run time — and **every such check is reported**. Programs can start out as quick prototypes and be
tightened step by step until the report is empty, at which point their memory safety is established entirely at
compile time (and code can demand this with `@static`).

```oof
use std.io

struct Node(
    i32 value,
    ?*mut Node next,    // owner of the next node
    ?&mut Node prev,    // link back to the previous node — cycles of links are fine
)

u8 main() {
    mut head := new Node(1, none, none)
    head.next = some(new Node(2, none, some(&mut *head)))
    io::println(f"{head.next?!.value}")
    0
}   // both nodes are destroyed together; the back link does not get in the way
```

Highlights:

- owners `*mut T` / `*T` (read-only, deeply frozen), freely aliasing links `&T` / `&mut T` (no lifetime
  annotations), optionals `?T`
- an instrumentation report listing every runtime check with its reason and a hint how to remove it
- safe concurrency with structured `context { }` blocks, shared-mutable (`smu`) variables and `lock` blocks
  (in design)
- error sets (`!E`, `catch`, `!`, `!!`), traits, `ext`, C interop

## Status

oof is under active development and grows in versions (see [CHANGELOG.md](CHANGELOG.md)). Version **0.0.1** was the
first release of the new multi-pass compiler: the sequential core of the language with hybrid borrow checking,
the instrumentation report, static mode and a C backend. Version **0.0.2** adds lambdas, collecting `for` loops,
user-defined constructors and several syntax changes, **0.0.3** removes overflow checks the compiler can prove
unnecessary and gives heap objects only the header fields they use, and **0.0.4** adds the language server
(`oofc lsp`) with a VS Code extension and readable error output. **0.0.5** makes structs and enums move types
that must be consumed explicitly unless declared `copy` or `@affine`, replaces `class` by them, and adds hover
and navigation to the language server; every error now explains its reason and gives a hint. **0.0.6** lets
owners say whether their target may change (`*T` / `*mut T`), spells the boolean type `u1`, adds `assume` and
the memory predicates, turns several runtime checks into compile-time obligations, and brings completion,
rename and quick fixes to the language server, a Vim extension and the build tool `poof`. **0.0.7** prints
with f-strings, makes structs and enums affine by default (`@copy`, `@linear`), adds tuples, type aliases,
`ext` types and conditions on parameters and variables that the compiler proves, and groups the report by
check. **0.0.8** ships the standard library `liboof` (`std` on the system abstraction layer `sal` with a POSIX
port for Linux and macOS, and the core library `cix`) with files, processes, networking and collections, adds
wrapping and saturating operators, capability attributes, warnings, `@test` functions and stack checks, and
proves many more bounds checks. Concurrency is included as a preview.

| Part | State in 0.0.8 |
|---|---|
| language reference | written; features of later versions are marked as planned |
| lexer, parser, name resolution, type checking | done |
| monomorphization, MIR construction, drop elaboration | done |
| hybrid borrow checking (runtime checks + static elimination), report, `--static` | done |
| C backend and runtime (`oofrt`) | done |
| language server (`oofc lsp`), VS Code and Vim extensions | diagnostics, runtime checks, hover, go to definition, references, outline, completion, signature help, rename, semantic tokens, quick fixes |
| build tool `poof` | `poof.toml` with settings and modes; `new`, `init`, `build`, `run`, `check`, `test`, `report`, `clean` |
| standard library `liboof` (`std`, `cix`, `sal`) | POSIX port for Linux and macOS; documented in the standard library reference |
| concurrency (`context`, `smu`, `lock`) | preview |

The repository grew out of `mini-oof`, a subset of oof built to demonstrate hybrid borrow checking; its compiler has
been fully replaced by the new pipeline.

## Usage

```sh
cd compiler
cargo run -- build program.oof -o program   # compile to an executable
cargo run -- check program.oof --report     # check only and print the instrumentation report
cargo run -- lsp                            # language server (stdio), see docs/compiler-reference/src/editors.md
```

Options: `--report[=json]`, `--hbc=full` (keep every runtime check), `--static[=bounds]` (remaining runtime checks
are errors), `--ownership-repr=label` (alternative runtime representation of the ownership forest).

Projects can be built with the build tool `poof` (*since 0.0.6*), which reads the compiler settings and named modes
from a `poof.toml` (see [The build tool `poof`](docs/compiler-reference/src/poof.md)):

```sh
cargo install --path tools/poof   # from the repository root
poof new hello && cd hello        # hello/poof.toml, hello/main.oof
poof run                          # builds target/dev/hello and runs it
```

## Documentation

- [Language reference](docs/language-reference) — the language (mdBook: `mdbook serve docs/language-reference`)
- [Compiler reference](docs/compiler-reference) — `oofc`: commands, options, diagnostics, editor support
- [Standard library reference](docs/stdlib-reference) — the `std` modules and built-in operations
- [Hybrid borrow checking](docs/language-reference/src/hbc/index.md) — the memory model
- [Concurrency](docs/language-reference/src/concurrency.md)
- [Differences to mini-oof](docs/language-reference/src/appendix/mini-oof.md)

## Building

```sh
cd compiler
cargo build
cargo test        # needs a C compiler (cc) for the runtime and end-to-end tests
cargo test --workspace   # also the fuzzer and poof
```

The generated C code and the runtime are portable C11 (plus GCC/clang builtins); they are compiled with the system C
compiler `cc` (or `$CC`) on Linux (GCC or clang) and macOS (Apple clang, also on arm64).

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
