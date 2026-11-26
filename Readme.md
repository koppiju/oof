# oof

oof is a statically typed systems programming language with ownership-based memory management and
**hybrid borrow checking**: references are always safe to use, but the compiler does not have to prove everything up
front. What it can prove costs nothing at run time, what it can refute is a compile error, and everything else is
checked at run time — and **every such check is reported**. Programs can start out as quick prototypes and be
tightened step by step until the report is empty, at which point their memory safety is established entirely at
compile time (and code can demand this with `@static`).

```oof
use std.io

class Node(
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
- safe concurrency with structured `context { }` blocks, shared-mutable (`smu`) variables and `lock` blocks
  (in design)
- error sets (`!E`, `catch`, `!`, `!!`), traits, `extend`, C interop

## Status

oof is under active development and grows in versions (see [CHANGELOG.md](CHANGELOG.md)). Version **0.0.1** was the
first release of the new multi-pass compiler: the sequential core of the language with hybrid borrow checking,
the instrumentation report, static mode and a C backend. Version **0.0.2** adds lambdas, collecting `for` loops,
user-defined constructors and several syntax changes. Concurrency is included as a preview.

| Part | State in 0.0.2 |
|---|---|
| language reference | written; features of later versions are marked as planned |
| lexer, parser, name resolution, type checking | done |
| monomorphization, MIR construction, drop elaboration | done |
| hybrid borrow checking (runtime checks + static elimination), report, `--static` | done |
| C backend and runtime (`oofrt`) | done |
| concurrency (`context`, `smu`, `lock`) | preview |

The repository grew out of `mini-oof`, a subset of oof built to demonstrate hybrid borrow checking. Its compiler
(front end and static place analysis for `.moof` files) is still contained and is being replaced step by step.

## Usage

```sh
cd compiler
cargo run -- build program.oof -o program   # compile to an executable
cargo run -- check program.oof --report     # check only and print the instrumentation report
cargo run -- lsp                            # language server (stdio), see docs/book/src/tooling/editors.md
```

Options: `--report[=json]`, `--hbc=full` (keep every runtime check), `--static[=bounds]` (remaining runtime checks
are errors), `--ownership-repr=label` (alternative runtime representation of the ownership forest).

## Documentation

- [Language reference](docs/book) — an mdBook: `mdbook serve docs/book`
- [Hybrid borrow checking](docs/book/src/hbc/index.md) — the memory model
- [Concurrency](docs/book/src/concurrency.md)
- [Differences to mini-oof](docs/book/src/appendix/mini-oof.md)

## Building

```sh
cd compiler
cargo build
cargo test        # needs a C compiler (cc) for the runtime and end-to-end tests
```

## Repository layout

| Path | Content |
|---|---|
| `compiler/src/driver.rs` | driver of both pipelines (`build` subcommand: new pipeline) |
| `compiler/src/datastructures` | span, IRs (`ir/ast.rs`, `ir/hir.rs`, `ir/mir.rs`), types/definitions/signatures (`types/`); legacy IRs in `ir/legacy` |
| `compiler/src/passes` | numbered passes: `01_lexer`, `02_parser`, `03_resolver`, `04_type_checker`, `05_monomorphization` (instances of generic items), `06_mir_build` (incl. drop elaboration), `07_hbc` (hybrid borrow checking), `08_report`, `09_codegen` (C code generation) |
| `compiler/src/passes/legacy` | the mini-oof pipeline (being replaced) |
| `compiler/src/runtime` | the C runtime library `oofrt` |
| `compiler/src/utils` | configuration, diagnostics, output |
| `compiler/tests` | tests; `tests/programs` contains end-to-end programs |
| `compiler/fuzz` | soundness fuzzer for hybrid borrow checking (`cargo run -p oof-fuzz`) |
| `docs/book` | the language reference |
| `tools/vsce` | VS Code syntax highlighting |
