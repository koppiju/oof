# Editor support

*(since 0.0.4)*

The compiler contains a language server: `oofc lsp` speaks the
[Language Server Protocol](https://microsoft.github.io/language-server-protocol/) on standard input and output. Any
editor with an LSP client can use it; the VS Code extension in `tools/vsc-extension` starts it automatically.

## Diagnostics

While you type, the server checks the open files, including changes that are not saved yet, and shows

- the errors and warnings of the compiler, with secondary locations as related information and notes appended to
  the message;
- once the program has no errors, **every runtime check that remains** after hybrid borrow checking, one diagnostic
  of severity *information* at the instrumented operation (source `oof-hbc`). The message names the entry of the
  [instrumentation report](../../language-reference/book/hbc/report.html) (``runtime bounds check B0001 remains in `main`: index into `a` ``) and
  lists its reasons and the hints how to make it static. A function without such diagnostics performs no runtime
  checks; this is the editor view of driving a program to [static mode](../../language-reference/book/hbc/static-mode.html).

Bookkeeping and blocking operations that remain are shown the same way; `unsafe` assumptions are not shown.

The server runs the pipeline through hybrid borrow checking with the default options of `oofc check` (optimized
analysis, no `--static`); declared `@static` modes apply, so residual checks they forbid appear as errors. It does
not generate code.

## Which program is checked

Every open file is checked as the root module of a program, unless a program checked before already contains it.
Open the file that declares `main` (the root module, see [Modules and `use`](../../language-reference/book/items/modules.html)) together with the
modules you edit: a program whose root declares `main` determines the diagnostics of all its modules, including
modules that are not open. A module checked on its own resolves `src` paths relative to its own directory, which may
report missing modules that the complete program finds.

## VS Code

The extension in `tools/vsc-extension` colours `.oof` files and starts the language server. The setting
`oof.server.path` (default `oofc`) names the compiler executable; leave it empty to use only the colouring.

## Planned

Hover information, go to definition and references are planned for later versions.
