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

### Half-written code

*(since 0.0.5)* A syntax error does not hide the diagnostics of the rest of the file:

- the parser resumes at the next statement after an error inside a block, and at the next item after an error in
  an item;
- a block that is not closed yet ends before the next line that starts an item (a function header, `struct`,
  `impl`, `use`, an attribute, ...) at the indentation of the enclosing item, with the error
  ``expected `}` to close this block before the next item``; the same holds for a field access `p.` that is cut
  off by the next item;
- the program is then still type-checked: the type errors of the items without syntax errors are shown (those of
  an item with a syntax error are not, since they would mostly follow from the syntax error). If an item could not
  be parsed at all, or a `use` failed, only the syntax errors are shown, because the missing names could cause
  errors anywhere. `oofc check` and `oofc build` report the same errors.

## Navigation and hover

*(since 0.0.5)* The server answers these requests from the definition/reference table that the compiler builds after
type checking. The table is also built for programs with errors, as far as type checking got; uses inside generic
functions and of their instances refer to the generic definitions.

- **Hover** shows the declaration of the name under the cursor in source syntax: the type of a local or parameter
  (also an inferred one, `mut usize i`), the type of a field, the signature of a function or method
  (`u0 mut.shift(i32 d)`), the kind of a type (`copy struct Point(i32 x, i32 y)`, `affine struct`, `linear struct`,
  `copy enum Color { Red, Green }`), variants, error sets and error ids, globals and modules, where it is declared
  (*field* in `Point`) and its doc comment (the `///` lines before the declaration). At an operation with a
  remaining runtime check, the hover also shows the entry of the instrumentation report with its reasons and hints.
- **Go to definition** jumps to the declaration of a local, parameter, item, field, method, variant, error id, or
  to the file of a module (`util::` or `use .util`).
- **Find references** lists the uses of the name in all modules of the program (with the declaration if the editor
  asks for it).
- **Document symbols** (the outline) lists the items of a file with their members: the fields of structs, the
  variants of enums, the ids of error sets and the functions of impls and traits.

Requests are answered from the last analysis; after an edit, the next request waits until the program is checked
again.

## Which program is checked

Every open file is checked as the root module of a program, unless a program checked before already contains it.
Open the file that declares `main` (the root module, see [Modules and `use`](../../language-reference/book/items/modules.html)) together with the
modules you edit: a program whose root declares `main` determines the diagnostics of all its modules, including
modules that are not open, and answers the requests about them. A module checked on its own resolves `src` paths
relative to its own directory, which may report missing modules that the complete program finds.

## VS Code

The extension in `tools/vsc-extension` colours `.oof` files and starts the language server. The setting
`oof.server.path` (default `oofc`) names the compiler executable; leave it empty to use only the colouring.

## Planned

Further editor features (completion, rename) may follow in later versions.
