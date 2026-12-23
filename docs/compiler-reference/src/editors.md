# Editor support

*(since 0.0.4)*

The compiler contains a language server: `oofc lsp` speaks the
[Language Server Protocol](https://microsoft.github.io/language-server-protocol/) on standard input and output. Any
editor with an LSP client can use it; the VS Code extension in `tools/vsc-extension` starts it automatically.

## Diagnostics

While you type, the server checks the open files, including changes that are not saved yet, and shows

- the errors and warnings of the compiler (warnings with the severity *warning*, see [Warnings](warnings.md)), with
  secondary locations as related information and notes appended to the message; their mechanical fixes are quick
  fixes (rename an unused variable to `_x`, remove an unneeded `mut` or an unused import, ..);
- once the program has no errors, **every runtime check that remains** after hybrid borrow checking, one diagnostic
  of severity *information* at the instrumented operation (source `oof-hbc`). The message names the entry of the
  [instrumentation report](../../language-reference/book/hbc/report.html) (``runtime check B0001 in `main`: index into `a`, and the compiler cannot
  prove that the index is smaller than the length``); the hover at the operation lists what is checked, why it
  cannot be proven and how to remove it, and the related locations of the entry are related information. A function without such diagnostics performs no runtime
  checks; this is the editor view of driving a program to [static mode](../../language-reference/book/hbc/static-mode.html).

Bookkeeping and blocking operations that remain are shown the same way; entries of `unsafe` contexts are not shown.
*Since 0.2.8 (preview)* the check of an [`assume`](../../language-reference/book/hbc/assume.html) is shown the same
way (``runtime check S0001 in `div`: the program assumes `div != 0`, and checks it at run time``), although the
report lists it only with `--report=all`: it panics like any other check. The other operations the program writes
itself (the locks and views of `lock` blocks) are not shown.
An [`unreachable`](../../language-reference/book/expr/control-flow.html#unreachable) that the compiler cannot prove
is such an entry too (check `N`, *since 0.0.12, preview*): an information note at the expression, whose hover says
how to make the claim provable; a proven one shows nothing.

*Since 0.0.12 (preview).* A **slice** `a[lo..hi]` whose bounds are not proven is no entry of the instrumentation
report, but is shown the same way: severity *information*, like a bounds check.

The **arithmetic checks** of the report (an overflow of `+`, `-`, `*` or of the negation of a signed integer, a
division or remainder by a divisor that may be 0 or `MIN / -1`, a shift by an amount that may be out of range: `V`
and `Z`) are entries like the others (*since 0.0.9-preview*, D-2026-12-17d): an information note at the first such
operation of a function, the further ones as its related locations, each range the operation itself (`s + x` of
`s = s + x`, the whole `s += x`). An arithmetic check panics but never makes the program unsafe, so they can usually
be neglected.

Their hover explains what is checked and why it is not proven, and names a way to make the check static: the
missing precondition (with a quick fix where it is one insertion, ``add the precondition `b != 0` ``), else a test
before the operation (`if s <= 1000 && x <= 1000`, `if d != 0`, `if s < 32`), a mask (`s & 31`), a wider type
(`a as u64 + b as u64`) or the [wrapping and saturating
operators](../../language-reference/book/expr/operators.html#wrapping-and-saturating-arithmetic) (`+%`, `+|`). The
instances of a generic function share one note per slice; the functions of liboof get none.

*Since 0.2.8, preview.* The **termination advice** (D-2026-12-13b) is shown the same way: an information note at
each loop and recursive call of the program's own functions that is not proven to end, and at each call of a
function that may run forever (`@diverges`, or `never` and not proven to halt), with the places that make it so as
related information; the hover explains why and how to prove it. A function declared `@diverges` gets none
([termination](../../language-reference/book/items/capabilities.html#termination-halts-and-diverges)).

*Preview.* An error of a [capability](../../language-reference/book/items/capabilities.html#what-breaks-a-capability)
(`@nowait`, `@nopanic`, `@noalloc`) is shown at every location that breaks it, not once at the function: an error
at each site of the function (`x + 3`, `y / z`, a contended `lock`, a `new`) and one at each call of a function
that breaks the capability, naming the callee; the related information points at the attribute (and, for a call,
along the chain of calls down to a site). An operation whose check would otherwise be a note carries the note's
explanation and quick fix (``add the precondition `z != 0` ``) in its error. The terminal keeps one grouped error
per function. While a program has errors, the editor shows no runtime-check notes, so a site is never marked twice.

Editors show the message of a diagnostic in the hover as plain text, next to the hover of the server. So that
nothing is shown twice, the notes of a diagnostic go where they are shown once: a diagnostic whose notes the hover
shows (a remaining runtime check) has only its headline as message, and the hover shows the notes as a formatted
list without repeating the headline; the hover does not show errors and warnings, so their notes stay part of the
message. The Problems panel shows the headlines and related locations.

The server runs the pipeline through hybrid borrow checking with the default options of `oofc check` (optimized
analysis, no `--static`); declared `@static` and `@strict` modes apply, so residual checks they forbid appear as
errors. It does not generate code.

An error of strict mode for a check that a memory predicate states (`L`, `R`, `A`, `D`) offers a quick
fix that inserts the `assume` before the operation, where the operation starts a line (`assume unlocked` before a
`lock` block, `assume unlinked(buffer)` before a `push`); at the end of a scope the hint names the `assume` instead.
A bounds or arithmetic check that `@strict(bounds)` or `@strict(arith)` forbids offers the same where its condition is
known: first the missing precondition, if there is one, then the `assume` (`assume i < xs.len`) in front of the
statement that contains the operation. If that statement does not start its line, or evaluates the operation only
sometimes (the right side of `&&`, the condition of a `while`), the hint names the `assume` instead.
The warning for an `assume` the compiler proves offers to remove the statement.

*(since 0.0.6)* The pipeline runs in two steps. After an edit, the front end (parsing, name resolution, type
checking and the definition/reference table) runs first, and all requests below are answered from it; the passes
up to hybrid borrow checking then run in the background on a copy of the program, and the diagnostics are published
when they are done. A request never waits for hybrid borrow checking: on a generated program of 15,000 lines, a
hover or completion right after an edit is answered in about 75 ms (it was 380 ms in 0.0.5, when requests waited
for the whole pipeline); the diagnostics follow after about 340 ms. The runtime checks shown by hover are those of
the last completed check.

*Since 0.0.12 (preview).* Typing never waits for the compiler:

- the front end of the edited text runs in the background right away; hover, completion and go to definition are
  answered meanwhile from the last analysis if the edit cannot have moved what they ask about: only one file
  changed, the request is about a top-level item of that file that ends before the first changed line, and the
  answer points at no changed line. Otherwise (and for the other requests) the request waits for the analysis of the
  edited text. An edit in another item can still change such an answer (the signature of a function declared further
  down); it is up to date once the front end is done, a fraction of a second later;
- the diagnostics are checked once the edits pause for the delay of the setting `diagnostics.delay` (200 ms by
  default, see below), so that a burst of keystrokes is checked once, for its last text;
- an edit cancels the check of an older text: the passes stop at their next phase (or the next function of the
  longest analyses) and the newest text is checked instead. *(preview)* The object invariants, the checks proven by
  conditions, the overflow ranges and the call summaries stop at their next function too: on the generated
  50,000-line program, an edit during the object invariants waited up to 8 s for the old check to stop, now about
  1.5 s;
- the diagnostics of the file edited last are published first, then those of the other open files.

*(preview)* A module that is open next to the program that contains it is checked with that program only. Before,
a module whose file name sorts before the program's root (`m20.oof` before `main.oof`) was checked once more as a
program of its own, whose diagnostics were then replaced by the program's: on the generated 14,000-line program of
40 modules, the diagnostics now arrive about 3.0 s after an edit of a module instead of 4.1 s, and a hover or a
completion right after the edit is answered in about 100 ms instead of 150 ms.

On the generated 4,200-line module `m3.oof` of the compile-time corpus (whose check takes about 1.9 s), a hover right
after a keystroke is answered in 4 ms instead of 95 ms, and after a burst of 10 keystrokes 30 ms apart the
diagnostics arrive 2.2 s after the last keystroke instead of 3.4 s (a single keystroke waits the delay longer for its
diagnostics). Once the edits pause, the diagnostics are the same as those of a server that got the last text right
away.

### Half-written code

*(since 0.0.5)* A syntax error does not hide the diagnostics of the rest of the file:

- the parser resumes at the next statement after an error inside a block, and at the next item after an error in
  an item;
- a block that is not closed yet ends before the next line that starts an item (a function header, `struct`,
  `impl`, `use`, an attribute, ...) at the indentation of the enclosing item, with the error
  ``expected `}` to close this block before the next item``; the same holds for a field access `p.` that is cut
  off by the next item;
- *(since 0.0.6)* a block that the end of the file cuts off keeps its function, and a `.` without a name (before
  `}`, a keyword or a new declaration `y := ..` on the next line) keeps its receiver, so that both are type-checked
  and completion works in them;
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
  (`u0 mut.shift(i32 d)`), the kind of a type (`@copy struct Point(i32 x, i32 y)`, `affine struct`, `@linear struct`,
  `@copy enum Color(Red, Green)`), variants, enum sets, globals and modules, where it is declared
  (*field* in `Point`) and its doc comment (the `///` lines before the declaration). At an operation with a
  remaining runtime check, the hover also shows the reasons and hints of the entry of the instrumentation report (its
  headline is the message of the diagnostic there).
  Types are shown under the names of the type aliases of the module (`Text t` for `use [char] as Text`); the hover of
  an alias shows its declaration and, if the declaration names another alias, the expanded type
  (`use Text as Name // = [char]`).
  At a value converted by an `@implicit` constructor, or the name or `=` of the declaration it initializes, the
  hover names the conversion and links to the constructor ("converted to `Map[usize, [char]]` by
  `@implicit init([(K, V)])` of `Map`").
  *(since 0.2.8, preview)* The signature of a function shows its postcondition (`u32 max(u32 a, u32 b) ensure
  max >= a`, `.. assume c` for one checked at run time). At a function, its declaration or a call, the hover names
  the attributes the compiler infers for it, whether it declares them or not: `@pure`, `@nopanic`, `@noalloc`,
  `@nowait`, and `@halts` or `@halts(input)` (*inferred*: `@pure` `@noalloc` `@nowait` `@halts` · *declared*:
  `@nopanic`). For each one that does not hold it gives the first reason in one line, the site or the call that
  passes it on: "not `@nopanic`: `a / b`: a division by zero (or an overflow) is not excluded (line 2)", "not
  `@pure`: calls `greet` (line 18), which has side effects". The attributes come from the checks the server runs
  anyway after an edit (the capability check, the purity check, the termination inference), so they show once the
  diagnostics are published and only for programs without errors; generic functions show none (their instances are
  checked).
- **Inlay hints** show after an error exit the calls by which its error-path destructors (`@implicit(on_error)`)
  give values up (`on error: c->drop(), tx->abort()`)
  and, if the client enables them (setting `inlayHints.implicitConversions`, see below), the calls of `@implicit`
  constructors around the converted value (`Celsius(` … `)`). *(since 0.2.8, preview)* With the setting
  `inferredAttributes` set to `inlay`, they show before the return type of every function the attributes inferred
  for it that it does not declare (`@pure @nopanic @noalloc @nowait @halts f32 div(f32 a, f32 b)`), with the hover
  text as the tooltip.
- **Code lenses** *(since 0.2.8, preview)* show above every function the attributes inferred for it that it does
  not declare (setting `inferredAttributes`, `codelens` by default): one lens per attribute and, for several, one
  that writes them all (`inferred: @pure | @nopanic | @noalloc | @nowait | @halts | insert all`). Attributes are
  written one per line above a function, which an inlay hint cannot show. Clicking a lens runs the command
  `oof.insertAttributes` (`workspace/executeCommand`), and the server has the client apply its edit
  (`workspace/applyEdit`): the attribute on a line of its own right above the signature, with its indentation. An
  attribute the function declares leaves only its own lens; one that does not hold is an error as before, and the
  lenses of the others stay. Until the checks of an edit are done, the lenses show what the checks of the texts
  before inferred for the same functions; the server then asks the client to request the lenses and inlay hints
  again (`workspace/codeLens/refresh`, `workspace/inlayHint/refresh`, if the client supports them).
- **Type hints** (inlay hints, setting `inlayHints.types.enabled`, on by default) show the types the type checker infers
  where they would be written, so `x := 32` reads `i32 x := 32`; clicking a hint writes the type there (an
  inlay hint text edit). A variable declared without a type gets its type before the name: `x := e`, `mut x := e`,
  a `for` variable (`for i32 i in 0..n`; `for &x` gets the linked type, as in `for &T x`), a lambda parameter
  without a type. The targets of `a, b := e` and `for (a, b) in ..` get one hint each, which cannot be clicked:
  unpacking takes no types. A generic type written without its type arguments gets the inferred ones after its
  name: `Map m = for i in 0..10usize { (i, f"{i}") }` shows `[usize, [char]]` after `Map`. Types are spelled as in
  the source (`[char]`, `?&T`, `Map[K, V]`, under the module's type aliases); a label longer than 30 characters is
  cut off with `…`, the tooltip and the inserted text have the whole type. Where the initializer names the type
  (`p := Point(1, 2)`, `s := Shape::Circle(1.0)`, `m := Map::new()`), a hint shows only with the setting
  `inlayHints.types.whenObvious` (off by default). There are none for pattern bindings (`if some(x) = ..`, match
  arms), `catch e` and `lock .. as v` (the pattern or place shows what they bind, hover shows their types) and none
  for a type that is not fully inferred.
- **Go to definition** jumps to the declaration of a local, parameter, item, field, method, variant, or
  to the file of a module (`util::` or `use .util`).
- **Find references** lists the uses of the name in all modules of the program (with the declaration if the editor
  asks for it).
- **Document symbols** (the outline) lists the items of a file with their members: the fields of structs, the
  variants of enums and the functions of impls and traits.

After an edit, a request waits at most for the front end; hover, completion and go to definition usually do not wait at all (see above).

### Navigating into the library

*Since 0.0.12 (preview).* Go to definition, find references and hover work for the names of liboof (`std`, `sal` with the
port's modules, `cix`) as for the program's own: go to definition opens the library source. The library is
embedded in the compiler, so the server writes read-only copies of its sources into the cache directory, in
`<cache>/oof/liboof-<version>-<fingerprint>/` laid out like `liboof/` in the repository (`std/time.oof`,
`sal/ports/posix/time.oof`, `cix/bits.oof`, `sal/api/time.oof`). `<cache>` is `$XDG_CACHE_HOME` if set, otherwise
`~/Library/Caches` on macOS and `~/.cache` elsewhere. The fingerprint is a hash of the embedded sources, so every
build of the compiler gets its own directory and never shows the sources of another build; old directories can be
deleted at any time.

An open library file is answered by the program that uses its module: hover, go to definition (also further into
the library), find references, the outline and semantic tokens work in it. It is never checked on its own and gets
no diagnostics; edits to it have no effect (the compiler always uses its embedded copy). The VS Code extension
marks the copies read-only (`files.readonlyInclude`). Opening a library file whose module no open program uses
gives no answers.

Modules of the program outside the workspace are files on disk and are opened directly. Package dependencies
(`dep.<package>`) are not supported by the compiler yet; once they are, their modules are files too.

## Editing

*(since 0.0.6)*

- **Completion** offers, at a name being written, the locals and parameters visible at the cursor (a local of a
  block that has ended or declared further down is not), the items of the module, its imports and the prelude, the
  primitive types and the keywords that may start a statement (in a function) or an item (at the top level); after
  `.` the fields and methods of the receiver (also of `[T]`: `len`, `push`, `pop`), after `::` the items of a
  module, the variants and associated functions of an enum, the associated functions of a struct or the variants of a
  named enum set. Each entry shows the declaration as detail and its doc comment. The receiver of `.` is typed even in
  half-written code: from its expression if the statement was checked, otherwise from the chain of names `a.b.c`
  before the `.`, starting with a visible local. Private fields and methods are offered only in their module.
  After the `.` of a receiver that `->` may pass by value (a chain of names from a local that reaches no value
  through a link, or a temporary such as `Point::origin()`), the associated functions taking it by value are offered
  too, labelled `->name` with their signature as detail and "moves `obj`" beside the label ("copies `obj`" for a
  value of a copy type, which stays usable); accepting one writes the name and replaces the `.` by `->` (a
  [move call](../../language-reference/book/expr/calls.html#move-calls)). Only the functions of impls covering the
  receiver's instance are offered (`impl Box[u32]` not for a `Box[i64]`). After `->`, only those functions are
  offered (`join` and `cancel` for a future); `>` triggers completion. *Since 0.0.9*, completion also offers
  postfix calls of the free functions visible here (those bound by name in the module, its imports and the prelude,
  and the public functions of the modules imported by name, such as `heap::dealloc`), ranked after the members: after
  `x->` the functions whose first parameter takes `x` by value, after `x.` those taking a link to it. Each is
  labelled with the function's name and shows the call beside it; accepting one replaces the receiver by the call:
  `x->sink` becomes `sink(x)`, `p.show` becomes `show(&p)` (`show(&mut p)` for a `&mut` parameter, `show(l)` for a
  link `l`). A first parameter of a bare type parameter (`T value`) takes anything and is not offered. After
  `p->` for an owning raw pointer `#own T`, which has no consuming functions of its own, the items are
  `ignore` (`ignore(p)`, leaking the memory deliberately) and the visible functions that free it, the same ones the
  hint at a forgotten pointer names, with `unsafe` and the conversion where the function needs them: `buf->`
  offers `heap::dealloc`, which writes `unsafe heap::dealloc(buf)`. After the `.` of a module (`heap.`, in
  an expression, unless a local has that name), the items of the module are offered as after `heap::`, labelled
  `::alloc`, and accepting one replaces the `.` by `::`. In a pattern of a `match`, the variants of
  the matched enum (or of the enums of a matched set) come first; they are written without their enum. After
  `oof::`, the variants of the enclosing function's error type are offered (qualified where two of its enums share
  a name), each with the declaration of its enum. In a `use` or `ext` item, completion offers the roots `std`
  and `src`, after `std.` the modules of the standard library, after `.` or `src.` (and further components) the
  modules and directories there, unsaved files included, and after `::` the public items of the module (*since 0.0.12*, also the items it re-exports with `pub use`, under the name they are bound to: `Kind` for `pub use sal.fs::{ FileKind as Kind }`). *Since
  0.0.7* the separator is corrected on the way: after `use .geo.` the public items of `geo` are offered as well,
  labelled `::Point`, and accepting one writes `use .geo::Point`; after `use std::` the submodules are offered as
  `.io`, and accepting one writes `use std.io`. Also *since 0.0.7*, attributes are completed from the compiler's table of attributes: after `@` (which triggers completion)
  the attributes that apply to the item that follows (`@impl` before a struct, `@tls` before a global, `@implicit`
  in an `impl` block, ...), after `@!` at the start of a module the inner attributes, and inside `@impl(` (and after
  each `,` there; `(` and `,` trigger completion only in attribute arguments) the traits the compiler can implement
  that the attribute does not list yet, without `Clone` for a type with link fields. Each entry says what the attribute does; `@impl` is inserted as `@impl(..)` with the
  cursor between the parentheses, and `@static` and `@strict` are offered with and without a category
  (`(all)`, `(bounds)`, `(arith)`, `(stack)`); inside their parentheses, the categories not written yet are offered.
- **Signature help** shows the declaration of the function, method, constructor (`Point(`) or variant called at
  the cursor and highlights the parameter of the argument being written, counted by the commas before the cursor
  (nested calls and brackets are skipped). In a move call `x->f(` the receiver is the first argument, so the second
  parameter is highlighted.
- **Rename** (with `prepareRename`) changes a local, parameter, item, field, method or variant at its
  declaration and every use in all modules of the program, including the names of named arguments
  (`Point(x: 1)`); a trait method is renamed together with the methods implementing it. It is refused, with the
  reason, for names of the standard library, modules (named by their files), impls and `this`, and when the new
  name is not an identifier or is a keyword or primitive type. The rename does not check whether the new name
  collides with another name in scope.
- **Semantic tokens** classify every name by what it denotes, so that types and values are told apart where the
  syntax cannot (`f[x]` applies a generic function to the type `x` or indexes the array `f`): structs, enums,
  traits, type parameters, primitive types, functions, methods, fields, parameters, locals and globals, variants,
  modules; besides keywords, attributes (`@copy`, `@impl(Clone)`). Mutable
  variables (`mut`, `sync`) carry the modifier `mutable`, declarations `declaration`, names of the standard library
  `defaultLibrary`. A function called with `->` is a method, like one called with `.`. Only the control-flow
  keywords (`if`, `match`, `return`, `use`, ...), `unsafe` and `discard` (*since 0.0.7*) have the type `keyword`; the others
  have types of their own that editors can colour separately: `declarationKeyword` (`struct`, `enum`, `trait`,
  `impl`, `extern`, `fn`), `modifierKeyword` (`mut`, `override`, and since 0.0.7 `as` and the `own` of
  `#own T`), `visibilityModifier` (`pub`) and `constantKeyword` (`true`, `false`, `none`, `some`). The
  operator words (`new`, `typeof`, `sizeof`), `this` and `Self` are left to the editor's syntax
  colouring. Keywords in the holes of f-strings are classified like any others. The VS Code extension maps these
  types to the scopes its grammar uses for the same words.
- **Code actions** offer the mechanical fixes of diagnostics as quick fixes: replacing `class` by `struct` (or
  adding `@linear`), removing the removed attribute `@affine`, declaring a struct `@linear` whose fields cannot be
  destroyed implicitly, rewriting the prefixes `copy struct` / `linear struct` to the attributes `@copy` / `@linear`, removing `static` from a global, replacing the braces of an enum's variant list by parentheses,
  removing `@explicit` or a misplaced `@implicit`, replacing `!!` on an optional by `?!`, and removing `!` or `!!`
  after a value that cannot fail. The same fixes appear as hints in the output of `oofc check`.

## Which program is checked

Every open file is checked as the root module of a program, unless a program checked before already contains it.
Open the file that declares `main` (the root module, see [Modules and `use`](../../language-reference/book/items/modules.html)) together with the
modules you edit: a program whose root declares `main` determines the diagnostics of all its modules, including
modules that are not open, and answers the requests about them. A module checked on its own resolves `src` paths
relative to its own directory, which may report missing modules that the complete program finds.

## VS Code

The extension in `tools/vsc-extension` colours `.oof` files and starts the language server. The setting
`oof.server.path` (default `oofc`) names the compiler executable; leave it empty to use only the colouring.
The settings of the language server:

| Setting | Default | Effect |
|---|---|---|
| `oof.inlayHints.types.enabled` | on | the type hints |
| `oof.inlayHints.types.whenObvious` | off | type hints also where the initializer names the type: `cmd := Command(program)`, `s := Shape::Circle(1.0)`, `start := Instant::now()` (pattern bindings, `catch e` and `lock .. as v` get none either way) |
| `oof.inlayHints.implicitConversions` | off | the implicit constructor calls as inlay hints |
| `oof.inferredAttributes` | `codelens` | *since 0.2.8 (preview)*: where the attributes inferred for each function that it does not declare show: `codelens` above it, `inlay` as an inlay hint before its return type, `off` only on hover |
| `oof.diagnostics.delay` | 200 | *since 0.0.12 (preview)*: how many milliseconds the files must stay unchanged after an edit before they are checked for diagnostics (at most 10000; requests never wait for it) |

The server takes its settings from the `initializationOptions` of `initialize` and from the `oof` section of
`workspace/didChangeConfiguration`, in the form
`{ "inlayHints": { "types": { "enabled": true, "whenObvious": false }, "implicitConversions": false }, "inferredAttributes": "codelens", "diagnostics": { "delay": 200 } }`; other
clients pass them the same way (`"types": true` is short for `"types": { "enabled": true }`).

## Vim and Neovim

*(since 0.0.6)* The package in `tools/vim-extension` (installation in its `README.md`) detects `.oof` files, colours
them, sets the comment string and indents by the nesting of brackets. It starts the language server

- in Neovim with the built-in client: `require("oof").setup({ server_path = "oofc" })` starts `oofc lsp` for every
  `oof` buffer (`vim.lsp.start`); the workspace root is the nearest directory with a `.git` above the file;
- in Vim (or Neovim) with [vim-lsp](https://github.com/prabirshrestha/vim-lsp): the server is registered for the
  filetype `oof`; `g:oof_server_path` (default `oofc`) names the compiler executable.

The inferred attributes of the functions show as code lenses there too (option `inferred_attributes` of `setup`,
`g:oof_inferred_attributes` for vim-lsp: `codelens`, `inlay` or `off`): Neovim shows them above the functions, and
`vim.lsp.codelens.run()` on the line writes the chosen one; vim-lsp lists them with `:LspCodeLens`.

## Planned

Not yet supported: workspace symbols, formatting, a check of the new name of a
rename against the names in scope, and completion of the methods of a type parameter's trait bounds.
