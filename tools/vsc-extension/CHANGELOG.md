# Changelog

## Unreleased

- *(preview)* Raw strings (`r"\d"`, `r#".."#`) and texts over several lines (`""" .. """`, also with `r` or `f`) have the
  colour of strings, and the `r` has that of the `f`.
- *(preview)* Parameters with default values (`u32 width = 20`) are highlighted like other parameters.
- *(preview)* Setting `oof.flags`, passed to the language server: options of `oofc check` such as `--strict`, with which
  the programs are checked.
- *(preview)* `never` is highlighted like the other primitive types.
- *(preview)* `.oof` files have an icon, the logo of oof, in file icon themes that show the icons of languages (such as the
  default theme Seti).
- *(preview)* The colour themes "oof Light" and "oof Dark". Choose one with the command
  "Preferences: Color Theme".
- *(preview)* The colours of these themes are less saturated. The variants of enums, with `some`
  and `none`, have the colour of `pub`, and `true` and `false` have the colour of `mut`.
- *(preview)* In these themes the folders of an import (`std` in `use std.io`) are a fainter shade of the colour of modules
  (scope `entity.name.namespace.folder.oof`).
- *(preview)* In these themes modules have a colour of their own instead of that of types, numbers are a paler green, and
  attributes are bold in "oof Dark" as well.
- *(preview)* `.oof` files are formatted with `poof fmt` on every save, and by "Format Document". Switch it off with
  `"[oof]": { "editor.formatOnSave": false }`. Needs a poof with `poof fmt --stdin`.
- *(preview)* In a poof project, editors indent `.oof` files by the `indent` of the table `[fmt]` in `poof.toml` (4 spaces
  if it is not set), also right after the file is changed. No settings file is written.
- *(preview)* `.oof` files have a ruler where `poof fmt` breaks lines: at the `line-length` of the table `[fmt]` in the
  `poof.toml` of the opened folder, or at column 120. A length other than 120 is written to `.vscode/settings.json`, unless
  you have set `editor.rulers` for oof yourself.
- *(preview)* Setting `oof.inferredAttributes` (default `codelens`), passed to the language server: shows the
  attributes the compiler infers for each function that it does not declare as a code lens above the function
  (`inferred: @pure | @nopanic | … | insert all`), where clicking an attribute writes it on a line of its own above
  the signature; `inlay` shows them as an inlay hint before the return type instead, `off` not at all. Writing one
  of them keeps the lenses of the others. Hovering a lens says what its attribute means and why
  it holds. The hover of a function names them, and why the others do not hold.
- *(preview)* The same setting shows `inferred: @copy` above a struct or enum that is a copy type without being declared
  `@copy`; clicking it writes the attribute.
- *(preview)* The arithmetic checks that remain (an overflow, a division by a divisor that may be 0, a shift amount
  that may be out of range, a negation of the minimum) are shown as entries of the instrumentation report, like the
  other runtime checks (information, source `oof-hbc`), with a hover that explains them and names a way to remove
  them (a precondition as quick fix, a test, a wider type, `+%`/`+|`); the further checks of a function are related
  locations of its first one. Slices whose bounds are not proven are shown as information, like index checks.
- Setting `oof.diagnostics.delay` (default 200 ms): how long the files must stay unchanged after an edit before the
  language server checks them for diagnostics.
- The prefix `f` of an f-string (`f"x = {x}"`) is coloured like the modifier `mut`
  (`storage.modifier.format.oof`); the rest of the literal stays a string. `npm test` also checks that the committed
  grammar is the generated one.
- Debugging: F5 without a launch.json asks for the program's arguments (remembered per file), and a stop in
  the runtime (a panic, a failed runtime check) shows the oof line instead of the runtime's C source; the runtime's
  frames are greyed out in the call stack. The Breakpoints view no longer offers the C++ and Objective-C
  exception breakpoints.
- Debugging (D245): the debug type `oof` runs programs in LLVM's `lldb-dap`. F5 in an `.oof` file builds it
  (`poof build -g` in a poof project, else `oofc build -g`) and debugs it, without a launch.json; breakpoints in
  `.oof` files, stepping, variables shown as oof values (the formatters of `oofc debug-support`), and panics and
  failed runtime checks stop at their oof line. Settings `oof.debug.lldbDap` (path of lldb-dap, default: from the
  PATH) and `oof.debug.poofPath`; launch configuration snippets for a file and a project.
- Shared storage (D244): the contextual modifier `smu` is now `sync` (`sync i64 n`, `&sync T`, `&mut sync T`,
  `*mut sync T`); `smu` is no longer coloured.
- Threads (D232): `spawn` is coloured as a keyword after `thread::` and `.` when a block or a call follows
  (`thread::spawn { .. }`, `tp.spawn f(x)`); `context` is reserved without meaning and shown as an error.
- `catch` takes a value without braces (D241): in `catch e { .. }` the name `e` is coloured as a declared variable,
  while `catch x` without a block is a value.
- Errors are enum values (D228): `errset` is no keyword any more, `empty` and `all` are no built-in types, and
  `|` in a type is the set operator (`!ParseErr | RangeErr`). The prelude's `Result`, `Fallible` and `FromError` are
  coloured like built-in types, `Ok(..)` and `Err(..)` like constants.
- Setting `oof.inlayHints.types` (default on), passed to the language server: shows inferred types as inlay hints
  (`i32 x := 32`, `Map[usize, [char]] m = ..`); clicking a hint writes the type.
- Setting `oof.inlayHints.types.enabled` (default on), passed to the language server: shows inferred types as inlay
  hints (`i32 x := 32`, `Map[usize, [char]] m = ..`); clicking a hint writes the type.
- Setting `oof.inlayHints.types.whenObvious` (default off): also shows the type hints of variables whose initializer
  names the type (`cmd := Command(program)`, `start := Instant::now()`). The switch of the type hints is now
  `oof.inlayHints.types.enabled` (was `oof.inlayHints.types`), since VS Code cannot have a setting below another one.
- The hover of a remaining runtime check shows its details once: the diagnostic's message (which VS Code shows in
  the hover as plain text) is the headline only, and the server's hover lists what is checked, why it can't be
  proven and how to remove it, without repeating the headline.

- Setting `oof.inlayHints.implicitConversions` (default off), passed to the language server: shows the calls of
  `@implicit` constructors as inlay hints around the converted value; without it, the hover names the conversion.
- String literals with escaped quotes in the holes of f-strings (`f"{u32::parse(\"17\")!!}"`, as accepted by the
  compiler since 0.0.9) are coloured as strings and end at their closing `\"`; before, the string ran on to the end
  of the f-string.
- Names in the holes of f-strings (`f"fib({i})"`) are coloured as code, not as the string around them: the string
  scope covers only the text, the quotes and the escapes of an f-string.
- The copies of the library sources that go to definition opens (`<cache>/oof/liboof-*/`) are read-only in the
  editor (configuration default of `files.readonlyInclude`).
- Attributes are one token with their arguments (`@impl(Clone, Fmt)`; `impl` is no keyword there), of the semantic
  token type `attribute`, coloured violet and bold by default (configuration defaults of the extension).
- f-strings (`f"x = {x:>8}"`, 0.0.7): the holes are coloured as code, `{{`/`}}` as escapes and the format
  specification as a placeholder; the `%` placeholders of plain strings are gone.
- `unsafe` and `discard` have the colour of control flow, `as` and the `own` of `#own T` that of modifiers such as
  `mut`; `ignore` is a function of the prelude now and coloured as one.
- Typing `f"` auto-closes the f-string (`f""` with the cursor inside), like `"`; typing the closing quote types over
  it instead of adding another one.

- The TextMate grammar covers the whole language of 0.0.7: all keywords, the contextual modifiers `copy` and `smu`,
  the builtin error sets `empty` and `all`, attributes, types with their sigils (`*mut T`, `&smu T`, `[]mut T`,
  `[T; N]`, function pointers), function and method definitions with their parameters, calls and move calls,
  declared names, paths, fields, numeric literals with suffixes, escapes, the intrinsics of the
  prelude (`unlinked`, `unlocked`, ...) and the reserved words `class` and `static` (marked as errors). It is
  generated by `scripts/build-grammar.js`.
- `samples/showcase.oof`: a program using every construct, for checking the colouring.
- `pub` and `copy` are coloured like enum members (light blue in Dark Modern), and the semantic tokens of the language
  server no longer colour every keyword as a control-flow keyword: declaring keywords, modifiers and `true`, `false`,
  `none`, `some` have token types of their own, mapped to the grammar's scopes (see Colours in the README).
