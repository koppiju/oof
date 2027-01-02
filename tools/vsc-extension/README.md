# oof for VS Code

Language support for oof (`.oof`) files:

- syntax colouring (TextMate grammar, works without the compiler): keywords and the contextual modifier `sync`,
  attributes (`@copy`, `@linear`, `@impl(Clone)`, `@!strict`), primitive and user types with their sigils (`?*mut Node`,
  `&mut sync i64`, `[]mut T`, `[T; N]`, `fn i32 (i32) !E`), function and method definitions (`T name(`, `T .name(`,
  `T mut.name(`), calls, move calls (`p->join()`), parameters and declared names, `::` paths, fields, numeric
  literals with suffixes, character and string literals with escapes, f-strings with their holes as code, constants
  in capitals, the error operators (`!`, `!!`, `?!`), and doc, line and nested block comments; the reserved words
  `class` and `static` and invalid escapes are marked as errors. The scopes are the standard TextMate names
  (`keyword.control`, `storage.type`, `entity.name.function`, `support.type.primitive`, ...), so every common theme
  colours them;
- diagnostics from the oof language server `oofc lsp`: compiler errors and warnings while you type, and every
  runtime check that hybrid borrow checking could not remove, shown as an information diagnostic (source
  `oof-hbc`) whose hover lists what is checked, why it can't be proven and how to remove it; *(preview)* the
  arithmetic checks of the report (overflow, division by zero, shift amount, negation) and slices with unproven
  bounds are shown the same way;
- debugging with lldb-dap (see [Debugging](#debugging));
- hover (types, signatures, doc comments and the runtime checks that remain at the cursor), go to definition, find
  references and the outline of a file (document symbols), also while the code is half-written.
- *(since 0.0.6)* completion (names in scope, fields and methods after `.`, items after `::`, keywords), signature
  help, rename across the modules of a program, semantic colouring (types and values told apart, mutable variables
  marked) and quick fixes for diagnostics with a mechanical fix (e.g. `class` → `struct`).
- go to definition into the library (`std`, `sal`, `cix`): the server opens read-only copies of the library
  sources from the cache directory, which the extension marks read-only (`files.readonlyInclude` default
  `**/oof/liboof-*/**`).

## Debugging

*Preview (D245).* The debug type `oof` debugs oof programs with LLVM's `lldb-dap`:

- **F5** in an `.oof` file without a `launch.json` builds and debugs it: a file in a poof project (a `poof.toml` in
  its directory or above) debugs the project, built with `poof build -g`; any other file is built with
  `oofc build -g <file> -o <file without .oof>`. The build output goes to the output channel "oof debug"; a failed
  build stops the launch. It first asks for the program's command line arguments (remembered per file; quotes and
  backslashes as in a shell); a launch configuration with `args` does not ask.
- Breakpoints in `.oof` files, stepping, the call stack, watch expressions, and the variables shown as oof values
  (`[char]` as text, `[T]` as its elements, `?T` as `none`/`some(..)`, enums as their variant, links as their
  targets, `Map` as its entries), with the formatters of `oofc debug-support`.
- A panic or failed runtime check stops the program at the oof line of the failing operation: the frames of the
  runtime and the compiler's C glue stay in the call stack but are greyed out, and VS Code shows the innermost oof
  frame.

A launch configuration (Run and Debug → "create a launch.json file" → oof, or the snippets "oof: Debug the current
file" / "oof: Debug a poof project"):

```json
{
  "type": "oof",
  "request": "launch",
  "name": "Debug the project",
  "program": "${workspaceFolder}/src/main.oof",
  "args": ["input.txt"]
}
```

| Attribute | Meaning |
|---|---|
| `program` | an `.oof` file (built first, as above) or an executable built with debug information |
| `args`, `cwd`, `env`, `stopOnEntry` | as for any program (`cwd` defaults to the project's or the file's directory) |
| `mode` | the poof mode a project is built in (default `dev`) |
| `build` | `false`: do not build first |

Any other attribute of lldb-dap (`initCommands`, `preRunCommands`, `sourceMap`, ...) is passed on; the extension
adds its own commands in front of `initCommands` and `preRunCommands`.

It needs `lldb-dap` (shipped with LLDB; before LLVM 18 it was called `lldb-vscode`) with Python, clang (the
compiler's LLVM backend emits the debug information) and the compiler. Manual check after a change: open
`tests/debugging/locals.oof` of the compiler, set a breakpoint on line 30, press F5: the program stops there, the
variables show `name = "oof"`, `nums` with 4 elements, `maybe = some(7)`, `s = Rect(w: 2, h: 3)`; F10 goes to
line 31; `tests/debugging/panic.oof` stops at line 7. `npm test` checks the resolution of the configurations.

## Colours

The grammar and the semantic tokens of the language server give every word the same scope, so the colours do not
change when the server starts. In VS Code's default dark themes (Dark Modern, Dark+):

| Words | Scope (grammar) | Semantic token type | Colour |
|---|---|---|---|
| `if` `else` `match` `while` `for` `loop` `in` `return` `break` `continue` `oof` `catch` `assume` `context` `lock` `use` `ext` `unsafe` `discard` | `keyword.control.*` | `keyword` | violet `#C586C0` |
| `struct` `enum` `trait` `impl` `extern` `fn` | `storage.type.*` | `declarationKeyword` | dark blue `#569CD6` |
| `mut` `sync` `as` `own` (of `#own T`) | `storage.modifier.*` | `modifierKeyword` (`sync`: grammar only) | dark blue `#569CD6` |
| `override` | `storage.modifier.override.oof` | `overrideModifier` | dark blue `#569CD6` |
| `true` `false` | `constant.language.*` | `constantKeyword` | dark blue `#569CD6` |
| `none` `some` | `constant.language.*` | `variantKeyword` | dark blue `#569CD6` |
| `pub` | `storage.modifier.* variable.other.enummember.oof` | `visibilityModifier` | light blue `#4FC1FF` (like variants) |
| `Result` `Fallible` `FromError`, `Ok(..)` `Err(..)` (the prelude's error handling) | `support.type.result.oof`, `support.constant.result.oof` | none (grammar only; the server classifies them as types and variants) | as the theme colours these scopes |
| `new` `typeof` `sizeof`, `this`, `Self` | `keyword.operator.*`, `variable.language.this`, `entity.name.type.self` | none (grammar only) | as the theme colours these scopes |
| attributes with their arguments: `@tls`, `@impl(Clone, Fmt)`, `@!static(bounds)` | `entity.other.attribute-name.oof` (one token) | `attribute` (one token) | violet `#B180D7`, bold (a default of the extension) |
| the prefix `f` of an f-string `f"..."` | `storage.modifier.format.oof` | none (grammar only) | blue `#569CD6`, like `mut` |
| f-string holes `f"x = {x:>8}"` | `meta.embedded.line.oof` (code), `constant.other.placeholder.oof` (`:>8`) | the words in the hole | as code |

The colours come from the theme files of VS Code (`theme-defaults/themes/dark_vs.json`, included by
`dark_plus.json` and `dark_modern.json`): `storage`, `storage.type`, `storage.modifier` and `constant.language` are
`#569CD6`, `keyword.control` is `#C586C0`, `variable.other.enummember` is `#4FC1FF`. VS Code colours the standard
semantic token type `keyword` like `keyword.control`, which is why only control-flow keywords use it; the custom
types are declared in `package.json` (`contributes.semanticTokenTypes`) and mapped to the scopes above
(`contributes.semanticTokenScopes`), so other themes colour them like the grammar's scopes as well. Attributes have no
colour of their own in the default themes; the extension contributes one (`contributes.configurationDefaults`: a
semantic token rule `attribute:oof` and a TextMate rule for `entity.other.attribute-name.oof`), which user settings
override.

### The themes "oof Light" and "oof Dark"

The extension offers two colour themes; choose one with the command "Preferences: Color Theme". Declaration keywords
(`struct`), modifiers (`mut`), `true` and `false` share a colour; so do `pub`, `override` and the variants of enums,
with `some` and `none`. Variables and fields have the colour of the text. Modules have a colour of their own, with a
fainter shade for the folders before them (`std` in `use std.io`), and attributes are bold.

The themes are generated by `npm run build:themes` from the palettes in `scripts/build-themes.js`: change the palettes, not
the files in `themes/`.

## Settings

- `oof.server.path` (default `oofc`): the compiler executable, started as `oofc lsp`. Set it to the full path if
  `oofc` is not on the `PATH`; leave it empty to disable the language server.
- `oof.debug.lldbDap` (default empty): the path of `lldb-dap`; empty: the first `lldb-dap` (or `lldb-dap-<N>`,
  `lldb-vscode`) on the `PATH`. Without one, a launch fails with a message that says so.
- `oof.debug.poofPath` (default `poof`): the build tool that formats `.oof` files on save (`poof fmt`) and
  builds a project before it is debugged.
- `oof.inlayHints.types.enabled` (default on): show inferred types as inlay hints, before the name of a variable
  declared without a type (`i32 x := 32`, also `for` variables, lambda parameters and unpacked targets) and as the
  inferred type arguments after a generic type written without them (`Map[usize, [char]] m = for ..`). Clicking a
  hint writes the type into the source; long types are cut off with `…` in the hint but written in full.
- `oof.inlayHints.types.whenObvious` (default off): also show the type hint where the initializer names the type
  (`cmd := Command(program)`, `s := Shape::Circle(1.0)`, `start := Instant::now()`). Pattern bindings
  (`if some(x) = ..`, match arms), `catch e` and `lock .. as v` get no type hints either way.
- `oof.inlayHints.implicitConversions` (default off): show the calls of `@implicit` constructors as inlay hints
  around the converted value (`Celsius(` … `)`). Hovering a converted value names the conversion in any case.
- `oof.inferredAttributes` (default `codelens`): where the attributes the compiler infers for each function that it
  does not declare (`@pure`, `@nopanic`, `@noalloc`, `@nowait`, `@halts`) show: `codelens` above the function
  (`inferred: @pure | @nopanic | … | insert all`; clicking an attribute writes it on a line of its own above the
  signature; `inferred: @copy` above a struct or enum that is copied), `inlay` as an inlay hint before the return type, or `off`. Hovering a function names its inferred and
  declared attributes, and why the others do not hold, in any case.

## Grammar

`syntaxes/oof.tmLanguage.json` is generated by `scripts/build-grammar.js`, which composes the shared regular
expressions (notably the recursive one for types); edit the script and run `npm run build:grammar`. The sample
`samples/showcase.oof` uses every construct of the language (`oofc check` accepts it) and is the file to look at
after a change.

## Packaging

The list `files` in `package.json` names what the package contains. There must be no `.vscodeignore` beside it: `vsce` rejects
a folder that has both.

```sh
npm install
npx @vscode/vsce@3 package
```
