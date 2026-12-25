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
  `oof-hbc`) whose hover lists what is checked, why it can't be proven and how to remove it;
- hover (types, signatures, doc comments and the runtime checks that remain at the cursor), go to definition, find
  references and the outline of a file (document symbols), also while the code is half-written.
- *(since 0.0.6)* completion (names in scope, fields and methods after `.`, items after `::`, keywords), signature
  help, rename across the modules of a program, semantic colouring (types and values told apart, mutable variables
  marked) and quick fixes for diagnostics with a mechanical fix (e.g. `class` → `struct`).
- go to definition into the library (`std`, `sal`, `cix`): the server opens read-only copies of the library
  sources from the cache directory, which the extension marks read-only (`files.readonlyInclude` default
  `**/oof/liboof-*/**`).

## Colours

The grammar and the semantic tokens of the language server give every word the same scope, so the colours do not
change when the server starts. In VS Code's default dark themes (Dark Modern, Dark+):

| Words | Scope (grammar) | Semantic token type | Colour |
|---|---|---|---|
| `if` `else` `match` `while` `for` `loop` `in` `return` `break` `continue` `oof` `catch` `assume` `context` `lock` `use` `ext` `unsafe` `discard` | `keyword.control.*` | `keyword` | violet `#C586C0` |
| `struct` `enum` `trait` `impl` `extern` `fn` | `storage.type.*` | `declarationKeyword` | dark blue `#569CD6` |
| `mut` `sync` `override` `as` `own` (of `#own T`) | `storage.modifier.*` | `modifierKeyword` (`sync`: grammar only) | dark blue `#569CD6` |
| `true` `false` `none` `some` | `constant.language.*` | `constantKeyword` | dark blue `#569CD6` |
| `pub` | `storage.modifier.* variable.other.enummember.oof` | `visibilityModifier` | light blue `#4FC1FF` (like variants) |
| `Result` `Fallible` `FromError`, `Ok(..)` `Err(..)` (the prelude's error handling) | `support.type.result.oof`, `support.constant.result.oof` | none (grammar only; the server classifies them as types and variants) | as the theme colours these scopes |
| `new` `typeof` `sizeof`, `this`, `Self` | `keyword.operator.*`, `variable.language.this`, `entity.name.type.self` | none (grammar only) | as the theme colours these scopes |
| attributes with their arguments: `@tls`, `@impl(Clone, Fmt)`, `@!static(bounds)` | `entity.other.attribute-name.oof` (one token) | `attribute` (one token) | violet `#B180D7`, bold (a default of the extension) |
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

## Settings

- `oof.server.path` (default `oofc`): the compiler executable, started as `oofc lsp`. Set it to the full path if
  `oofc` is not on the `PATH`; leave it empty to disable the language server.
- `oof.inlayHints.types.enabled` (default on): show inferred types as inlay hints, before the name of a variable
  declared without a type (`i32 x := 32`, also `for` variables, lambda parameters and unpacked targets) and as the
  inferred type arguments after a generic type written without them (`Map[usize, [char]] m = for ..`). Clicking a
  hint writes the type into the source; long types are cut off with `…` in the hint but written in full.
- `oof.inlayHints.types.whenObvious` (default off): also show the type hint where the initializer names the type
  (`cmd := Command(program)`, `s := Shape::Circle(1.0)`, `start := Instant::now()`). Pattern bindings
  (`if some(x) = ..`, match arms), `catch e` and `lock .. as v` get no type hints either way.
- `oof.inlayHints.implicitConversions` (default off): show the calls of `@implicit` constructors as inlay hints
  around the converted value (`Celsius(` … `)`). Hovering a converted value names the conversion in any case.

## Grammar

`syntaxes/oof.tmLanguage.json` is generated by `scripts/build-grammar.js`, which composes the shared regular
expressions (notably the recursive one for types); edit the script and run `npm run build:grammar`. The sample
`samples/showcase.oof` uses every construct of the language (`oofc check` accepts it) and is the file to look at
after a change.

## Packaging

```sh
npm install
vsce package
```
