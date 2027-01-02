# Editor support

The compiler contains a *language server*: a program that an editor starts in the background and asks about the code. It
provides, while you type:

- errors, warnings and the runtime checks that remain, at the place in the code,
- completion, and help with the parameters of a call,
- the type and the documentation of the name under the cursor,
- jumping to a declaration, finding all uses, and renaming,
- fixes for errors with one click.

There are extensions for [VS Code](#vs-code) and for [Vim and Neovim](#vim-and-neovim). Any other editor that supports the
[Language Server Protocol](https://microsoft.github.io/language-server-protocol/) can use the server too: configure it to start
`oofc lsp` for `.oof` files.

## VS Code

`tools/install/install.sh` (on Windows `install.ps1`) installs the extension together with the compiler. It colours `.oof` files, starts the language
server and can [debug](debugging.md#in-vs-code) programs. Its settings:

### `oof.server.path` {#setting-server-path}

The compiler to use. The default is `oofc`. If it is empty, the extension only colours the code.

### `oof.inlayHints.types.enabled` {#setting-types}

Whether [types](#types-that-you-did-not-write) that you did not write are shown in the code. On by default.

### `oof.inlayHints.types.whenObvious` {#setting-when-obvious}

Whether they are shown even if the value already names its type, as in `s := Shape::Circle(1.0)`. Off by default.

### `oof.inlayHints.implicitConversions` {#setting-conversions}

Whether conversions that happen automatically are shown in the code, for example `Celsius(` … `)` around a value. Off by
default.

### `oof.inferredAttributes` {#setting-attributes}

Where to show the [attributes](#what-a-function-guarantees) that the compiler has found for a function, and `@copy` for
structs and enums: `codelens`, the default, shows them in a line above the function or type, `inlay` in front of the return
type or the declaration, and `off` only when the mouse is over the
name.

### `oof.diagnostics.delay` {#setting-delay}

How many milliseconds you must stop typing before the program is checked. The default is 200, the maximum 10000.

### `oof.flags` {#setting-flags}

[Options](options.md) of `oofc check` with which the programs are checked, for example `["--strict"]`. The default is an
empty list. An option that the compiler does not know is ignored.

### `oof.debug.lldbDap`, `oof.debug.poofPath` {#setting-debug}

The programs used for debugging; see the README of the extension.

### Colour themes and icon {#themes}

The extension contains the themes "oof Light" and "oof Dark". Choose one with the command
"Preferences: Color Theme". `.oof` files show the logo of oof, if the file icon theme supports icons of languages, as the default
theme Seti does.

### Formatting on save {#setting-format}

VS Code formats an `.oof` file with [`poof fmt`](../../poof-reference/book/formatting.html) whenever you save it. Switch this off with
`"[oof]": { "editor.formatOnSave": false }`. The command "Format Document" works either way. The setting
[`oof.debug.poofPath`](#setting-debug) names the program `poof`.

### Indentation {#indentation}

In a poof project, VS Code indents `.oof` files as [`poof fmt`](../../poof-reference/book/formatting.html#indent) does: by the
`indent` of the table `[fmt]` in `poof.toml`, or by 4 spaces if it is not set. This takes precedence over the setting
`editor.tabSize`, and your settings files stay unchanged.

### Ruler {#ruler}

A vertical line shows where [`poof fmt`](../../poof-reference/book/formatting.html#line-length) breaks lines: at column 120, or
at the `line-length` of the table `[fmt]` in the `poof.toml` of the opened folder. If this is not 120, the extension writes it to
`.vscode/settings.json` of the folder, because VS Code has no other way to set a ruler. It never changes a value that you have
set yourself. To hide the line, put `"[oof]": { "editor.rulers": [] }` into your settings.

## Vim and Neovim

The package in `tools/vim-extension` recognizes `.oof` files, colours and indents them. Its `README.md` describes the
installation.

- **Neovim** has a client for language servers built in. Start it with
  `require("oof").setup({ server_path = "oofc" })`.
- **Vim** needs the plugin [vim-lsp](https://github.com/prabirshrestha/vim-lsp). `g:oof_server_path` names the compiler; the
  default is `oofc`.

The attributes of functions appear above them in Neovim, and `vim.lsp.codelens.run()` writes the chosen one into the code. In Vim,
`:LspCodeLens` lists them. The option `inferred_attributes` of `setup`, or `g:oof_inferred_attributes`, corresponds to the
[setting](#setting-attributes) of VS Code.

## Other editors

The settings are passed as `initializationOptions`, or later with `workspace/didChangeConfiguration` in the section `oof`:

```json
{
  "inlayHints": {
    "types": { "enabled": true, "whenObvious": false },
    "implicitConversions": false
  },
  "inferredAttributes": "codelens",
  "diagnostics": { "delay": 200 },
  "flags": []
}
```

## Which program is checked

Open the file with `main`, not only the file you work on. The server then knows which program the other files belong to, and
checks them all, also those that are not open. A file whose program is not known is checked on its own, which can lead to errors
about modules that are not found.

Changes count even before you save them. In a poof project, the libraries that `poof` has fetched are used.

## Errors and warnings

Errors and warnings are underlined; the places that explain them are listed as related information. A syntax error in one
function does not hide the errors in the others.

If the compiler knows how to solve a problem, the editor offers it as a quick fix, for example renaming an unused variable to
`_x`, removing an import, or adding a precondition.

### Functions without errors {#despite-errors}

An error in one function does not hide the warnings, the marks for runtime checks and the inferred attributes of the
others. The errors appear first, the rest follows a moment later. Only what is certain is shown, so some of it is missing
until the errors are fixed:

- The function with the error only shows its errors. A function that calls it, directly or through others, shows no marks
  for runtime checks, because they may depend on what the broken function will do.
- A name that occurs in broken code counts as used: there is no warning that a function or an import with this name is
  unused.
- Checks for links can depend on what the rest of the program does with a `struct`. They are not marked in functions that
  work with the same types as the broken one. If only the broken function may call a function, its checks for overflow are
  not marked either. Checks that an index is in bounds are.
- A `lock` block is not marked for a wait that may not end if the function named as the holder of the lock depends on the
  broken one.
- The attributes of functions that access memory through links or owners, or call other functions through pointers, stay as
  they were before the error.
- An error outside of the functions, for example in a `struct` or a `use`, can affect every function. Then only errors
  and warnings are shown.

## Runtime checks

The editor marks every operation for which a runtime check remains, as information and not as a problem. The message is the
one of the [report](../../language-reference/book/hbc/report.html):

```text
runtime check B0001 in `second`: index into `xs`, and the compiler cannot prove that the index is smaller than the length
```

Every check has its own mark and its own explanation. Hold the mouse over the operation to see why the check is needed
and how to avoid it. If a library function contains a check, every call that can reach it is marked. A function without
marks runs without checks. Checks in `unsafe` code are not shown.

Also marked are

- `assume` statements that are checked when the program runs, and `unreachable` where the compiler cannot prove it,
- slices such as `a[lo..hi]` whose limits are not proven,
- arithmetic that may overflow or divide by zero. Such checks do not concern memory safety, so you can often ignore them,
- loops and recursive functions for which the compiler cannot prove that they
  [end](../../language-reference/book/items/capabilities.html#termination-halts-and-diverges). A function declared `@diverges` is not
  marked.

If a function has a [capability](../../language-reference/book/items/capabilities.html#what-breaks-a-capability) such as `@nopanic`,
every operation that violates it is an error at its own place.

The checks shown are those of `oofc check` with the options in the setting [`oof.flags`](#setting-flags), none by
default. Where the source demands [static or strict mode](../../language-reference/book/hbc/static-mode.html), a check
that remains is an error.

If strict mode forbids a check, a quick fix inserts the `assume` that states it, for example `assume i < xs.len` in front of the
statement. Where a precondition of the function would solve the problem, this is offered first. If the `assume` cannot simply
stand in front of the statement, for example because the operation is in the condition of a `while`, only a hint says what to
write. For an `assume` that the compiler can prove, a quick fix removes it.

## Information about a name

Hold the mouse over a name to see its declaration and documentation: the type of a variable, the signature of a function,
the fields of a struct. The documentation is the text in the lines that start with `///` above a declaration.

What the compiler itself provides is explained too: keywords, attributes, the primitive types, functions such as
`io::println` and members such as `v.push`.

On a literal, you see its type and the value that the program works with: how many bytes a text has, with marks for
characters that are otherwise invisible, the code of a character, the value of `0xFF`, and what the format of a hole in
an f-string does.

If a value is converted automatically, for example a list to a `Map`, this is shown as well.

### What a function guarantees

For your own functions, the compiler finds out by itself whether they are `@pure`, `@nopanic`, `@noalloc`, `@nowait` and
`@halts` (see [capabilities](../../language-reference/book/items/capabilities.html)). The editor shows the attributes that you did
not write above the function:

```text
inferred: @pure | @nopanic | @noalloc | @nowait | @halts | insert all
```

In VS Code, rest the mouse on an attribute to see what it means and why it holds for the function. A click writes the
attribute into the code. From then on the compiler makes sure that it stays true. When the mouse is over the name of a
function, you also see why an attribute does *not* hold: "not `@nopanic`: `a / b`: a division by zero (or an overflow) is
not excluded (line 2)".

A struct or enum whose fields can all be copied is a [copy type](../../language-reference/book/ownership/copy-move.html#copy), and
the editor shows `inferred: @copy` above it. A click writes `@copy`, so that a later field that cannot be copied is an error at
the type, not where its values are used. Write `@affine` instead if the values must be moved. Several types on one line are
told apart by their names: `inferred for Kind: @copy`. A generic type that is copied for some type arguments only has no such
line: when the mouse is over its name, you see which type parameters matter. For a type that is `pub`, you also see there that
other modules can rely on the copies.

The attributes do not appear for generic functions. While the program has errors, see
[Functions without errors](#despite-errors).

### Types that you did not write

For `x := 32`, the editor shows `i32` in front of `x`. The same applies to variables of `for` loops, parameters of lambdas,
and generic types without their arguments: `Map m = …` shows `[usize, [char]]` after `Map`. A click writes the type into the
code. When several variables are declared at once, `a, b := …`, the types are shown but cannot be written.

Hints also show at a place where an error leaves a function which functions are called to
[give values up](../../language-reference/book/ownership/lifecycle.html): `on error: c->drop()`.

## Moving through the code

- **Go to definition** leads to the declaration of a name, also into the library.
- **Find references** lists all uses in the program.
- **The outline** lists the items of a file with their fields, variants and functions.

### Navigating into the library

The library is a part of the compiler. To show its source, the server writes a read-only copy into the
[cache directory](environment.md#xdg_cache_home), one for each version of the compiler: `oof/liboof-<version>-<fingerprint>/`.
You can delete old copies. Changing them has no effect.

## Writing code

- **Completion** offers the names that are valid at the cursor: variables, functions, types and keywords. After `.` it shows
  fields and methods, after `::` the contents of a module or type, in a `use` line the modules, and after `@` the attributes.
  In a `match`, the variants that belong to the value come first. `@impl` is inserted as `@impl(..)` with the
  cursor between the parentheses, and `@static` and `@strict` with and without a category such as `(memory)`.
- **Functions as methods**: after `x.`, functions that take a link to `x` are offered too; choosing `show` for `p.` writes
  `show(&p)`. After `x->`, you see the functions that consume `x`, which are then called as
  [move calls](../../language-reference/book/expr/calls.html#move-calls).
- **Signature help** shows the parameters of the function you are calling and highlights the current one.
- **Rename** changes a name everywhere in the program. Names of the library and of modules cannot be renamed. Whether the new
  name is already in use is not tested.
- **Colouring**: names are coloured by what they mean, so types, functions and variables can be told apart. Variables that can
  change are marked.

The language server does not format code. VS Code uses [`poof fmt`](../../poof-reference/book/formatting.html#formatting-on-save)
when you save a file.
