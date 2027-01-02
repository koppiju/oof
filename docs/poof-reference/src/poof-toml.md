# The project file `poof.toml`

Every project has a file `poof.toml` in its main directory. The smallest one contains only a name:

```toml
[package]
name = "hello"
```

This one uses more of what is possible:

```toml
[package]
name = "hello"          # the name of the executable
root = "src/main.oof"   # the file with `main`

[dependencies]          # libraries, used as `dep.<name>`
tui = { git = "git@github.com:koppiju/oof-cc-estd.git", path = "tui", tag = "v0.1.0" }

[settings]              # settings for all modes
report = "summary"

[mode.release]          # settings for `--release`
opt-level = 3

[fmt]                   # how `poof fmt` formats the source files
line-length = 100
```

An unknown name is an error, so a misspelt setting is noticed. The message shows the place and usually the name you meant.

## `[package]`

### `name` {#name}

The name of the project and of its executable. This is the only setting that is required. The name of a
[library](libraries.md) consists of letters, digits and `_`; other projects can also use `-`.

### `kind` {#kind}

`"app"`, the default, for a program, or `"lib"` for a [library](libraries.md).

### `root` {#root}

The file with the function `main`, relative to `poof.toml`. The default is `"main.oof"`. For a library, this is always
`src/lib.oof` and cannot be changed.

## `[dependencies]`

The [libraries](dependencies.md) that the project uses. The name in front of `=` is the one under which the program imports the
library, here `use dep.tui`. [`poof add`](dependencies.md#adding-a-library) writes these lines for you.

```toml
[dependencies]
tui = { git = "https://example.org/libs.git", path = "tui" }                   # the newest commit when it was added
json = { git = "https://example.org/libs.git", path = "json", tag = "v1.2.0" } # a certain version
ansi = { git = "https://example.org/ansi.git" }                                # a repository with a single library
shapes = { path = "../shapes" }                                                # a directory on this computer
```

`path` is the directory of the library in the repository. Instead of `tag`, you can write `branch = "<branch>"` or
`rev = "<commit>"`.

## `[native]`

The C libraries that the project needs. The functions of such a library are declared in an
[`extern` block](../../language-reference/book/items/extern.html). If a library of yours has this table, the programs that use
the library are linked with its C libraries automatically.

```toml
[native]
links = ["ssl", "crypto"]
pkg-config = ["openssl"]
```

### `links` {#links}

The names of the C libraries, without `lib` and extension: `"ssl"` for `libssl.so`.

### `search` {#search}

Directories in which to look for them, relative to `poof.toml`, in addition to those of the system. The program looks there as
well when it starts.

### `pkg-config` {#pkg-config}

Names of modules for the tool [pkg-config](https://www.freedesktop.org/wiki/Software/pkg-config/), which knows where a library is
installed and which flags it needs. If `pkg-config` or the module is not found, `poof` relies on `links` alone, so give both.

If a library is missing, the message says who needs it and which package of the system contains it:

```text
error: the native library `ssl` was not found
  note: the program links `libssl` because the package `tls` (`[native]` in `…/tls/poof.toml`) asks for it
  …
  hint: install OpenSSL: `libssl-dev` (Debian, Ubuntu), `openssl-devel` (Fedora), `openssl` (Arch Linux), …
```

## Settings

These settings can stand in `[settings]`, where they apply to all modes, and in `[mode.<name>]` for a single [mode](modes.md).
Most correspond to an [option of the compiler](../../compiler-reference/book/options.html).

### `report` {#report}

What `build`, `run` and `debug` show about the runtime checks: `"new"`, `"summary"`, `"off"`, `"text"`, `"all"` or `"json"`. The default
is `"new"`, and `"summary"` in the mode `release`. See
[Runtime checks after a build](commands.md#runtime-checks-after-a-build). `poof check` always shows the full report.

### `opt-level` {#opt-level}

How much clang optimizes the program, from 0 to 3, like its option `-O`. In `dev` this is 0 and in `release` 2; in other modes,
the default is 1.

### `debug-info` {#debug-info}

`true` builds the program for a [debugger](../../compiler-reference/book/debugging.html). The default is `false`, but `true` in
the mode `dev`.

### `error-traces` {#error-traces}

Whether errors record the places through which they are passed on. The default is `true`, but `false` in the mode `release`. See
[error traces](../../language-reference/book/errors.html#error-traces).

### `cflags` {#cflags}

Further flags for clang and for linking, as an array: `["-march=native"]`. They follow `-O<opt-level>` and are followed by those in
the environment variable [`OOFC_CFLAGS`](../../compiler-reference/book/environment.html#oofc_cflags),
which also lists the flags that are supported.

### `strict` {#strict}

Whether runtime checks that you have not written yourself are errors, like the option
[`--strict`](../../compiler-reference/book/options.html#strict):

- `"off"` or `false`, the default: they are allowed.
- `"on"`, `true` or `"all"`: they are errors.
- `"memory"`, `"bounds"`, `"arith"`, `"stack"` or `"contract"`: only the checks of this
  [category](../../language-reference/book/hbc/static-mode.html#categories) are errors. For several, write `"memory,bounds"` or
  `["memory", "bounds"]`.

### `static` {#static}

Whether all runtime checks are errors, also those of `assume`, like the option
[`--static`](../../compiler-reference/book/options.html#static). The values are those of `strict`. `static = "strict"` means the same as
`strict = "on"`. If both settings are given, the stricter mode applies to each category.

### `halts` {#halts}

What happens if the compiler cannot prove that a function ends: `"advice"`, the default, `"all"` or `"off"`. See the option
[`--halts`](../../compiler-reference/book/options.html#halts).

### `arith-report` {#arith-report}

`false` leaves the checks of arithmetic, such as overflow, out of the report. The default is `true`.

### `diagnostics` {#diagnostics}

`"pretty"`, the default, shows errors with the source code, and `"plain"` in one line for each place.

### `color` {#color}

Whether the output has colours: `"auto"`, the default, `"always"` or `"never"`.

### `hbc` {#hbc}

`"optimized"`, the default, leaves out the runtime checks that the compiler proves unnecessary; `"full"` keeps all.

### `cycle-checks` {#cycle-checks}

`false` leaves out the checks for objects that own each other in a circle. The memory of such objects is never freed. The
default is `true`. See the option [`--no-cycle-checks`](../../compiler-reference/book/options.html#no-cycle-checks).

### `ownership-repr`, `metadata` {#ownership-repr}

How the runtime checks work inside. They are meant for measurements; see the options
[`--ownership-repr`](../../compiler-reference/book/options.html#ownership-repr) and
[`--metadata`](../../compiler-reference/book/options.html#metadata). With `metadata = "header"`, a program cannot use blocks of
`sal.heap`.

## `[mode.<name>]`

The settings of one [mode](modes.md): `[mode.dev]`, `[mode.release]`, or a mode of your own.

## `[fmt]`

How [`poof fmt`](formatting.md#settings) formats the source files.
