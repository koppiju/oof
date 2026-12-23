# The project file `poof.toml`

```toml
[package]
name = "hello"          # the name of the executable
root = "main.oof"       # the root module (the default), relative to poof.toml

[dependencies]          # libraries the program uses as `dep.<name>`
tui = { git = "git@github.com:koppiju/oof-cc-estd.git", path = "tui", tag = "v0.1.0" }

[native]                # C libraries the package links
links = ["ssl", "crypto"]
pkg-config = ["openssl"]

[settings]              # compiler settings of every mode
report = "summary"      # builds print only the count of runtime checks
cycle-checks = true

[mode.release]          # a built-in mode: overrides keys of its own and of [settings]
opt-level = 3

[mode.debug]            # a mode of this project: `poof run --mode debug`
hbc = "full"
debug-info = true
cflags = ["-fsanitize=address,undefined"]

[fmt]                   # how `poof fmt` formats the sources
line-length = 100
select = ["trailing-comma", "sort-uses"]
```

The file has the tables `[package]`, `[dependencies]`, `[native]`, `[settings]`, `[mode.<name>]` and `[fmt]`
([Formatting](formatting.md)). Unknown tables and keys are errors (a
misspelt key would otherwise be ignored silently); the error points to the key in the file and names the intended
one, e.g. `did you mean hbc?`.

## `[package]`

| Key | Value | Default |
|---|---|---|
| `name` | the package name; required. A library's name must be an identifier (letters, digits, `_`), because its integration tests use it as `dep.<name>` | — |
| `kind` | `"app"` (a program) or `"lib"` (a [library](libraries.md), *preview*) | `"app"` |
| `root` | the root module of the program (the module declaring `main`), relative to the directory of `poof.toml`; a library has none (its root module is always `src/lib.oof`) | `"main.oof"` |

## `[dependencies]`

*(preview, D237)* Each key names a dependency, which the program's modules use as `dep.<name>`; the value says where
it comes from ([Dependencies](dependencies.md)):

| Form | Source |
|---|---|
| `{ git = "<url>", path = "<dir>" }` | the directory `<dir>` of the git repository `<url>`, at the commit its default branch points to when it is added or updated |
| `{ git = "<url>", path = "<dir>", tag = "<tag>" }` | the same, at the tag (or `branch = "<branch>"`: the newest commit of the branch when added or updated; `rev = "<commit>"`: that commit) |
| `{ git = "<url>" }` | the root of the repository is the library |
| `{ path = "<dir>" }` | a local directory, relative to `poof.toml`, used as it is |

The name of a dependency must be an identifier. `poof add` writes these entries; edit them by hand as well.

## `[native]`

*(preview, D247)* The native (C) libraries the package links, for the functions its modules declare in
[`extern` blocks](../../language-reference/book/items/extern.html). A library declares them for its users: poof
collects the `[native]` tables of the project and of all its dependencies, also those of dependencies of
dependencies, and links the libraries into every program built with them (and into the library's own tests), like
`oofc --link-lib <name> --link-search <dir>` ([compiler options](../../compiler-reference/book/options.html)).

| Key | Value | Default |
|---|---|---|
| `links` | an array of library names as after the linker's `-l`: `"ssl"` for `libssl.so` (no `lib` prefix, extension or path) | `[]` |
| `search` | an array of directories searched for the libraries, relative to `poof.toml`; programs also find shared libraries there when they start | `[]` |
| `pkg-config` | an array of [pkg-config](https://www.freedesktop.org/wiki/Software/pkg-config/) modules: where `pkg-config` is installed and knows a module, the libraries and directories of `pkg-config --libs <module>` are linked and the flags of `--cflags` passed to the C compiler | `[]` |

```toml
[native]
links = ["ssl", "crypto"]     # used as they are, and where pkg-config does not know openssl
pkg-config = ["openssl"]      # finds OpenSSL also outside the system's directories (Homebrew, /opt)
```

A module that `pkg-config` cannot describe is skipped; if the package names no `links` either, poof warns, because
the program will then miss the library's functions. A library the linker does not find is an error that names it,
the package whose `[native]` table asks for it and the system package that usually provides it:

```text
error: the native library `ssl` was not found
  note: the program links `libssl` because the package `tls` (`[native]` in `…/tls/poof.toml`) asks for it
  note: the linker looked for `libssl.so` and `libssl.a` in the system's library directories
  note: the linker said: /usr/bin/ld: cannot find -lssl: No such file or directory
  hint: install OpenSSL: `libssl-dev` (Debian, Ubuntu), `openssl-devel` (Fedora), `openssl` (Arch Linux), `brew install openssl@3` (macOS); or give the directory holding it with `--link-search <dir>` (in poof.toml: `search` in `[native]`)
```

## Settings

The keys of `[settings]` and of every `[mode.<name>]` table ([Modes](modes.md)):

| Key | Values | Like `oofc` | Default |
|---|---|---|---|
| `report` | what `build`, `run` and `debug` print about the runtime checks: `"new"` (a summary line and the checks new since the last build), `"summary"` (the line only), `"off"` (nothing), or the full report `"text"`, `"json"`, `"all"` (*since 0.0.7*; `"new"` and `"summary"` *since 0.0.22, preview*, see [Runtime checks after a build](commands.md#runtime-checks-after-a-build)); `poof check` always prints the full report, as JSON with `"json"` | `--report[=new\|summary\|off\|text\|json\|all]` | `"new"`, in `release` `"summary"` |
| `hbc` | `"optimized"`, `"full"` | `--hbc=...` | `"optimized"` |
| `static` | `"off"` (or `false`), `"strict"`, `"on"` (or `true`), or [categories](../../language-reference/book/hbc/static-mode.html#categories) of further checks: `"all"`, a comma-separated list such as `"bounds,arith"`, or an array such as `["bounds", "stack"]` (categories other than `"bounds"` *since 0.0.9-preview*) | none, `--strict`, `--static`, `--static=<categories>` | `"off"` |
| `strict` | strict mode, with the values of `static`: `"off"` (or `false`), `"on"` (or `true`), or categories of further checks, such as `"all"`, `"bounds,arith"` or `["bounds", "stack"]`. With `static` as well, the strictest mode applies, with the categories of both | none, `--strict`, `--strict=<categories>` | `"off"` |
| `arith-report` | `true`, `false` (*since 0.0.9-preview*) | `--no-arith-report` for `false`: the report leaves out the arithmetic checks | `true` |
| `halts` | `"all"`, `"advice"`, `"off"` (*since 0.2.8, preview*: what happens where a function is not proven to halt) | `--halts=...` | `"advice"` |
| `ownership-repr` | `"parent"`, `"label"`, `"descent"`, `"interleaved"` | `--ownership-repr=...` | `"descent"` |
| `metadata` | `"table"`, `"header"` | `--metadata=...` (*preview, D191*) | `"table"` |
| `cycle-checks` | `true`, `false` | `false`: `--no-cycle-checks` | `true` |
| `error-traces` | `true`, `false`: whether errors record where they come from ([error traces](../../language-reference/book/errors.html#error-traces), *preview, D227*) | `--error-traces`, `--no-error-traces` | `true` |
| `diagnostics` | `"pretty"`, `"plain"` | `--diagnostics=...` | `"pretty"` |
| `color` | `"auto"`, `"always"`, `"never"` | `--color=...` | `"auto"` |
| `opt-level` | an integer from 0 to 3: the C compiler flag `-O<n>` | | the C compiler's `-O1` |
| `debug-info` | `true`, `false`: build for a debugger, the compiler's `-g` (*preview, D245*: debug information of the LLVM backend, the default since 0.0.19) | | `false` |
| `cflags` | an array of strings: further flags of clang and the link | `OOFC_CFLAGS` | `[]` |

The flags of the C compiler are passed in the order `-O<opt-level>`, `cflags`, then those of the environment
variable `OOFC_CFLAGS` ([environment variables](../../compiler-reference/book/environment.html)).
