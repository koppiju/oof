# The project file `poof.toml`

```toml
[package]
name = "hello"          # the name of the executable
root = "main.oof"       # the root module (the default), relative to poof.toml

[dependencies]          # libraries the program uses as `dep.<name>`
tui = { git = "git@github.com:koppiju/oof-cc-estd.git", path = "tui", tag = "v0.1.0" }

[settings]              # compiler settings of every mode
report = "text"
cycle-checks = true

[mode.release]          # a built-in mode: overrides keys of its own and of [settings]
opt-level = 3

[mode.debug]            # a mode of this project: `poof run --mode debug`
hbc = "full"
debug-info = true
cflags = ["-fsanitize=address,undefined"]
```

The file has the tables `[package]`, `[dependencies]`, `[settings]` and `[mode.<name>]`. Unknown tables and keys are errors (a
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

## Settings

The keys of `[settings]` and of every `[mode.<name>]` table ([Modes](modes.md)):

| Key | Values | Like `oofc` | Default |
|---|---|---|---|
| `report` | `"off"`, `"text"`, `"json"`, `"all"` (*since 0.0.7*) | `--report[=text\|json\|all]` | `"off"` |
| `hbc` | `"optimized"`, `"full"` | `--hbc=...` | `"optimized"` |
| `static` | `"off"` (or `false`), `"strict"`, `"on"` (or `true`), `"bounds"` | none, `--strict`, `--static`, `--static=bounds` | `"off"` |
| `ownership-repr` | `"parent"`, `"label"`, `"descent"`, `"interleaved"` | `--ownership-repr=...` | `"descent"` |
| `metadata` | `"table"`, `"header"` | `--metadata=...` (*preview, D191*) | `"table"` |
| `cycle-checks` | `true`, `false` | `false`: `--no-cycle-checks` | `true` |
| `error-traces` | `true`, `false`: whether errors record where they come from ([error traces](../../language-reference/book/errors.html#error-traces), *preview, D227*) | `--error-traces`, `--no-error-traces` | `true` |
| `diagnostics` | `"pretty"`, `"plain"` | `--diagnostics=...` | `"pretty"` |
| `color` | `"auto"`, `"always"`, `"never"` | `--color=...` | `"auto"` |
| `opt-level` | an integer from 0 to 3: the C compiler flag `-O<n>` | | the C compiler's `-O1` |
| `debug-info` | `true`, `false`: build for a debugger, the compiler's `-g` (*preview, D245*: debug information of the LLVM backend, which `true` selects) | | `false` |
| `cflags` | an array of strings: further flags of the C compiler | `OOFC_CFLAGS` | `[]` |

The flags of the C compiler are passed in the order `-O<opt-level>`, `cflags`, then those of the environment
variable `OOFC_CFLAGS` ([environment variables](../../compiler-reference/book/environment.html)).
