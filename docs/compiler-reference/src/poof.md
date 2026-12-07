# The build tool `poof`

*(since 0.0.7)*

`poof` builds, runs and checks an oof *project*: a directory with a `poof.toml` that names the package, its root
file and the compiler settings. It runs the compiler as a library, with the same passes and options as `oofc`, so a
project needs no build script and no long command lines.

```sh
poof new hello      # creates hello/poof.toml, hello/main.oof and hello/.gitignore
cd hello
poof run            # Hello, world!
poof run -- Ada     # Hello, Ada! (the arguments after `--` reach the program, see `std.env`)
poof report         # the instrumentation report
poof build --release
```

Build it from the repository with `cargo build -p poof` in `compiler/` (or `cargo run -p poof -- <command>`).

## Commands

```text
poof new <path>       create a project in the new directory <path>, named after it
poof init [<name>]    create a project in the current directory (named after it by default)
poof build            compile the project into target/<mode>/<name>
poof run [-- <args>]  build the project and run it with <args>
poof check            check the project without producing an executable
poof test             build the project with its tests into target/<mode>/<name>-test and run each test
poof report           check the project and print its instrumentation report
poof clean            remove target/ (with --mode: only target/<mode>/)
poof help             print the usage
```

All commands except `new`, `init` and `help` work on the project of the nearest `poof.toml`: in the current
directory or a parent directory. They take these options:

| Option | Effect |
|---|---|
| `--mode <mode>`, `--mode=<mode>` | use the settings of the mode `<mode>` (default `dev`); the output goes to `target/<mode>/` |
| `--release` | short for `--mode release` |
| the [options of `oofc`](options.md) except `-o` | override the settings of `poof.toml` (not for `clean`) |

- `poof new <path>` refuses a path that exists; `poof init` refuses a directory that already has a `poof.toml` and
  keeps an existing `main.oof` and `.gitignore`. The package name must consist of letters, digits, `_` and `-` and
  start with a letter or `_`.
- `poof build` writes the executable `target/<mode>/<name>` (and the generated C code next to it, in
  `<name>.c.d/`). `check` and `report` write no files.
- `poof run` builds and then runs the executable with the arguments after `--`; it exits with the program's exit
  code (128 plus the signal number if the program was killed by a signal).
- `poof test` (*since 0.0.12, preview*) builds the project with its `@test` functions into
  `target/<mode>/<name>-test` and runs each test in a process of its own, like [`oofc test`](commands.md#oofc-test);
  it exits with 1 if a test fails.
- `poof report` prints the report as text unless the settings or the command line ask for JSON
  (`report = "json"`, `--report=json`).
- Exit codes are those of `oofc` ([Commands](commands.md#exit-codes)): 0 on success, 1 for errors in `poof.toml` or
  in the program, 2 for wrong usage.

## `poof.toml`

```toml
[package]
name = "hello"          # the name of the executable
root = "main.oof"       # the root module (the default), relative to poof.toml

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

The file has exactly three tables, `[package]`, `[settings]` and `[mode.<name>]`. Unknown tables and keys are errors
(a misspelt key would otherwise be ignored silently); the error points to the key in the file and names the
intended one, e.g. `did you mean hbc?`.

### `[package]`

| Key | Value | Default |
|---|---|---|
| `name` | the package name; required | — |
| `root` | the root module of the program (the module declaring `main`), relative to the directory of `poof.toml` | `"main.oof"` |

### Settings

The keys of `[settings]` and of every `[mode.<name>]` table:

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
| `debug-info` | `true`, `false`: the C compiler flag `-g` | | `false` |
| `cflags` | an array of strings: further flags of the C compiler | `OOFC_CFLAGS` | `[]` |

The flags of the C compiler are passed in the order `-O<opt-level>`, `-g`, `cflags`, then those of the environment
variable `OOFC_CFLAGS` ([Environment variables](environment.md)).

### Modes

A mode is a named set of settings. Two modes are built in, and a `[mode.dev]` or `[mode.release]` table overrides
keys of them:

| Mode | Settings |
|---|---|
| `dev` (the default) | `debug-info = true`; *preview*: `opt-level = 0`, which compiles the generated C code about twice as fast and keeps it easy to follow in the C debugger |
| `release` | `opt-level = 2`, `error-traces = false` (*preview*; `poof build --release --error-traces` or `error-traces = true` in `[mode.release]` keeps them) |

Every other `[mode.<name>]` table defines a mode of the project. The settings of a command are built in layers, each
overriding the keys it sets:

1. the defaults of the compiler (the column *Default* above),
2. `[settings]`,
3. the built-in settings of the mode (for `dev` and `release`),
4. the `[mode.<name>]` table of the mode,
5. the compiler options on the command line.

A key replaces the value of the layers below it as a whole: `cflags` in a mode replaces the `cflags` of
`[settings]`. The command line can only set options, not reset them (there is no `--static=off`); use a mode for
that.
