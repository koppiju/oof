# Commands

| Command | What it does |
|---|---|
| [`poof new`](#poof-new), [`poof init`](#poof-init) | create a project |
| [`poof build`](#poof-build) | compiles the project |
| [`poof run`](#poof-run) | compiles and runs it |
| [`poof check`](#poof-check) | shows errors and all runtime checks |
| [`poof test`](#poof-test) | runs the tests |
| [`poof debug`](#poof-debug) | runs the project in a debugger |
| [`poof fmt`](#poof-fmt) | formats the source files |
| [`poof add`](#poof-add), [`poof remove`](#poof-remove), [`poof update`](#poof-update) | change the dependencies |
| [`poof clean`](#poof-clean) | deletes the build output |
| [`poof help`](#poof-help) | shows a summary of the commands |

```console
$ poof build --release
stack: proven, main needs at most 18128 bytes (16384 bytes of each bound are the allowance for the C library)
built `target/release/hello` (mode `release`)
runtime checks: none
```

Except for `new`, `init`, `help` and `fmt` with paths, every command needs a project: it looks for `poof.toml` in the current
directory and then in the directories above it.

## Options for all commands that compile

`build`, `run`, `debug`, `check` and `test` accept these options:

### `--mode <mode>` {#mode}

Uses the settings of a [mode](modes.md). The default is `dev`. The output goes to `target/<mode>/`.

### `--release` {#release}

Short for `--mode release`: an optimized program.

### Options of the compiler {#compiler-options}

The [options of `oofc`](../../compiler-reference/book/options.html) override the settings of `poof.toml` for one command:
`poof build --warnings=error`. Exceptions are `-o` and `--dep`, which `poof` sets itself.

## `poof new`

```text
poof new <path>
```

Creates a project in the new directory `<path>`. The project has the name of the directory, which must consist of letters, digits,
`_` and `-` and begin with a letter or `_`. Its [`poof.toml`](poof-toml.md) contains the most important settings with their default
values, ready to be changed.

## `poof init`

```text
poof init [<name>]
```

Creates a project in the current directory. Existing files `main.oof` and `.gitignore` are kept. If there is a `poof.toml`
already, this is an error.

## `poof build`

```text
poof build [options]
```

Compiles the project into `target/<mode>/<name>` and shows its [runtime checks](#runtime-checks-after-a-build).
Dependencies that are missing are fetched first.

The generated code is in `target/<mode>/<name>.c.d/`, and the full report on the runtime checks in
`target/<mode>/report.json`.

## `poof run`

```text
poof run [options] [-- <arguments>]
```

Does the same as `poof build` and then runs the program with the arguments after `--`. The exit code is that of the program; if
it was ended by a signal, 128 plus the number of the signal. The messages of `poof` go to standard error, so standard output
contains only what the program prints.

## `poof check`

```text
poof check [options]
```

Shows errors, warnings and every runtime check, with the reason and a way to avoid it. Nothing is built. This is the
[report](../../language-reference/book/hbc/report.html) of the compiler. `--report=json` prints it as JSON. `poof report` is
another name for this command.

## `poof test`

```text
poof test [<test>] [--sut <path>] [--case <case>] [--budget=<time>] [options]
```

Runs the functions marked with `@test`, each in a process of its own. The exit code is 1 if one of them fails.

```console
$ poof test
running 1 test
test second_of_two ... ok

test result: ok. 1 passed; 0 failed
```

`<test>` runs a single test. The other options select tests and inputs in the same way as those of
[`oofc test`](../../compiler-reference/book/commands.html#oofc-test).

In a [library](libraries.md), the programs in the directory `tests` run too, unless a single test is named.

## `poof debug`

```text
poof debug [--gdb] [options] [-- <arguments>]
```

Builds the project for debugging and opens it in the debugger lldb, or in gdb with `--gdb`. Enter `run` to start the program. The
debugger stops where the program panics or a runtime check fails. See
[Debugging](../../compiler-reference/book/debugging.html).

## `poof fmt`

```text
poof fmt [<paths>] [--check] [--diff] [--stdin]
```

Formats all source files of the project, or the files and directories given. With `--check`, it only names the files that are not
formatted, and with `--diff` it shows what would change. With `--stdin`, it reads a text from the standard input and prints it
formatted, which is meant for editors. See [Formatting](formatting.md).

## `poof add`

```text
poof add <source> [--as <name>] [--tag <tag> | --branch <branch> | --rev <commit>]
```

Adds a library to the project, from a git repository or a directory. See
[Adding a library](dependencies.md#adding-a-library).

## `poof remove`

```text
poof remove <name>
```

Removes a library from `poof.toml`.

## `poof update`

```text
poof update [<name>]
```

Fetches the newest version of all libraries from git, or of one. See
[Updating](dependencies.md#updating).

## `poof clean`

```text
poof clean [--mode <mode>]
```

Deletes the directory `target`, or only the part of one mode.

## `poof help`

Shows a summary of all commands. `poof <command> --help` explains a single one.

## Runtime checks after a build

`poof check` lists every runtime check, but usually you want to know what your last change did. So `build`, `run` and
`debug` show the number of checks and those that are new since the last build:

```console
$ poof build
stack: proven, main needs at most 17792 bytes (16384 bytes of each bound are the allowance for the C library)
built `target/dev/hello` (mode `dev`)
runtime checks: 1 (1 bounds); +1 / -0 since the last build
  new bounds check at main.oof:3:25 in `second`: index into `xs`, and the compiler cannot prove that the index is smaller than the length
  `poof check` lists every check with its reason and how to remove it
```

Here one check was added and none removed. If there are many new checks, only the first 10 are shown. The comparison is always with
the last successful build in the same mode. It does not depend on line numbers, so moving code does not make its checks new.

How much is shown is decided by the setting [`report`](poof-toml.md#report) in `poof.toml`, or for one command by the option
`--report=<value>`:

| Value | Shown after a build |
|---|---|
| `new` | the number of checks and the new ones; the default, except in the mode `release` |
| `summary` | the number of checks; the default in the mode `release` |
| `off` | nothing |
| `text`, `all`, `json` | the full [report](../../compiler-reference/book/options.html#report) in this form |

`poof test` prints only the full report, with `text`, `all` or `json`, before it runs the tests.

## Exit codes

| Code | Meaning |
|---|---|
| 0 | success |
| 1 | an error in the program or in `poof.toml`, a failed test, or files that are not formatted (`poof fmt --check`) |
| 2 | the command line is wrong |

`poof run` ends with the exit code of the program.
