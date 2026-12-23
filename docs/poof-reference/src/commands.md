# Commands

```text
poof new <path>       create a project in the new directory <path>, named after it
poof init [<name>]    create a project in the current directory (named after it by default)
poof build            compile the project into target/<mode>/<name> and summarize its runtime checks
poof run [-- <args>]  build the project like `build` and run it with <args>
poof debug [--gdb] [-- <args>]
                      build the project with debug information and run it with <args> in lldb (gdb with --gdb)
poof check            check the project and print every runtime check (the instrumentation report)
poof test [<test>] [--sut <path>] [--case <case>] [--budget=<time>]
                      build the project with its tests into target/<mode>/<name>-test and run each test (or <test>)
poof report           an alias of `check`
poof clean            remove target/ (with --mode: only target/<mode>/)
poof add <source>     add a dependency (options --as <name>, --tag <tag>, --branch <branch>, --rev <commit>)
poof remove <name>    remove the dependency <name>
poof update [<name>]  fetch the git dependencies (or <name>) again and pin their newest commits
poof fmt [<paths>] [--check] [--diff]
                      format the package's sources (or the files and directories given)
poof help             print the usage
```

`poof <command> --help` (or `-h`) prints the help of one command: its synopsis, what it does and the options it
takes. After `--`, `--help` is an argument of the program (`poof run -- --help`).

All commands except `new`, `init` and `help` work on the project of the nearest `poof.toml`: in the current
directory or a parent directory. They take these options:

| Option | Effect |
|---|---|
| `--mode <mode>`, `--mode=<mode>` | use the settings of the [mode](modes.md) `<mode>` (default `dev`); the output goes to `target/<mode>/` |
| `--release` | short for `--mode release` |
| the [options of `oofc`](../../compiler-reference/book/options.html) except `-o` and `--dep` | override the settings of `poof.toml` (not for `clean`, `add`, `remove`, `update` and `fmt`) |

- `poof new <path>` refuses a path that exists; `poof init` refuses a directory that already has a `poof.toml` and
  keeps an existing `main.oof` and `.gitignore`. The package name must consist of letters, digits, `_` and `-` and
  start with a letter or `_`.
- `poof build` writes the executable `target/<mode>/<name>` (and the generated code next to it, in
  `<name>.c.d/`: the C parts `<name>.c` with the header `oof_program.h` and the LLVM IR `oof_program.ll`, and for a
  large program in `dev` mode further units `<name>.<k>.c` and modules `oof_program.<k>.ll`, see
  [`OOFC_C_UNITS`](../../compiler-reference/book/environment.html)), and keeps the program's report in
  `target/<mode>/report.json` (the JSON form of `--report=json`). `check` writes no files.
- After a build, `build`, `run` and `debug` print to stderr what the [`report` setting](poof-toml.md#settings) asks
  for about the program's runtime checks (*since 0.0.22, preview, D-2026-12-22m*); the program's own output stays
  alone on stdout. See [Runtime checks after a build](#runtime-checks-after-a-build).
- `poof run` builds and then runs the executable with the arguments after `--`; it exits with the program's exit
  code (128 plus the signal number if the program was killed by a signal).
- `poof debug` (*preview, D245*) builds the project with debug information (in every mode) and
  starts lldb on the executable, or gdb with `--gdb`, with the oof formatters loaded and
  breakpoints on panics and failed runtime checks; type `run` to start the program with the arguments after `--`.
  It exits with the debugger's exit code. See [Debugging](../../compiler-reference/book/debugging.html).
- `poof test` (*since 0.0.12, preview*) builds the project with its `@test` functions into
  `target/<mode>/<name>-test` and runs each test in a process of its own, like
  [`oofc test`](../../compiler-reference/book/commands.html#oofc-test); it exits with 1 if a test fails. *Since 0.2.7
  (preview)*, `poof test <test>` runs only that test (a library then skips its integration tests), and
  `--case <case>` and `--budget=<time>` select a case of a parameterized test and its time budget, as for
  `oofc test`; a failing case is shown with the `poof test <test> --case ..` command that reruns it.
  `--sut <path>` runs the tests of an item, those whose systems under test cover it, as for `oofc test`.
- `poof check` prints the diagnostics and the full instrumentation report: every runtime check with its reason and
  how to remove it, as text, or as JSON with `report = "json"` or `--report=json`. It prints the report whatever
  `report` says otherwise (also with `"off"`). `poof report` is an alias of `check` (before 0.0.22 a command of its
  own).
- `build`, `run`, `check` and `test` first resolve the project's [dependencies](dependencies.md): from
  `poof.lock` and the cache, fetching only what is missing. They record the directories of the dependencies in
  `target/dependencies`, where the language server finds them.
- `poof add`, `poof remove` and `poof update` change the dependencies; see [Dependencies](dependencies.md).
- `poof fmt` (*preview*) formats source files in place; `--check` and `--diff` only name or show the changes. See
  [Formatting](formatting.md).
- In a [library](libraries.md), `build` and `run` are errors; `check` checks its modules, and `test`
  also runs its integration tests.

## Runtime checks after a build

The full report is long, and on every run it is mostly what it was before; what a change needs to know is which
checks it added. So by default a build prints one summary line and the checks that are new since the previous build
of the same mode:

```text
built `target/dev/app` (mode `dev`)
runtime checks: 2 (2 bounds); +1 / -0 since the last build
  new bounds check at main.oof:8:5 in `second`: index into `xs`, and the compiler cannot prove that the index is smaller than the length
  `poof check` lists every check with its reason and how to remove it
```

The summary counts the checks per category; `+k / -k` counts the checks added and removed since the last build
(missing on the first build, which has no previous report). At most 10 new checks are listed, the rest are
counted. What is printed depends on the `report` setting, `--report=<setting>` overrides it for one command:

| `report` | after `build`, `run` and `debug` |
|---|---|
| `"new"` (default, except in `release`) | the summary line and the new checks |
| `"summary"` (default in `release`) | the summary line |
| `"off"` | nothing |
| `"text"`, `"all"`, `"json"` | the full report, as before 0.0.22 |

**Which checks are new.** A check is identified across builds by the function listing it, its kind, its category,
its operation and its message (why it is needed); line numbers are not part of it, so that an edit elsewhere in the
file does not make every check new. Among the checks with the same identity in one function, those at the same line
relative to the function's first line are paired first, the others in source order. What remains of the new build
is new, what remains of the previous build was removed. Each build overwrites `target/<mode>/report.json`, so the
comparison is always with the last successful build of the mode; `poof clean` starts over.

## Exit codes

The exit codes are those of `oofc` ([exit codes](../../compiler-reference/book/commands.html#exit-codes)): 0 on
success, 1 for errors in `poof.toml` or in the program, 2 for wrong usage. `poof run` exits with the exit code of the
program.
