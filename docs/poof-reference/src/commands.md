# Commands

```text
poof new <path>       create a project in the new directory <path>, named after it
poof init [<name>]    create a project in the current directory (named after it by default)
poof build            compile the project into target/<mode>/<name>
poof run [-- <args>]  build the project and run it with <args>
poof debug [--gdb] [-- <args>]
                      build the project with debug information and run it with <args> in lldb (gdb with --gdb)
poof check            check the project without producing an executable
poof test [<test>] [--sut <path>] [--case <case>] [--budget=<time>]
                      build the project with its tests into target/<mode>/<name>-test and run each test (or <test>)
poof report           check the project and print its instrumentation report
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
- `poof build` writes the executable `target/<mode>/<name>` (and the generated C code next to it, in
  `<name>.c.d/`: `<name>.c`, and for a large program in `dev` mode further units `<name>.<k>.c` with the shared
  header `oof_program.h`, see
  [`OOFC_C_UNITS`](../../compiler-reference/book/environment.html)). `check` and `report` write no files.
- `poof run` builds and then runs the executable with the arguments after `--`; it exits with the program's exit
  code (128 plus the signal number if the program was killed by a signal).
- `poof debug` (*preview, D245*) builds the project with debug information (in every mode; the compiler then uses
  the LLVM backend) and starts lldb on the executable, or gdb with `--gdb`, with the oof formatters loaded and
  breakpoints on panics and failed runtime checks; type `run` to start the program with the arguments after `--`.
  It exits with the debugger's exit code. See [Debugging](../../compiler-reference/book/debugging.html).
- `poof test` (*since 0.0.12, preview*) builds the project with its `@test` functions into
  `target/<mode>/<name>-test` and runs each test in a process of its own, like
  [`oofc test`](../../compiler-reference/book/commands.html#oofc-test); it exits with 1 if a test fails. *Since 0.2.7
  (preview)*, `poof test <test>` runs only that test (a library then skips its integration tests), and
  `--case <case>` and `--budget=<time>` select a case of a parameterized test and its time budget, as for
  `oofc test`; a failing case is shown with the `poof test <test> --case ..` command that reruns it.
  `--sut <path>` runs the tests of an item, those whose systems under test cover it, as for `oofc test`.
- `poof report` prints the report as text unless the settings or the command line ask for JSON
  (`report = "json"`, `--report=json`).
- `build`, `run`, `check`, `test` and `report` first resolve the project's [dependencies](dependencies.md): from
  `poof.lock` and the cache, fetching only what is missing. They record the directories of the dependencies in
  `target/dependencies`, where the language server finds them.
- `poof add`, `poof remove` and `poof update` change the dependencies; see [Dependencies](dependencies.md).
- `poof fmt` (*preview*) formats source files in place; `--check` and `--diff` only name or show the changes. See
  [Formatting](formatting.md).
- In a [library](libraries.md), `build` and `run` are errors; `check` and `report` check its modules, and `test`
  also runs its integration tests.

## Exit codes

The exit codes are those of `oofc` ([exit codes](../../compiler-reference/book/commands.html#exit-codes)): 0 on
success, 1 for errors in `poof.toml` or in the program, 2 for wrong usage. `poof run` exits with the exit code of the
program.
