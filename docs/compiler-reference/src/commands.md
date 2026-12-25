# Commands

| Command | What it does |
|---|---|
| [`oofc build`](#oofc-build) | compiles a program into an executable |
| [`oofc check`](#oofc-check) | shows errors, warnings and runtime checks without building |
| [`oofc run`](#oofc-run) | compiles and runs a program |
| [`oofc test`](#oofc-test) | runs the tests of a program |
| [`oofc check-fn`](#oofc-check-fn) | shows everything that can go wrong in one function |
| [`oofc debug-support`](#oofc-debug-support) | prepares a debugger for oof programs |
| [`oofc lsp`](#oofc-lsp) | starts the language server for editors |

```console
$ oofc run main.oof
hbc: 0 checks, 0 bookkeeping operations, 0 unsafe contexts, in 0 functions; 1 of 1 runtime operations eliminated statically
stack: proven, main needs at most 16800 bytes (16384 bytes of each bound are the allowance for the C library)
Hello, world!
```

All commands that take a file accept the [options](options.md), before or after the file. The first argument must be a
command; `oofc` alone prints a summary of all commands and options.

## `oofc build`

```text
oofc build <file.oof> [-o <output>] [options]
```

Compiles a program into an executable. `<file.oof>` is the file with the function `main`; the compiler finds the other
files through their `use` declarations (see [modules](../../language-reference/book/items/modules.html)).

The executable has the name of the file without `.oof`: `oofc build src/main.oof` writes `src/main`. `-o` chooses another
name. The generated code stays in a directory next to it, `src/main.c.d/`, which can be deleted.

## `oofc check`

```text
oofc check <file.oof> [options]
```

Finds the errors, warnings and runtime checks of a program, but builds nothing and writes no files. This is faster than
`build`. With `--report`, it lists all runtime checks:

```console
$ oofc check main.oof --report --diagnostics=plain
second (main.oof:3)
  B0001  check           bounds          main.oof:3:25
         index into `xs`, and the compiler cannot prove that the index is smaller than the length
         …
```

If the program has errors, `oofc check` prints them first and then what it finds in the functions that the errors do not
affect: warnings, further errors and, with `--report`, their runtime checks. The last line of the report names the functions
that are missing. The exit code is 1, as for every program with errors. The other forms of the report
(`--report=json` and so on) and `--report-file` need a program without errors, and so does `oofc build`.

## `oofc run`

```text
oofc run <file.oof> [--interpret [--schedule-seed=<n>]] [options] [-- <args>]
```

Compiles a program and runs it. What stands after `--` is passed to the program: `oofc run main.oof -- input.txt`. The
exit code is that of the program; if it was ended by a signal, 128 plus the number of the signal, which makes 134 after a
panic.

A program with errors is not run, and neither is one with warnings if `--warnings=error` is given. The exit code is 1
then.

With `--interpret`, the program is not compiled to machine code but executed by the compiler itself, in an environment of
its own; see [the interpreter](interpreter.md).

Messages and the report of the compiler go to standard error, because standard output belongs to the program. To tell a
failed compilation from a program that exits with 1, use [`--report-file`](options.md#report-file): the file exists only
if the program was started.

## `oofc test`

```text
oofc test <file.oof> [<test>] [--sut <path>] [--case <case>] [--budget=<time>] [options]
```

Runs the [test functions](../../language-reference/book/items/functions.html#test-functions) of a program, those with the
attribute `@test`. Each one runs in a process of its own: a test passes if it returns and fails if it panics, and a failure
does not stop the others.

```oof,no_run
u32 double(u32 n) => n * 2

@test
u0 doubles(u32 n: n < 100) {
    assume double(n) == n + n
}

u32 half(u32 n) => n / 2

@test
u0 halves(u32 n: n < 100) {
    assume half(n) + half(n) == n
}
```

```console
$ oofc test main.oof
running 2 tests
test doubles ... ok (100 cases, every input)
test halves ... FAILED

---- halves ----
counterexample: n = 1
rerun it: oofc test main.oof halves --case n=1
panic: runtime check S0001 in halves failed: the assumed condition `half(n) + half(n) == n` does not hold
  at main.oof:12:12

test result: FAILED. 1 passed; 1 failed
```

These two tests have a parameter, so they run once for each value the parameter may have, here 0 to 99; see
[parameterized tests](../../language-reference/book/items/functions.html#parameterized-tests). For a failure, the smallest
input found is shown. A test without parameters runs once.

A program needs no `main` for `oofc test`. The other commands leave the test functions out of the program, but report the
errors in them. A test also fails if it contains an `ensure` that the compiler cannot prove.

The executable with the tests is called `main.test` for `main.oof`, unless `-o` names it.

### `<test>`

Runs only the test with this name: `oofc test main.oof halves`.

### `--sut <path>`

Runs only the tests of one function, type or module, those that name it as their
[system under test](../../language-reference/book/items/functions.html#systems-under-test). The path is written as in the
main file, also for private items: `oofc test main.oof --sut stack::push` runs the tests of `push`, of its type and of the
module `stack`.

### `--case <case>`

Runs the test for one input only and shows what it prints: `oofc test main.oof halves --case n=1`. Several inputs are
separated by commas. Integers are written in decimal, a `char` as its number, `u1` as `true` or `false`, and an enum as the
name of its variant. A global variable that the test receives through `test::any()` is given by its name.

### `--budget=<time>` {#budget}

How long all cases of one test may take together: `--budget=500ms`. The default is `10s`.

## `oofc check-fn`

```text
oofc check-fn <file.oof> <function> [options]
```

Shows what can go wrong in one function and the functions it calls, and searches for inputs with which it fails. This
command has a [page of its own](check-fn.md).

## `oofc debug-support`

```text
oofc debug-support --print-path|--lldb-commands|--gdb-commands
```

Writes the scripts that teach lldb and gdb to show oof values, and prints where they are or how to load them. See
[Debugging](debugging.md#showing-oof-values).

## `oofc lsp`

Starts the language server, which communicates with an editor through standard input and output. It has no options. See
[Editor support](editors.md).

## Exit codes

| Code | Meaning |
|---|---|
| 0 | success |
| 1 | the program has errors (or warnings, with `--warnings=error`), a test failed, clang or the linker failed, or `check-fn` found an input that makes the function fail |
| 2 | the command line is wrong: an unknown command or option, or a test or function that does not exist |
| 3 | only `oofc check-fn --require-proof`: something could neither be proven nor refuted |
| other | `oofc run`: the exit code of the program, 134 after a panic; 125 if the [interpreter](interpreter.md) cannot run the program |

## Where the output goes

Errors, warnings and the summary go to standard error. The report goes to standard output, so that it can be saved on its
own: `oofc check main.oof --report=json > report.json`. For `oofc run`, the report goes to standard error too.
`oofc test` also writes the results of the tests to standard output, after the report. To get the report on its own there, write it
to a file with [`--report-file`](options.md#report-file).
