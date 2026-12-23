# Commands

```text
oofc build <file.oof> [options]     compile the program into an executable
oofc check <file.oof> [options]     check the program without producing an executable
oofc test <file.oof> [<test>] [--sut <path>] [--case <case>] [--budget=<time>] [options]
                                    build the program with its tests and run them (or the one named)
oofc check-fn <file.oof> <fn> [--json] [--own] [--reaching] [--no-tests] [--budget=<time>] [--allow-effects]
              [--require-proof] [options]
                                    run the tests of one function, list everything that can go wrong in it and
                                    search for inputs that make it fail
oofc run <file.oof> [--interpret [--schedule-seed=<n>]] [options] [-- <args>]
                                    run the program, natively or in the interpreter
oofc lsp                            run the language server on standard input and output
```

Any other first argument, or none, prints the usage to standard error and exits with code 2.

## `oofc build`

Compiles the program whose root module is `<file.oof>` (the module declaring `main`; the other modules are found
from its `use` declarations, see [Modules and `use`](../../language-reference/book/items/modules.html)). The executable is written to the
path given with `-o <output>`, by default the root file's path without its extension (`src/main.oof` →
`src/main`).

All passes run: parsing, name resolution, type checking, monomorphization, MIR construction, hybrid borrow checking,
the instrumentation report and code generation ([Backend](options.md#backend)). The generated code and the runtime are
compiled together by clang (see [Environment variables](environment.md)).

## `oofc check`

Runs the same passes as `build` up to and including the instrumentation report, but generates no code and writes
no file. It accepts the options of `build` except `-o` (*since 0.0.6* also `--ownership-repr`: the lowering of the
ownership checks decides which ownership bookkeeping the report lists). Use it to see the errors and the report
quickly, e.g. in scripts or before committing.

## `oofc test`

*Since 0.0.12 (preview).* Builds the program with its [test functions](../../language-reference/book/items/functions.html#test-functions)
(`@test`) into the executable given with `-o`, by default the root file's path with the extension `.test`
(`src/main.oof` → `src/main.test`), and runs every test in a process of its own, in declaration order: a test
passes if it returns, and fails if it panics, without stopping the other tests. The root module needs no `main`.
It accepts the options of `build`.

```text
running 2 tests
test adds ... ok
test overflows ... FAILED

---- overflows ----
panic: integer overflow
  at main.oof:9:15

test result: FAILED. 1 passed; 1 failed
```

The results go to standard output; the exit code is 0 if every test passed and 1 if one failed or the program has
errors. `oofc build` and `oofc check` leave the test functions out of the program (they are type-checked, and
no code may call them).

*Since 0.2.7 (preview)*, the command line is `oofc test <file.oof> [<test>] [--case <case>] [--budget=<time>]
[options]`:

- `<test>` runs only the test of that name (as the results name it).
- `--sut <path>` (also `--sut=<path>`) runs only the tests whose
  [systems under test](../../language-reference/book/items/functions.html#systems-under-test) cover the item or module
  at the path (written as in the root module, private items included): `oofc test src/main.oof --sut stack::push`
  runs the tests of `push`, of its type `Stack` and of the module `stack`.
- [Parameterized tests](../../language-reference/book/items/functions.html#parameterized-tests) run once per case;
  their line says how many (`test fib_grows ... ok (92 cases, every input)`). A failing case is shrunk and shown
  with the command that reruns it.
- `--case <case>` (with `<test>`) runs exactly one case of a parameterized test, with its output:
  `oofc test src/main.oof fib_grows --case n=93`. The case gives every input as `name=value`, separated by commas:
  integers in decimal, `true`/`false`, a `char` as its code, an enum value by its variant's name; for a global made
  an input with `test::any()`, its name.
- `--budget=<time>` is the time the cases of each test may take together (`10s`, `500ms`; default `10s`).
- A test whose `ensure` the compiler does not prove fails, with a line that names the condition.

Exit code 2 also means that `<test>` names no test, that no test has the item of `--sut` as its system under test,
or that `--case` comes without a test.

## `oofc check-fn`

*Since 0.2.9 (preview).* Runs the tests of one function, lists everything that can go wrong in it and the
functions it calls, and searches for inputs that make it fail: see [`oofc check-fn`](check-fn.md).

## `oofc run`

*Since 0.0.17 (preview).* Runs the program with the arguments after `--` (`oofc run main.oof -- input.txt`) and
exits with the program's exit status. It accepts the options of `check`.

*Preview*, the check before the run is the one of `oofc check`, in one invocation: the diagnostics go
to standard error in the style of `--diagnostics` and `--color`, then the report that `--report` requests (to
standard error, since standard output belongs to the program, or to the file of
[`--report-file`](options.md#report-file), which is written after the summary line, as the last output of the
compiler), then the summary line; then the program starts. A program with errors (or
with warnings and `--warnings=error`) is not run: `oofc run` exits with code 1 and writes no report file, so a
tool that needs to tell this from a program that exits with 1 passes `--report-file` and looks whether the file
exists. `oofc run main.oof --interpret --report-file=report.json` thus checks, reports and runs with one compilation.

- Without `--interpret`, the program is built like with `oofc build` into a temporary executable, which is run and
  removed. A program that ends by a signal (a panic aborts) gives the shell's code: 128 plus the signal, 134 for a
  panic.
- With `--interpret`, the program runs in the compiler's **MIR interpreter**: no C compiler is needed. The
  interpreter executes the program after hybrid borrow checking, with the memory layout of a native build, so
  `sizeof`, the output, the exit status and the panic messages are those of the native program (a panic gives exit
  status 134, as natively). The WebAssembly build of the compiler (the playground) always interprets.

The interpreter is a preview and runs a part of the language yet. What it cannot run stops the program with a
message that says so, and exit status 125:

| Message | Meaning |
|---|---|
| `error: not yet supported by the interpreter: …` | the program uses something the interpreter lacks yet |
| `` panic: cannot run in the interpreter: `<name>` (…) `` | the program calls a function the interpreter cannot offer, for the reason in parentheses: a system function of the library (processes, the network, links between files) or foreign code outside the part of the C library it offers (see below) |
| `error: undefined behaviour in unsafe code: …` | an access outside of an object or to freed memory (through raw pointers), which a native build would not notice |
| `error: deadlock: every task waits, and none can go on: …` | the tasks wait for each other (listed with what each waits for); a native run would hang |
| `error: stopped after 50,000,000 steps: the program may not terminate` | the program ran too long; the stack (64 MiB) and the heap (1 GiB) are limited too |

A step is a statement or terminator of the program's MIR that does something; the storage markers of locals that are
no roots and the obligations of hybrid borrow checking are passed over. The interpreter executes the MIR directly,
with every place resolved to a byte address; the most frequent statements (copies and integer arithmetic on scalar
locals and on elements of local arrays, calls with scalar arguments) are decoded once per function into operations
on the frame's bytes. A recursive `fib`, where calls dominate, runs about 70 times slower than the native build.

The interpreter keeps the metadata of hybrid borrow checking like a native build with the metadata in a table
(`--metadata=table`, the default): the link counts of the same roots, and the views of `lock` blocks and match arms.
The lifetime and relocation checks (`L`, `R`) and the access checks (`A`) therefore fail where they fail natively, with
the same message and site. The ownership check (`O`) is decided by a descent of the moved value, as with
`--ownership-repr=descent`. Bounds, measures, assumptions, `unreachable` and the checks of arithmetic run as natively.
The stack checks (`P`) measure the interpreter's own stack (64 MiB) and frames: a function with a stack check fails
it when it is entered with less than 1 MiB left, and a call that enters a recursion bounded by the input fails its
check if the rounds the input allows do not fit into the stack left. A recursion that is too deep therefore stops
with the check and message of a native run, though at another depth.

The interpreted program runs on a system of its own, the same in every run, so its output depends only on its
arguments and its input (standard input, which the playground gives as a text):

- **Files** live in memory: the directories `/`, `/tmp` and the current directory `/work` exist and are empty at the
  start; the program can create, read, write, rename and remove files and directories in them. The files of the
  computer it runs on are out of its reach.
- **The environment** has no variables.
- **The clock** is virtual: it advances with every step the program executes (10 ns per step) and by every sleep,
  which returns at once. The wall clock starts at 2026-01-01 00:00 UTC.
- **Random bytes** (`std.random`) come from a fixed seed.
- **The terminal**: the console is never one (as natively with pipes), so terminal control fails with `NotTerminal`
  and waiting for input finds it ready at once.
- **The C library**: a program's own `extern "C"` declarations may call `abs`, `labs`, `llabs`, `malloc`,
  `calloc`, `realloc`, `free`, `memset`, `memcpy`, `memmove`, `memcmp`, `memchr`, `strlen`, `strcmp`, `strncmp`,
  `strtol`, `strtoul`, `qsort` (which calls back into the program), and `write` and `close` on the standard
  streams. They work on the interpreter's memory, so a wrong pointer stops the run as undefined behaviour instead of
  corrupting memory. After `close(1)`, printing to standard output fails as natively (`try_println` reports
  `Invalid`).

Error traces are recorded as natively (`--no-error-traces` turns them off), so the panic of an unhandled error
lists the same sites and `e.trace()` returns the same lines.

Tasks (`thread::spawn`, the executors of `std.thread`) run in the interpreter too, all on one thread: they take turns
in a deterministic schedule. A task runs for a slice of steps, or until it waits for another task (`join`) or for a
lock, and keeps its turn inside a `lock` block. The locks, the views of tasks and the checks `T`, `K`, `D` and `A` of
concurrency are those of a native run. The schedule is round robin by default; `--schedule-seed=<n>` draws the
order of the tasks and the lengths of the slices from the seed `n` instead, so different seeds run other
interleavings and the same seed always the same one. A program whose output depends on the interleaving shows it
under a few seeds.

## `oofc lsp`

Runs the language server; see [Editor support](editors.md). It takes no options.

## Exit codes

| Code | Meaning |
|---|---|
| 0 | success (the report, if requested, was printed) |
| 1 | the program has errors (or warnings with `--warnings=error`), the C compiler failed, or a test failed (`oofc test`, `oofc check-fn`); `oofc check-fn` found an input that makes the function fail |
| 2 | wrong usage: unknown command or option, missing file; `oofc test` with a test name that names no test; `oofc check-fn` with a path that names no function |

`oofc check-fn --require-proof` exits with 3 if an entry stays open. `oofc run` exits with the exit status of the
program instead (134 for a panic); with `--interpret`, 125 means that
the interpreter could not run the program (see [`oofc run`](#oofc-run)).

## Output streams

Errors and warnings go to standard error. The report requested with `--report` goes to standard output, followed by
a one-line summary of it on standard error, so `oofc check main.oof --report=json > report.json` captures exactly
the JSON document. `oofc run` prints the report to standard error instead (standard output is the program's), and
`--report-file=<path>` writes it to a file with every command.
