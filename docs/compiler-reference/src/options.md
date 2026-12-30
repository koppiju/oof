# Options

Options change what the commands `build`, `check`, `run`, `test` and `check-fn` do. They can stand before or after the file:

```console
$ oofc check main.oof --report --diagnostics=plain
$ oofc build main.oof -o hello -g
```

A value follows `=` without spaces. Only `-o`, `--dep`, `--link-lib` and `--link-search` also accept it as the next
argument. If an option is given twice, the last one counts, unless its description says otherwise. The build tool
[poof](poof.md) accepts these options too, and can read most of them from `poof.toml`.

Options that belong to a single command are described there: [`test`](commands.md#oofc-test),
[`check-fn`](check-fn.md#options), [`run`](commands.md#oofc-run).

## Output and libraries

### `-o <output>` {#output}

The name of the executable, for `build` and `test`. The default is the name of the main file without `.oof`; for `test`, with
the extension `.test`.

### `--dep <name>=<dir>` {#dep}

Makes the library in the directory `<dir>` available as `dep.<name>`. The directory contains the `poof.toml` of the library and
its `src/lib.oof`. Give the option once for each library. `--dep tui/ansi=<dir>` declares the dependency `ansi` of the library
`tui`.

With `poof`, this is not needed: it takes the dependencies from `poof.toml`. See
[dependencies](../../language-reference/book/items/modules.html#dependencies).

### `--link-lib <name>` {#link-lib}

Links a C library, for example `--link-lib ssl` for `libssl.so`. Give the option once for each library. The functions of the
library are declared in an [`extern` block](../../language-reference/book/items/extern.html). The C library itself and the
library of mathematical functions are always linked.

### `--link-search <dir>` {#link-search}

A directory in which to look for C libraries, in addition to those of the system. The finished program looks there as well
when it starts.

### `-g`, `--debug-info` {#debug-info}

Builds the program for a [debugger](debugging.md): with information about source lines and variables, and without
optimization.

### `--error-traces`, `--no-error-traces` {#error-traces}

Whether errors record the places through which they are passed on. If an error leads to a panic, this *error trace* is shown;
a program can read it with `e.trace()`. The default is `--error-traces`. Without, the program is a little smaller, and a panic
only says that there is no trace. See [error traces](../../language-reference/book/errors.html#error-traces).

## The instrumentation report

The report lists every runtime check of the program: where it is, why the compiler could not prove that it is unnecessary, and how
to change the program so that it can. The [language reference](../../language-reference/book/hbc/report.html) explains it in
detail, including its JSON form.

### `--report`, `--report=<kind>` {#report}

Prints a report. Without a kind, or with `text`, this is the list of runtime checks for reading; `json` is the same for other
programs. The other kinds answer special questions:

| Kind | Shows |
|---|---|
| `text` | the runtime checks |
| `json` | the runtime checks as JSON |
| `all` | also the work that the program asks for explicitly: taking and releasing locks, and the checks of `assume` |
| `panics` | every place where the program may panic, and for some functions an input with which it does |
| `waits` | every place where the program may wait, for example for input or for a lock |
| `allocs` | every place where the program allocates memory |
| `termination` | the loops and functions for which the compiler cannot prove that they end, and why |
| `termination-json` | the same as JSON |

`panics`, `waits` and `allocs` correspond to the attributes `@nopanic`, `@nowait` and `@noalloc`, with which a function promises
not to do this; see [capabilities](../../language-reference/book/items/capabilities.html).

```console
$ oofc check main.oof --report=panics
main.oof:3:25: in `second`: the runtime bounds check B0001 may fail: index into `xs` (the index is 1, and nothing in `second` shows that `xs` has more than 1 element: the check fails when `xs` has at most 1 element)
1 site may panic
hbc: 1 check (1 bounds), 0 bookkeeping operations, 0 unsafe contexts, in 1 function; 2 of 3 runtime operations eliminated statically
```

`oofc test` prints the report before it runs the tests. It then also contains the checks in the test functions.

### `--report-file=<path>` {#report-file}

Writes the report to a file instead of printing it. Without `--report`, the form is JSON. The file is written only if the program
has no errors, and before `oofc run` starts it.

### `--no-arith-report` {#no-arith-report}

Leaves out of the report the [checks of arithmetic](../../language-reference/book/hbc/report.html#arithmetic-checks), such as
overflow. The checks themselves stay in the program.

## Demanding proofs

These options turn what is normally a runtime check or an advice into an error.

### `--strict`, `--strict=<categories>` {#strict}

Rejects a program with runtime checks that you have not written yourself: every check that the compiler would insert is an
error. If you know that such a check never fails, state it with
[`assume`](../../language-reference/book/hbc/assume.html): this is then checked when the program runs.

Without a list, all checks are covered. To cover only some of them, name their categories:

| Category | An error |
|---|---|
| `memory` | a check of [memory safety](../../language-reference/book/hbc/runtime-checks.html#checks), or against deadlocks |
| `bounds` | indexing or a slice `a[lo..hi]` that may be outside of an array |
| `arith` | [arithmetic](../../language-reference/book/hbc/report.html#arithmetic-checks) that may overflow or divide by zero |
| `stack` | a recursion whose depth is not known, see [the stack](../../language-reference/book/hbc/stack.html) |
| `contract` | a precondition, a measure (`decreases`) or an `unreachable` that is not proven |
| `all` | all of these, like `--strict` without a list |

Several categories are separated by commas: `--strict=memory,bounds`. For `stack`, for measures and for `unreachable`, an
`assume` does not help: they must be proven.

### `--static`, `--static=<categories>` {#static}

Goes further than `--strict`: the checks of `assume` are errors too, so everything must be proven. The categories are the same.
With `--static`, no runtime check remains in the program, and `oofc build` fails if it cannot compute how much stack the finished
program needs.

If `--strict` and `--static` are both given, or one of them several times, the stricter mode applies to each category. An
`assume` is an error as soon as `--static` is given for any category. To demand proofs only for a part of the program, put the
attribute `@static` or `@strict` in front of a function, or `@!static` or `@!strict` at the start of a file. They accept the same
categories: `@strict(bounds)`. See [static and strict mode](../../language-reference/book/hbc/static-mode.html).

### `--static-stack` {#static-stack}

The same as `--static=stack`: only the stack must be proven. `oofc build` then also fails if it cannot compute how much stack the
finished program needs.

### `--halts=<what>` {#halts}

What happens if the compiler cannot prove that a function [ends](../../language-reference/book/items/capabilities.html#termination-halts-and-diverges):

- `advice`, the default: an editor shows a note, and `--report=termination` lists the place.
- `all`: this is an error, except in functions declared `@diverges`. C functions must be declared `@halts` or `@diverges`.
- `off`: nothing.

A function declared `@halts` is always checked.

### `--warnings=error`, `--warnings=warn` {#warnings}

With `error`, a program with [warnings](warnings.md) is not built, and the exit code is 1. No tests are run then either.
The default is `warn`.

## The proofs

### `--hbc=optimized`, `--hbc=full` {#hbc}

With `optimized`, the default, the compiler leaves out every runtime check that it can prove to be unnecessary. With `full`, all
checks stay in the program. This shows how much the proofs save.

### `--solver=z3`, `--solver=none` {#solver}

Whether the solver z3 helps to prove [conditions](../../language-reference/book/conditions.html#the-solver) that the compiler
cannot prove by itself. The default is `z3`.

### `--solver-rlimit=<n>` {#solver-rlimit}

How much work z3 may do for one condition, in its own unit. If the limit is reached, the condition counts as not proven. Because
this is not a time limit, the result does not depend on the speed of the computer. The default is 1000000.

### `--no-cycle-checks` {#no-cycle-checks}

Leaves out the checks that find objects that own each other in a circle. If the program creates such a circle, its objects are
never destroyed, and their memory is not freed. The report states how many checks were left out.

## Messages

### `--diagnostics=pretty`, `--diagnostics=plain` {#diagnostics}

With `pretty`, the default, errors and warnings show the source code. With `plain`, each place takes one line, in the form
`file:line:column: error: message`. See [Diagnostics](diagnostics.md).

### `--color=auto`, `--color=always`, `--color=never` {#color}

Whether the output has colours. With `auto`, the default, it has them in a terminal, unless the environment variable
[`NO_COLOR`](environment.md#no_color) is set.

### `--time-passes` {#time-passes}

Shows on standard error how long each step of the compiler took. The time in which the program or its tests run is not included.

## Options for work on the compiler

The options in this section exist to measure or test a part of the compiler. A program behaves the same with and without them. The
terms are explained in the chapter on [runtime checks](../../language-reference/book/hbc/runtime-checks.html) of the language
reference.

### `--metadata=table`, `--metadata=header` {#metadata}

Where the program keeps what it needs for the checks of memory safety, such as the number of links to an object: in a separate
table, the default, or in front of each object. With `header`, a program that uses blocks of `sal.heap` is an error, since the
links into them are counted in the table. See
[where the metadata lives](../../language-reference/book/hbc/runtime-checks.html#where-the-metadata-lives).

### `--ownership-repr=<how>` {#ownership-repr}

How the program finds out whether an object would come to own itself:

- `descent`, the default: it visits all objects that the moved object owns. Nothing has to be stored.
- `parent`: each object stores its owner, and the check follows the owners.
- `label`: each object stores the outermost owner. The check is a single comparison, but moving an object changes all objects
  it owns.
- `interleaved`: `descent` and `parent` take turns until one of them is done.

### `--mirror-tier=walk`, `--mirror-tier=off` {#mirror-tier}

Whether an ownership check can use links of the program itself that lead back to the owner, such as `parent` in a tree. The default is
`walk`. Has an effect only together with `--ownership-repr=parent`.

### Turning off a single analysis {#turning-off}

Each of these options turns off one method by which the compiler avoids checks or their cost:

- `--no-count-fusion`: leaving out changes of a link count that cancel each other out,
- `--no-pins`: combining the changes of a link count across function calls,
- `--no-unread-counts`: leaving out changes of link counts that no check reads,
- `--no-untaken-counts`: proving checks of link counts that nothing increases,
- `--no-start-roots`: leaving objects out of the table that are found without it,
- `--no-object-invariants`: rules about the fields of all objects of a type,
- `--no-empty-slots`: remembering which optionals are `none` across assignments and calls,
- `--no-thread-locals`: following the values of `@tls` globals,
- `--no-atomic-locks`: replacing short `lock` blocks by atomic operations, see
  [locks that cost nothing](../../language-reference/book/concurrency.html#locks-that-cost-nothing).

### `--runtime-asserts` {#runtime-asserts}

Builds the runtime with additional checks of itself. They cost a little time.

### `--backend=llvm` {#backend-option}

Names the only code generator there is, so it has no effect.

## Backend

The compiler translates the functions of a program to LLVM IR, the language of the LLVM compiler framework. Some parts are
generated as C: the code that destroys values, global data and `main`. Clang compiles both, together with the runtime, and
the linker combines the result.

The generated files stay in the directory `<output>.c.d` next to the executable: `oof_program.ll` with the LLVM IR,
`oof_program.opt.ll` with the optimized IR, `<output>.c` and `oof_program.h` with the C code, and `oof_bridge.c`, which connects them. For a large program
there are several numbered files; see [`OOFC_C_UNITS`](environment.md#oofc_c_units).
