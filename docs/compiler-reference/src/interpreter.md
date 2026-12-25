# The interpreter

`oofc run --interpret` runs a program without building it: the compiler executes its intermediate representation, step by
step. No clang is needed, and mistakes in `unsafe` code are found that a normal run does not notice. The playground of
the website uses the interpreter too.

```console
$ oofc run main.oof --interpret
hbc: 0 checks, 0 bookkeeping operations, 0 unsafe contexts, in 0 functions; 1 of 1 runtime operations eliminated statically
Hello, world!
```

The output, the exit code, the panics and the runtime checks are those of the built program. It is much slower, though: a
recursive Fibonacci function, for example, runs about 70 times slower than the built one.

## What it cannot run

If the interpreter cannot continue, it stops the program with one of these messages. The exit code is 125; for the second
message, it is 134, as for every panic.

| Message | Meaning |
|---|---|
| `error: not yet supported by the interpreter: …` | the program uses something the interpreter lacks |
| `` panic: cannot run in the interpreter: `<name>` (…) `` | the program calls a function that is not available: starting other programs, the network, links between files, or a C function outside of the list below |
| `error: undefined behaviour in unsafe code: …` | a raw pointer was used outside of its block of memory, or after the memory was freed |
| `error: deadlock: every task waits, and none can go on: …` | all threads wait for each other |
| `error: stopped after 50,000,000 steps: the program may not terminate` | the program ran for too long |

The stack is limited to 64 MiB and the memory for other values to 1 GiB.

Options that only change the executable are errors together with `--interpret`: `-g`, `--link-lib`, `--link-search` and
`--runtime-asserts`.

## The environment of the program

The program does not see the computer it runs on. Every run finds the same environment, so its result depends only on its
arguments and its input:

- **Files** exist in memory only. At the start there are the empty directories `/`, `/tmp` and `/work`, the current
  directory.
- **Environment variables**: there are none.
- **The time** advances by 10 ns with each step. `sleep` returns at once and advances the clock. The calendar time
  starts at 2026-01-01 00:00 UTC.
- **Random numbers** of the system always start from the same seed.
- **The terminal**: input and output count as redirected, so reading single keys fails with `NotTerminal`.
- **C functions**: `abs`, `labs`, `llabs`, `malloc`, `calloc`, `realloc`, `free`, `memset`, `memcpy`, `memmove`, `memcmp`,
  `memchr`, `strlen`, `strcmp`, `strncmp`, `strtol`, `strtoul` and `qsort` can be called, as well as `write` and `close`
  for the standard streams.

## Threads

All threads of the program take turns on a single one, always in the same order. A thread runs until it has to wait or its
turn is over, but is not interrupted inside a `lock` block.

`--schedule-seed=<n>` chooses another order for each number `n`. If the output of a program changes with the seed, it
depends on which thread is faster. The same seed always gives the same order, so a problem found this way can be repeated:

```console
$ oofc run main.oof --interpret --schedule-seed=7
```

## Differences in runtime checks

The [stack checks](../../language-reference/book/hbc/stack.html) measure the stack of the interpreter, so a recursion
that is too deep is stopped at another depth than in the built program. All other checks fail in the same cases, with
the same message.
