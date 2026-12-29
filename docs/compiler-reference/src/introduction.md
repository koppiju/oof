# Introduction

This book describes `oofc`, the compiler of oof: its commands and options, its messages, and the tools around it, such as
the editor support. The other books are the [language reference](../../language-reference/book/introduction.html), the
[standard library reference](../../stdlib-reference/book/introduction.html) and the
[poof reference](../../poof-reference/book/introduction.html) for the build tool.

Here is a program in the file `main.oof`:

```oof
use std.io

u32 second([]u32 xs) => xs[1]

u8 main() {
    numbers := [10u32, 20, 30]
    io::println(second(&numbers))
    0
}
```

```text
20
```

`oofc build` compiles it into an executable, which then runs on its own:

```console
$ oofc build main.oof
hbc: 1 check (1 bounds), 0 bookkeeping operations, 0 unsafe contexts, in 1 function; 2 of 3 runtime operations eliminated statically
stack: proven, main needs at most 17000 bytes (16384 bytes of each bound are the allowance for the C library)
$ ./main
20
```

The two lines are a summary of what the compiler could prove:

- `hbc` stands for *hybrid borrow checking*, the way oof makes memory use safe. The compiler proves as much as it can. What
  it cannot prove is checked when the program runs. Here one such *runtime check* remains: `xs[1]` might be outside
  of the slice `xs`. `oofc check main.oof --report` shows every check, with the reason and a way to remove it; see the
  [report](../../language-reference/book/hbc/report.html).
- `stack` says how much stack memory the program needs at most, if the compiler can prove a limit. See
  [the stack](../../language-reference/book/hbc/stack.html).

## Where to go next

- [Commands](commands.md): build, check, run and test a program.
- [Options](options.md) and [environment variables](environment.md), for looking things up.
- [Diagnostics](diagnostics.md): how to read errors and warnings.
- [Editor support](editors.md) and [debugging](debugging.md).
- [poof](poof.md): the build tool for programs with more than one file or with dependencies.

For the compiler and `poof`, clang must be installed: `oofc` translates a program to LLVM IR and C, which clang turns
into machine code. The script `tools/install/install.sh` in the repository (on Windows `install.ps1`)
installs `oofc`, `poof` and the VS Code extension.
