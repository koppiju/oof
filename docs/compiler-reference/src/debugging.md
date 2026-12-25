# Debugging

oof programs can be examined with the debuggers **lldb** and **gdb**. They stop at lines of the oof source, step through it
and show variables as oof values. The easiest ways are [`poof debug`](#with-poof) for a project and
[VS Code](#in-vs-code).

Without either, build the program with `-g` and start lldb with the oof formatters:

```oof,panic
use std.io

u32 second([]u32 xs) => xs[1]

u8 main() {
    io::println(second(&[1]))
    0
}
```

```console
$ oofc build -g main.oof
$ lldb -o "command script import $(oofc debug-support --print-path)/oof_lldb.py" -o oof-break-panics main
(lldb) run
oof: stopped at main.oof:3:25
…
    frame #3: main`second(xs=len=1) at main.oof:3:25
-> 3   	u32 second([]u32 xs) => xs[1]
                                    ^
```

The program has stopped where the index is out of range. `bt` shows the calls that led there, `up` and `down` move between
them, and `v` shows the variables. To stop at a certain line, enter `b main.oof:6` before `run`.

## Building for a debugger

`-g` adds the information a debugger needs and turns off optimizations, so that the program runs line by line as written.
It does not change what the program does or which runtime checks it has.

| Command | Debug information | Optimized |
|---|---|---|
| `oofc build` | no | yes |
| `oofc build -g` | yes | no |
| `poof build`, `poof run` | yes | no |
| `poof build --release` | with `-g` only | yes |

For a build that is optimized and can be debugged, set `OOFC_CFLAGS=-O2` together with `-g`. The debugger may then skip
lines and miss variables.

## Showing oof values

The compiler comes with formatters for lldb and gdb. With them, values are shown much as they are written in oof:

- text as text, `"oof"`, and other arrays and slices as their elements,
- `none` or `some(7)` for an optional, `Ok(..)` or `Err(..)` for a result,
- enums by their variant with its contents: `Rect(w: 2, h: 3)`,
- links and owners as the value they lead to,
- `Map` as its entries and `Set` as its elements.

If a function has two variables of the same name in different blocks, the second one is shown as `i__2`.

`oofc debug-support` writes the formatters into the cache directory and helps to load them:

| Command | Prints |
|---|---|
| `oofc debug-support --print-path` | the directory with the scripts `oof_lldb.py` and `oof_gdb.py` |
| `oofc debug-support --lldb-commands` | the commands that load them in lldb |
| `oofc debug-support --gdb-commands` | the commands that load them in gdb |

They also add the command `oof-break-panics`: the debugger then stops when the program panics or a runtime check fails, at
the line of the oof source that caused it.

## With poof

`poof debug` builds the project for debugging and starts lldb, or gdb with `--gdb`. The formatters are loaded, and the
debugger stops at panics. Arguments for the program follow after `--`: `poof debug -- input.txt`. Enter `run` to start the
program. See the [poof reference](../../poof-reference/book/commands.html).

## In VS Code

With the [extension](editors.md#vs-code), press **F5** in an `.oof` file to debug it. In a poof project, the project is
built and started; otherwise the single file. Breakpoints, stepping, watch expressions and the call stack work as for other
languages, and the debugger stops at panics. The extension uses `lldb-dap`, a part of LLVM. Its README describes the
settings `oof.debug.lldbDap` and `oof.debug.poofPath` and how to write a `launch.json`.

## If the debugger does not start

The formatters need a debugger that was built with Python. After an update of Python, lldb or gdb may fail with
`libpython3.x.so: cannot open shared object file`. Installing the debugger again solves this.
