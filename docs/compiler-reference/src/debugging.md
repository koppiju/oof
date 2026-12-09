# Debugging

*Preview (D245).* oof programs are debugged with the standard debuggers, **lldb** (default) and **gdb**: breakpoints
on `.oof` lines, stepping line by line, the call stack with the oof function names, and the variables shown as oof
values. Only the [LLVM backend](options.md#backends) emits debug information.

## Building for a debugger

| Build | Debug information | Optimization |
|---|---|---|
| `oofc build -g file.oof` (`--debug-info`) | yes, with the LLVM backend (chosen by `-g`) | none (`-O0`; `OOFC_CFLAGS=-O2` overrides it) |
| `poof build` (mode `dev`) | yes (`debug-info = true`) | `opt-level = 0` |
| `poof build --release` | only with `-g` or `debug-info = true` in `[mode.release]` | `opt-level = 2` |
| `poof debug` | always | as the mode says |

`-g` together with `--backend=c` is an error: the C backend emits no debug information. Debug information changes
nothing that runs: the program behaves the same and the [report](options.md#the-instrumentation-report) lists the
same checks (only the byte counts of the stack bounds differ, as unoptimized frames are larger).

What the debug information holds:

- a line table that maps the code of every statement to its `.oof` line and column; the C parts of the program (the
  glue, the bridge to the runtime, the runtime itself) are compiled with `-g` and step through their C sources;
- every function under its oof name (`List::push`, `main`), with its parameters and the variables declared in the
  source; the compiler's own temporaries are not shown. Two variables of one name in sibling blocks (`for i in ..`
  twice) are shown as `i` and `i__<n>`;
- the types under their oof names: `u32`, `[char]`, `[]u32`, `?Point`, `Map[u32, [char]]`, `Shape`, `*Node`,
  `&Node`. Structs show their fields by name; an enum is its `tag` (the variant's name) and the union `u` of the
  payloads (a member per variant, with the payload's fields); `[T]` is `data`/`len`/`cap`, `[]T` is `ptr`/`len`;
  an optional is `some`/`val` or, where `none` is a null pointer, the pointer itself; links and owners point to their
  targets. The library's sources are embedded in the compiler, so their lines show without source text.

## Formatters

The compiler ships formatters that show oof values as oof writes them: `[char]` and `[]char` as text (`"oof"`),
`[T]` and `[]T` as their elements (`len=4 {[0] = 1, ...}`), `?T` as `none` or `some(7)`, enums as their variant with
the payload (`Rect(w: 2, h: 3)`), results as `Ok(..)`/`Err(..)`, links and owners as their targets, `Map` as its
entries (`[key] = value`) and `Set` as its elements. `oofc debug-support` writes them into the cache directory:

```text
oofc debug-support --print-path      the directory of the scripts
oofc debug-support --lldb-commands   the lldb commands that load them
oofc debug-support --gdb-commands    the gdb commands that load them
```

In lldb, `command script import <dir>/oof_lldb.py` loads them; in gdb, `source <dir>/oof_gdb.py`. Both add the
command `oof-break-panics`: breakpoints on the runtime's panics and failed runtime checks (`oofrt_panic`,
`oofrt_fail`, ...); when the program stops in one, the debugger selects the innermost frame of oof code, so it shows
the line of the failing operation (the index of a failed bounds check, the move of a failed ownership check).

## `poof debug`

`poof debug [--gdb] [-- <args>]` builds the project with debug information and starts lldb (gdb with `--gdb`) on it
with the formatters loaded and `oof-break-panics` set; `run` starts the program with `<args>`. See the
[poof reference](../../poof-reference/book/commands.html).

Without poof:

```sh
oofc build -g main.oof -o main
lldb -o "command script import $(oofc debug-support --print-path)/oof_lldb.py" -o oof-break-panics main
```

## VS Code

The extension contributes the debug type `oof` (it runs `lldb-dap`, LLVM's debug adapter): **F5** in an `.oof` file
debugs it without a `launch.json` (a file in a poof project debugs the project, built with `poof build -g`; a single
file is built with `oofc build -g`). Breakpoints, stepping, the variables with the formatters, watch expressions and
the call stack work as for C; a panic or failed runtime check stops at its oof line. See the extension's README for
the launch configuration and the settings `oof.debug.lldbDap` and `oof.debug.poofPath`.

## Requirements

clang (the LLVM backend), and lldb (with Python, for the formatters) or gdb (with Python). After an update of the
system's Python, a debugger built against the old version may fail to start (`libpython3.x.so: cannot open shared
object file`); reinstalling the debugger fixes it.
