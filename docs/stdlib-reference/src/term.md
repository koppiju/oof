# std.term

*Preview* (D233). Terminals: whether the program runs in one, its size, raw mode, and waiting for input with a
timeout. These are the building blocks of full-screen programs; most programs use them through
the library `tui` of the repository `oof-cc-estd` (`use dep.tui`), which adds drawing, widgets and key events on top. Built on
[`sal.console`](sal.md#salconsole).

```oof
use std.term                              // term::is_terminal, term::size, term::wait_input, ...
use std.term::{ RawMode, Size }
```

Raw mode is restored whenever it ends: when its `RawMode` is dropped, when the program exits, before a panic message
is written (so that the message is readable) and when a terminating signal (SIGHUP, SIGINT, SIGQUIT, SIGTERM) ends
the program. A crashing full-screen program never leaves the terminal unusable.

## `Size`

```oof
@copy
@impl(Fmt, Eq)
pub struct Size(pub u16 cols, pub u16 rows)
```

The size of a terminal in character cells: `cols` columns and `rows` rows.

## `RawMode`

```oof
pub struct RawMode()
```

Raw mode of the terminal, for as long as the value lives: keys arrive one by one as they are typed (also Ctrl-C, as
the byte 3), without echo and line editing, and output is written as it is (a line break `\n` only moves down;
write `\r\n`). Only one `RawMode` can exist at a time. Read the keys with `io::stdin().read(&mut buf)`.

| Method | Description |
|---|---|
| `pub RawMode enter() !ConsoleErr` | Switches the terminal to raw mode. `NotTerminal` if the program does not run in one, `Busy` if raw mode is already on. |
| `pub RawMode enter_with([]char reset) !ConsoleErr` | Like `enter`; whenever raw mode ends, `reset` is written first: the escape sequence that undoes what the program set up, such as `"\x1b[?1049l"` to leave the alternate screen. `Invalid` if `reset` is longer than `RESET_CAP` bytes. |
| `@implicit pub u0 drop(Self self)` | Leaves raw mode: writes the buffered output and the reset sequence, then restores the mode the terminal had before. |

## Functions and constants

| Item | Description |
|---|---|
| `pub u1 is_terminal()` | Whether standard input and standard output are both terminals, not files or pipes. |
| `pub ?Size size()` | The size of the terminal; `none` if the program does not run in one. |
| `pub u1 wait_input(Duration timeout)` | Waits until standard input has a key (or any input), at most `timeout`, after writing the buffered output. False after the timeout and when a signal interrupted the wait, such as a change of the terminal's size in raw mode. Panics if the system cannot wait (rare). |
| `@nopanic pub u1 try_wait_input(Duration timeout) !ConsoleErr` | Like `wait_input`, but returns the error. |
| `pub u1 size_changed()` | Whether the size of the terminal changed since the last call while raw mode was on. |
| `pub usize RESET_CAP` | The longest reset sequence `enter_with` accepts (256 bytes). |

`ConsoleErr` is re-exported from `sal.console` (also as `io::ConsoleErr`).

## Example

Without a terminal (as when the output goes to a file), terminal control is refused and the program can fall back
to plain output:

```oof
use std.io
use std.term::{ RawMode }
use std.term
use std.time::{ Duration }

u8 main() {
    if !term::is_terminal() {
        io::println("not a terminal: plain output")
        return 0
    }
    _raw := RawMode::enter()!!
    io::print("press a key within 5 seconds\r\n")
    if term::wait_input(Duration::from_secs(5)) {
        mut [u8; 16] buf = [0; 16]
        n := io::stdin().read(&mut buf)
        io::print(f"{n} bytes\r\n")
    }
    0
}
```

```text
not a terminal: plain output
```
