# std.term

Controlling the terminal: whether there is one, how large it is, and reading single keys without waiting for the Enter
key. These are the building blocks of full-screen programs.

```oof
use std.io
use std.term

u8 main() {
    if some(size) = term::size() {
        io::println(f"{size.cols} columns, {size.rows} rows")
    } else {
        io::println("not running in a terminal")
    }
    0
}
```

```text
not running in a terminal
```

The output above is that of a program whose output goes to a file or a pipe.

## About the terminal

### `is_terminal` {#is_terminal}

```oof,item
pub u1 is_terminal()
```

Whether standard input and standard output are both connected to a terminal, not to a file or a pipe.

### `size` {#size}

```oof,item
pub ?Size size()
```

The size of the terminal, or `none` if the program does not run in one.

### `Size` {#Size}

```oof,item
@copy @impl(Fmt, Eq)
pub struct Size(pub u16 cols, pub u16 rows)
```

The size of a terminal in characters.

### `size_changed` {#size_changed}

```oof,item
pub u1 size_changed()
```

Whether the size has changed since the last call, while raw mode was on. Ask `size` for the new one.

## Raw mode

Normally a terminal shows what is typed and passes it on line by line. In *raw mode*, the program receives every key at
once, and nothing is shown unless the program prints it. That includes Ctrl-C, which arrives as the byte 3 and does not
end the program.

```oof
use std.io
use std.term
use std.term::{ RawMode }
use std.time::{ Duration }

u8 main() {
    if !term::is_terminal() {
        io::println("not running in a terminal")
        return 0
    }
    _raw := RawMode::enter()!!      // raw mode lasts until the end of `main`
    io::print("press a key within 5 seconds\r\n")
    if term::wait_input(Duration::from_secs(5)) {
        mut [u8; 16] keys = [0; 16]
        n := io::stdin().read(&mut keys)
        io::print(f"{n} bytes\r\n")
    }
    0
}
```

```text
not running in a terminal
```

### `RawMode` {#RawMode}

```oof,item
pub struct RawMode()
```

Raw mode, for as long as this value exists. Only one can exist at a time. A line break `\n` only moves the cursor down in
raw mode, so print `\r\n`.

The terminal always gets its previous mode back: also when the program exits or panics, or is ended by one of the
signals SIGHUP, SIGINT, SIGQUIT and SIGTERM.

### `RawMode::enter` {#rawmode-enter}

```oof,item
pub RawMode enter() !ConsoleErr
```

Switches the terminal to raw mode. Fails with `NotTerminal` if the program does not run in a terminal, and with `Busy` if
raw mode is already on.

### `RawMode::enter_with` {#rawmode-enter_with}

```oof,item
pub RawMode enter_with([]char reset) !ConsoleErr
```

Like `enter`, for programs that change more than the mode, such as switching to a second screen with an escape
sequence. `reset` is written whenever raw mode ends and should undo these changes: `"\x1b[?1049l"` leaves the second
screen. Fails with `Invalid` if `reset` is longer than `RESET_CAP` bytes.

### `RawMode::drop` {#rawmode-drop}

```oof,item
@implicit pub u0 drop(Self self)
```

Runs where the value goes out of scope: writes buffered output and the text given to `enter_with`, and gives the
terminal its previous mode back.

### `RESET_CAP` {#RESET_CAP}

```oof,item
pub usize RESET_CAP = console::LEAVE_CAP
```

The greatest length of the text for `enter_with`: 256 bytes.

## Waiting for a key

### `wait_input`, `try_wait_input` {#wait_input}

```oof,item
pub u1 wait_input(Duration timeout)
@nopanic pub u1 try_wait_input(Duration timeout) !ConsoleErr
```

Waits until there is something to read from standard input, but not longer than `timeout`. Buffered output is written
first. The result is `false` if the time is over, or if a signal ended the wait, for example because the size of the
terminal changed. If the system cannot wait, `wait_input` panics and `try_wait_input` returns the error.

## Errors

### `ConsoleErr` {#ConsoleErr}

```oof,item
@copy
pub enum ConsoleErr(
    /// The other end of the stream is closed (a pipe whose reader has exited).
    BrokenPipe,
    /// A signal interrupted the operation before anything was transferred.
    Interrupted,
    /// The device or file behind the stream is full.
    NoSpace,
    /// The stream is not open or does not allow the operation.
    Invalid,
    /// Standard input or output is not a terminal, so terminal control (raw mode, the size) is not available.
    NotTerminal,
    /// The terminal is already in raw mode.
    Busy,
    /// Any other failure of the system.
    Other,
)
```

Why an operation on the terminal failed. The type is declared in [`sal.console`](sal.md#salconsole).
