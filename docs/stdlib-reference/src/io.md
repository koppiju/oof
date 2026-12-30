# std.io

Printing to the terminal, reading input, the traits `Read` and `Write` that files, sockets and the terminal have in
common, and [controlling the terminal](#the-terminal).

This program asks for a name; here the user types `Ada`:

```oof
use std.io

u8 main() {
    name := io::readln("your name: ")
    io::println(f"hello, {name}!")
    0
}
```

```text
your name: hello, Ada!
```

The other examples on this page are shown with an input of two lines, `Ada` and `Alan`.

## Printing

The compiler implements these functions. Each takes one argument: an
[f-string](../../language-reference/book/expr/format.html) or any value that implements [`Fmt`](fmt.md).

### `println`, `print` {#println}

```oof,item
u0 println[T: Fmt](T x)
u0 print[T: Fmt](T x)
```

Writes `x` to standard output, `println` with a line break at the end. An error while writing is ignored.

### `eprintln`, `eprint` {#eprintln}

```oof,item
u0 eprintln[T: Fmt](T x)
u0 eprint[T: Fmt](T x)
```

The same for standard error, the place for messages about problems: they stay visible when the output of the program goes
to a file.

### `try_println`, `try_print`, `try_eprintln`, `try_eprint` {#try_println}

```oof,item
u0 try_println[T: Fmt](T x) !IoErr
u0 try_print[T: Fmt](T x) !IoErr
u0 try_eprintln[T: Fmt](T x) !IoErr
u0 try_eprint[T: Fmt](T x) !IoErr
```

Like the functions above, but they return an error if writing fails, for example `BrokenPipe` if the program reading the
output has ended. A part of the text may have been written then.

Standard output is *buffered*: text is collected and written in larger pieces. An error may therefore only show up when
the buffer is written, at a later call or with `io::stdout().try_flush()`. The buffer is written when it is full, before
the program reads input, and when the program ends normally. After a panic, the text that is still in the buffer may be
lost. Standard error is not buffered.

## Reading input

### `readln` {#readln}

```oof,item
pub [char] readln()
pub [char] readln([]char prompt)
```

The next line of standard input, without its line break. With a `prompt`, the text is printed first, without a line break.
At the end of the input, the result is an empty text, the same as for an empty line; use `try_readln` to tell them
apart. Panics if reading fails.

### `try_readln` {#try_readln}

```oof,item
@nopanic pub ?[char] try_readln() !IoErr
@nopanic pub ?[char] try_readln([]char prompt) !IoErr
```

Like `readln`, but returns `none` at the end of the input, and an error instead of a panic. Use it to read all lines:

```oof
use std.io

u8 main() {
    mut n := 0
    while some(name) = io::try_readln()!! {
        io::println(f"hello, {name}!")
        n += 1
    }
    io::println(f"{n} names")
    0
}
```

```text
hello, Ada!
hello, Alan!
2 names
```

### `read`, `try_read` {#read}

```oof,item
pub [char] read()
@nopanic pub [char] try_read() !IoErr
```

Everything up to the end of the input, as one text. If the input is a file or a pipe, that is its end; in a terminal,
the user ends the input with Ctrl+D at the start of a line. If reading fails, `read` panics and `try_read` returns the
error.

These functions read ahead and keep the text they have not returned yet. Therefore don't mix them with the methods of
[`stdin()`](#stdin), which do not see that text, and read standard input from one thread only.

## Reading and writing any stream

A *stream* is something bytes are read from or written to, one after another: a file, a network connection, the
terminal. All streams implement `Read` or `Write`, so a function with a bound like `[W: Write]` works with each of them:

```oof
use std.io
use std.io::{ IoErr }

// writes a greeting to a file, the terminal or a network connection
u0 greet[W: Write](&mut W to, []char name) !IoErr {
    to.write_line(f"hello, {name}")!
}

u8 main() {
    mut out := io::stdout()
    greet(&mut out, "stream")!!
    0
}
```

```text
hello, stream
```

These types implement the traits: [`File`](fs.md#File), [`TcpStream` and `UnixStream`](net.md), and in this module
`Reader`, `Writer`, `BufReader` and `BufWriter`. The traits are part of the [prelude](prelude.md), so their methods need
no `use`.

Some types have methods of their own with the name of a trait method, for example `TcpStream::write_all`. A call uses the
type's own method. It returns a more precise error type, such as `NetErr` instead of `IoErr`.

### `Read` {#Read}

```oof,item
pub trait Read {
    /// Reads into the start of `buf` and returns the number of bytes read: 0 only at the end of the stream (or for an
    /// empty `buf`), and possibly fewer than `buf.len` before the end. Waits until data arrives on a blocking stream.
    usize mut.read([]mut u8 buf) !IoErr
    /// Fills all of `buf`, repeating partial reads. `UnexpectedEnd` if the stream ends first; `buf` then holds the
    /// bytes read so far at its start.
    u0 mut.read_exact([]mut u8 buf) !IoErr
    /// Reads to the end of the stream and appends the bytes to `out`. On an error, `out` keeps what was read before.
    u0 mut.read_to_end(&mut [u8] out) !IoErr
    /// Reads to the end of the stream and appends the bytes to `out` as text (not checked to be UTF-8). On an error,
    /// `out` keeps what was read before.
    u0 mut.read_text_to_end(&mut [char] out) !IoErr
}
```

A stream to read from. An implementation defines `read`; the other methods are provided.

- `read` reads what is available, at most `buf.len` bytes, and returns how many it read. 0 means the end of the stream.
  Before the end, the result can be smaller than `buf.len`.
- `read_exact` fills all of `buf`, and fails with `UnexpectedEnd` if the stream ends before that.
- `read_to_end` and `read_text_to_end` add everything up to the end of the stream to `out`. The text is not checked to be
  valid UTF-8.

### `Write` {#Write}

```oof,item
pub trait Write {
    /// Writes from the start of `bytes` and returns the number of bytes written, which may be fewer than `bytes.len`.
    usize mut.write([]u8 bytes) !IoErr
    /// Writes all of `bytes`, repeating partial writes. On an error, an unknown part has been written.
    u0 mut.write_all([]u8 bytes) !IoErr
    /// Writes all of `text` (its bytes), repeating partial writes.
    u0 mut.write_text([]char text) !IoErr
    /// Writes all of `text` and a line break `\n`.
    u0 mut.write_line([]char text) !IoErr
    /// Passes buffered data on to its destination; by default nothing (the stream does not buffer).
    u0 mut.flush() !IoErr
}
```

A stream to write to. An implementation defines `write`, and `flush` if it collects data before writing it; the other
methods are provided.

- `write` writes as much as the stream takes at once and returns the number of bytes.
- `write_all` and `write_text` write everything, `write_line` adds a line break. If they fail, a part may have been
  written.
- `flush` writes data that the stream still holds back.

### `IoErr` {#IoErr}

```oof,item
pub enum IoErr = FsErr | NetErr | ConsoleErr | EndErr | HeapErr
```

Why reading from or writing to a stream failed. The type combines the errors of all kinds of streams. Some variants, such
as `Other`, exist in several of them; name these through their own type, as in `FsErr::Other`.

### `EndErr` {#EndErr}

```oof,item
@copy
pub enum EndErr(
    /// The stream ended before the requested number of bytes was read.
    UnexpectedEnd,
)
```

The error of `read_exact` for a stream that is too short.

## Standard output and standard error as streams

### `stdout`, `stderr` {#stdout}

```oof,item
pub Writer stdout()
pub Writer stderr()
```

Standard output and standard error, for functions that write to a stream. Printing with `println` and writing to
`stdout()` can be mixed; the order is kept.

### `Writer` {#Writer}

```oof,item
@copy
pub struct Writer
```

Standard output or standard error, returned by `stdout()` and `stderr()`. The methods below write everything they are
given. Each has a form that panics if writing fails and a `try_` form that returns the error.

### `write`, `try_write` {#writer-write}

```oof,item
pub u0 .write([]char text)
pub u0 .write([]u8 bytes)
@nopanic pub u0 .try_write([]char text) !ConsoleErr
@nopanic pub u0 .try_write([]u8 bytes) !ConsoleErr
```

Writes a text or bytes.

### `write_line`, `try_write_line` {#writer-write_line}

```oof,item
pub u0 .write_line([]char text)
@nopanic pub u0 .try_write_line([]char text) !ConsoleErr
```

Writes a text and a line break.

### `flush`, `try_flush` {#writer-flush}

```oof,item
pub u0 .flush()
@nopanic pub u0 .try_flush() !ConsoleErr
```

Writes the buffered output now. For standard error, there is nothing to do.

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

Why writing to standard output or standard error, or reading standard input, failed. The type is declared in
[`sal.console`](sal.md#salconsole).

## Standard input as a stream

### `stdin` {#stdin}

```oof,item
pub Reader stdin()
```

Standard input, for functions that read from a stream, and for reading it byte by byte.

### `Reader` {#Reader}

```oof,item
@copy
pub struct Reader()
```

Standard input, returned by `stdin()`. Each method has a form that panics if reading fails and a `try_` form that returns
the error.

### `read`, `try_read` {#reader-read}

```oof,item
pub usize .read([]mut u8 buf) ensure read <= buf.len
pub usize .read([]mut char buf) ensure read <= buf.len
@nopanic pub usize .try_read([]mut u8 buf) !ConsoleErr
@nopanic pub usize .try_read([]mut char buf) !ConsoleErr
```

Reads what is available, at most `buf.len` bytes or characters, and returns the number, 0 at the end of the input.
Buffered output is written first.

### `read_line`, `try_read_line` {#reader-read_line}

```oof,item
pub u1 .read_line(&mut [char] line)
@nopanic pub u1 .try_read_line(&mut [char] line) !ConsoleErr | HeapErr
```

Replaces the contents of `line` by the next line, without its line break. Returns `false` at the end of the input.

The method reads one byte at a time, so that whatever comes after the line stays available, for example for a program
started next. For many lines, `io::try_readln()` or a `BufReader` is faster.

## Buffered streams

Every `read` and `write` of a file or a network connection asks the operating system, which takes time. For many small
pieces of data, a buffer makes this faster: a `BufReader` reads ahead in larger pieces, and a `BufWriter` collects what
is written.

```oof
use std.io
use std.io::{ BufReader, BufWriter }

// numbers the lines of standard input
u8 main() {
    mut input := BufReader(io::stdin())
    mut out := BufWriter(io::stdout())
    mut line := new [char]
    mut n := 0
    while input.read_line(&mut line)!! {
        n += 1
        out.write_line(f"{n}: {line}")!!
    }
    discard out->finish()!!
    0
}
```

```text
1: Ada
2: Alan
```

### `BufReader` {#BufReader}

```oof,item
@linear(R)
pub struct BufReader[R: Read]
```

Reads from the stream `R` through a buffer. It implements `Read` and adds `read_line`; other streams such as files have
no `read_line`, so wrap them: `mut r := BufReader(file)`.

A `BufReader` may go out of scope, which also closes its file or connection. Only if `R` is a
[linear type](../../language-reference/book/ownership/lifecycle.html) is the reader linear too and must be ended with
`into_inner`.

### `BufReader()` {#bufreader-init}

```oof,item
pub Self init(R inner)
```

A buffered reader of `inner`.

### `read_line` {#bufreader-read_line}

```oof,item
pub u1 mut.read_line(&mut [char] line) !IoErr
```

Replaces the contents of `line` by the next line, without its line break (`\n` or `\r\n`). Returns `false` at the end of
the stream. If reading fails, `line` holds the part that was read before.

### `BufReader::into_inner` {#bufreader-into_inner}

```oof,item
pub R into_inner(Self self)
```

Ends the buffered reader and returns the stream. Data the reader has already read ahead is lost.

### `BufWriter` {#BufWriter}

```oof,item
@linear
pub struct BufWriter[W: Write]
```

Writes to the stream `W` through a buffer. It implements `Write`; `flush` writes the contents of the buffer.

A `BufWriter` is a [linear type](../../language-reference/book/ownership/lifecycle.html): the compiler requires that you
end it with `finish`, so that the rest of the data is not forgotten and an error while writing it is not overlooked.

### `BufWriter()` {#bufwriter-init}

```oof,item
pub Self init(W inner)
```

A buffered writer to `inner`.

### `BufWriter::finish` {#bufwriter-finish}

```oof,item
pub W finish(Self self) !IoErr
```

Writes the contents of the buffer and returns the stream: `f := w->finish()!`.

### `BufWriter::give_up` {#bufwriter-give_up}

```oof,item
@implicit(on_error) pub u0 give_up(Self self)
```

Ends the writer without writing the contents of the buffer. This happens by itself where a function is left because of an
error ([error-path destructors](../../language-reference/book/errors.html#error-path-destructors)); a file behind the
writer is closed. Call `w->give_up()` to do it on purpose.

### `BUFFER_SIZE` {#BUFFER_SIZE}

```oof,item
pub usize BUFFER_SIZE = 8192
```

The size of the buffers in bytes.

## The terminal {#the-terminal}

Whether there is a terminal, how large it is, and reading single keys without waiting for the Enter key. These are the
building blocks of full-screen programs.

```oof
use std.io

u8 main() {
    if some(size) = io::terminal_size() {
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

### `is_terminal` {#is_terminal}

```oof,item
pub u1 is_terminal()
```

Whether standard input and standard output are both connected to a terminal, not to a file or a pipe.

### `terminal_size` {#terminal_size}

```oof,item
pub ?TerminalSize terminal_size()
```

The size of the terminal, or `none` if the program does not run in one.

### `TerminalSize` {#TerminalSize}

```oof,item
@copy @impl(Fmt, Eq)
pub struct TerminalSize(pub u16 cols, pub u16 rows)
```

The size of a terminal in characters.

### `terminal_size_changed` {#terminal_size_changed}

```oof,item
pub u1 terminal_size_changed()
```

Whether the size has changed since the last call, while raw mode was on. Ask `terminal_size` for the new one.

### Raw mode {#raw-mode}

Normally a terminal shows what is typed and passes it on line by line. In *raw mode*, the program receives every key at
once, and nothing is shown unless the program prints it. That includes Ctrl-C, which arrives as the byte 3 and does not
end the program.

```oof
use std.io
use std.io::{ RawMode }
use std.time::{ Duration }

u8 main() {
    if !io::is_terminal() {
        io::println("not running in a terminal")
        return 0
    }
    _raw := RawMode::enter()!!      // raw mode lasts until the end of `main`
    io::print("press a key within 5 seconds\r\n")
    if io::wait_input(Duration::from_secs(5)) {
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
screen. Fails with `Invalid` if `reset` is longer than `RawMode::RESET_CAP` bytes.

### `RawMode::drop` {#rawmode-drop}

```oof,item
@implicit pub u0 drop(Self self)
```

Runs where the value goes out of scope: writes buffered output and the text given to `enter_with`, and gives the
terminal its previous mode back.

### `RawMode::RESET_CAP` {#rawmode-RESET_CAP}

```oof,item
pub usize RESET_CAP = console::LEAVE_CAP
```

The greatest length of the text for `enter_with`: 256 bytes.

### `wait_input`, `try_wait_input` {#wait_input}

```oof,item
pub u1 wait_input(Duration timeout)
@nopanic pub u1 try_wait_input(Duration timeout) !ConsoleErr
```

Waits until there is something to read from standard input, but not longer than `timeout`. Buffered output is written
first. The result is `false` if the time is over, or if a signal ended the wait, for example because the size of the
terminal changed. If the system cannot wait, `wait_input` panics and `try_wait_input` returns the error.
