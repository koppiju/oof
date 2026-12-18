# std.io

Input and output: the byte stream traits `Read` and `Write`, buffered readers and writers, printing values and
f-strings, writers for standard output and standard error, and reading standard input. The console part is built on
[`sal.console`](sal.md#salconsole).

```oof
use std.io                      // `Read` and `Write` are in the prelude: their methods need no `use`
```

## Buffering

Standard output is buffered, in the C library's buffer that `print` and `println` share, so the order of all
output to it is kept. It is flushed when the program ends normally (also through `process::exit`), by
`Writer::flush`, and before input is read. Standard error is unbuffered. A panic ends the program without
flushing, so output printed shortly before a panic may be lost.

## Streams: `Read` and `Write`

*Since 0.0.9.* A byte stream is read through the trait `Read` and written through the trait `Write`. Both are
implemented by files ([`fs::File`](fs.md)), the console's `Reader` and `Writer` below, the buffered `BufReader` and
`BufWriter`, and the stream sockets
`TcpStream` and `UnixStream` of [std.net](net.md); generic code takes any of them (`[R: Read]`). An implementation
defines `read` or `write` (and `flush` if it buffers); the other methods are provided, built on them. Both traits
are in the [prelude](prelude.md) (*since 0.0.9*, Q97), so `f.read_to_end(&mut out)` works without a `use`; an
explicit `use std.io::{ Read, Write }` stays valid. Loading `std.io` into every program costs check time only: a
program gets code only for the library functions it reaches.

Where a type has a method of its own with the name of a trait method, the type's method wins, also for the
methods of the prelude's traits: `s.write_all(bytes)` on a `TcpStream` is `TcpStream::write_all`, which fails with
`NetErr`, not `Write::write_all`, which fails with `IoErr`. The choice never depends on what is imported.

| Item | Description |
|---|---|
| `@copy pub enum EndErr(UnexpectedEnd)` | Why a stream ended too early: `read_exact` reached the end before its buffer was full. |
| `pub enum IoErr = FsErr \| NetErr \| ConsoleErr \| EndErr \| HeapErr` | Why a stream operation failed: the union enum of the error enums of all streams, and `HeapErr` of [`std.mem`](mem.md) (`OutOfMemory`: no memory left for what was read; *since 0.0.12, preview*). Variants with the same name in several of them (`Interrupted`, `Invalid`, `Other`, ...) are named through their own enum: `FsErr::Interrupted`; the others bare: `UnexpectedEnd`. |
| `pub trait Read` | A source of bytes. |
| `usize mut.read([]mut u8 buf) !IoErr` | Required. Reads into the start of `buf`; returns the number of bytes read, 0 only at the end of the stream (or for an empty `buf`), possibly fewer than `buf.len` before the end. |
| `u0 mut.read_exact([]mut u8 buf) !IoErr` | Fills all of `buf`, repeating partial reads; `UnexpectedEnd` if the stream ends first. |
| `u0 mut.read_to_end(&mut [u8] out) !IoErr` | Reads to the end of the stream and appends the bytes to `out`, which keeps what was read before an error. |
| `u0 mut.read_text_to_end(&mut [char] out) !IoErr` | The same, appending the bytes as text (not checked to be UTF-8). |
| `pub trait Write` | A destination of bytes. |
| `usize mut.write([]u8 bytes) !IoErr` | Required. Writes from the start of `bytes`; returns the number of bytes written, possibly fewer than `bytes.len`. |
| `u0 mut.write_all([]u8 bytes) !IoErr` | Writes all of `bytes`, repeating partial writes; after an error an unknown part has been written. |
| `u0 mut.write_text([]char text) !IoErr` | Writes all of `text`. |
| `u0 mut.write_line([]char text) !IoErr` | Writes all of `text` and a line break. |
| `u0 mut.flush() !IoErr` | Passes buffered data on; by default nothing (`Writer` flushes standard output). |

The provided methods fail with `IoErr`, because they are written once for every stream. The types' own methods
come first in a call and keep their precise error types: `File::read` fails with `FsErr`, `TcpStream::write_all` with
`NetErr`, `Writer::try_write_line` with `ConsoleErr` (its plain `write_line` panics instead, below). The trait methods add what a type does not have itself
(`f.read_to_end(&mut out)` on a file) and serve generic code.

```oof
use std.io
use std.io::{ IoErr, Write }

// Writes a greeting to a file, the console or a socket alike.
u0 greet[W: Write](&mut W to, []char name) !IoErr {
    to.write_text("hello, ")!
    to.write_line(name)!
}

u8 main() {
    mut out := io::stdout()
    greet(&mut out, "streams")!!
    0
}
```

```text
hello, streams
```

## Printing

`print`, `println`, `eprint` and `eprintln` are implemented by the compiler. Each takes exactly one argument: an
[f-string](../../language-reference/book/expr/format.html) or a single value whose type implements
[`Fmt`](fmt.md) (numbers, `u1`, `char`, strings, and the types implementing `Fmt`; links and owners are printed as
their targets). Output errors are ignored.

| Function | Description |
|---|---|
| `io::print(x)` | Writes `x` to standard output. |
| `io::println(x)` | Writes `x` and a line break to standard output. |
| `io::eprint(x)` | Writes `x` to standard error (*since 0.0.8*). |
| `io::eprintln(x)` | Writes `x` and a line break to standard error. |
| `io::try_print(x) !IoErr` | Like `print`, but fails with the first write error (*since 0.0.12, preview*). |
| `io::try_println(x) !IoErr` | Like `println`, but fails with the first write error (*preview*). |
| `io::try_eprint(x) !IoErr` | Like `eprint`, but fails with the first write error (*preview*). |
| `io::try_eprintln(x) !IoErr` | Like `eprintln`, but fails with the first write error (*preview*). |

**Printing never panics** (*preview*, D-2026-12-12d). Writing formatted text panics neither on a failed write nor
when memory is exhausted, so `@nopanic` code may print (only a value's own `fmt` may panic, through its own code; the
compiler reports that at the call). The plain forms ignore write errors; the `try_` forms report them, like every
`try_` function of `std` (D218), and are what `@nopanic` code uses when output matters:

```oof
use std.io

@nopanic
u8 main() {
    n := 42
    io::try_println("hi") catch { return 1 }
    io::try_println(f"n = {n}") catch { return 1 }
    0
}
```

```text
hi
n = 42
```

The error is `IoErr` (a `ConsoleErr` variant, e.g. `BrokenPipe` when the reader of a pipe has gone, or `Invalid` when
the stream is closed), like `try_readln`. The text is written piece by piece as it is formatted (no buffer is built
first), and the first failed write is sticky: nothing after it is written, and the print fails once formatting ends.
**Partial output:** the pieces before the failed write are out already, so a failed print may leave the first part of
its text (in the C library's buffer for standard output, which a later flush may still write). Standard output is
buffered, so a write error often shows only when the buffer is written out: by a later print or by
`io::stdout().try_flush()`, which reports it.

The `%` form of 0.0.1 to 0.0.6 (`io::println("x = %", x)`) is an error whose fix writes the f-string.

## Reading standard input

*Since 0.0.9.* The simplest way to read input: `io::readln()` returns the next line as text, without its line break;
`io::read()` returns all of the rest of the input at once: it reads until the end of the input (EOF), not just one
line. At a terminal, the user ends a line with Enter and the input with Ctrl+D (at the start of a line); piped or
redirected input ends with the pipe or file. Both return empty text at the end of the input, so an empty result
from `readln` is either an empty line or the end; code that must tell them apart, such as a loop over the lines of a
piped file, uses `io::try_readln()`, which returns `none` at the end. Reading standard input rarely fails, so
`readln` and `read` panic if it does; `io::try_readln()` and `io::try_read()` return the error instead. Like every
`try_` function of `std`, they never panic (they are `@nopanic`, *since 0.0.12, preview*, D-2026-12-12d): running out
of memory for the text is the error `OutOfMemory` (of `HeapErr`, part of `IoErr`), so `@nopanic` code may read
input.

```oof
name := io::readln()    // one line: waits for Enter
text := io::read()      // everything: waits for Ctrl+D at a terminal, or the end of `prog < notes.txt`
```

*Since 0.0.9.* `io::readln(prompt)` asks first: it writes `prompt` to standard output without a line break and
flushes standard output, so that the prompt is shown before the program waits, then reads the line like
`io::readln()`. A string literal or an f-string picks this form (an f-string is converted to text where text is
expected):

```oof
k := usize::parse(io::readln("num > "))!!
name := io::readln(f"name of player {i} > ")
```

| Function | Description |
|---|---|
| `pub [char] readln()` | The next line of standard input without its line break (`\n` or `\r\n`); a last line without a line break is read too; empty at the end of the input (like an empty line). Panics if reading fails. |
| `pub [char] read()` | All of the rest of standard input, as text: reads until the end of the input (EOF), not one line; at a terminal until the user presses Ctrl+D, with piped input until the pipe or file ends. Empty if the input has ended already. For one line use `readln`. Panics if reading fails. |
| `pub [char] readln([]char prompt)` | Writes `prompt` to standard output (no line break) and flushes it, then reads the next line like `readln()`. Empty at the end of the input. Panics if writing or reading fails. |
| `@nopanic pub ?[char] try_readln() !IoErr` | Like `readln`, but `none` at the end of the input (an empty line is `some("")`), and failing with the error of the console, or `HeapErr::OutOfMemory` if no memory is left for the line, instead of panicking. |
| `@nopanic pub ?[char] try_readln([]char prompt) !IoErr` | Like `readln(prompt)` (shows the prompt, then reads a line), but `none` at the end of the input, and failing with the error of the console, from writing the prompt or reading, or `OutOfMemory`, instead of panicking. |
| `@nopanic pub [char] try_read() !IoErr` | Like `read` (all of the input until its end, Ctrl+D at a terminal), failing with the error of the console, or `OutOfMemory`, instead of panicking. |

The functions share one buffer: standard input is read in chunks of `BUFFER_SIZE` bytes, so many lines cost few system
calls. The buffer is per thread (a thread-local fixed array, so the functions need no lock and no runtime check): a
program reads standard input from one thread. The methods of `stdin()` read past that buffer: a program uses either
these functions or a `Reader`, not both. The bytes are taken as text (not checked to be UTF-8).

```oof
use std.io

// Asks for a name and greets it.
u8 main() {
    name := io::readln("your name: ")
    io::println(f"hello, {name}!")
    0
}
```

```text
your name: hello, Ada!
```

To read every line, up to the end of the input, loop over `try_readln` (`!!` panics if reading fails, like
`readln`):

```oof
use std.io

// Greets every name of standard input, then counts them.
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

The loop of earlier previews, `while some(name) = io::readln()`, is a type error whose fix calls `io::try_readln()!!`.

## Writers and readers

Writing to the console and reading standard input rarely fail, so the methods of `Writer` and `Reader` come in two
forms (*since 0.0.9*, D218): the plain one panics with the error and the call, the `try_` form returns the error.

| Item | Description |
|---|---|
| `pub use sal.console::{ ConsoleErr }` | Why console input or output failed: `@copy enum ConsoleErr(BrokenPipe, Interrupted, NoSpace, Invalid, Other)`, see [`sal.console`](sal.md#salconsole). |
| `@copy pub struct Writer(u1 to_err)` | A place text goes to: standard output or standard error. Implements `Write`; its own methods below write everything and need no mutable place. |
| `pub Writer stdout()` | The writer of standard output (buffered, shared with `print`). |
| `pub Writer stderr()` | The writer of standard error (unbuffered). |
| `pub u0 .write([]char text)`, `.write([]u8 bytes)` | Writes all of `text` (or `bytes`), repeating partial writes. Panics if writing fails. |
| `pub u0 .write_line([]char text)` | Writes `text` and a line break. Panics if writing fails. |
| `pub u0 .flush()` | Writes the buffered output now; does nothing for standard error. Panics if writing fails. |
| `@nopanic pub u0 .try_write([]char text) !ConsoleErr`, `.try_write([]u8 bytes)` | Like `write`, returning the error: `BrokenPipe` if the reader has gone, or another id of `ConsoleErr`. |
| `@nopanic pub u0 .try_write_line([]char text) !ConsoleErr` | Like `write_line`, returning the error. |
| `@nopanic pub u0 .try_flush() !ConsoleErr` | Like `flush`, returning the error. |
| `@copy pub struct Reader()` | The reader of standard input. Implements `Read`. |
| `pub Reader stdin()` | The reader of standard input. |
| `pub usize .read([]mut u8 buf)` | Reads into the start of `buf`, after flushing standard output. Returns the number of bytes read, 0 at the end of the input; it may be fewer than are available. Panics if reading fails. |
| `pub usize .read([]mut char buf)` | The same for text. |
| `@nopanic pub usize .try_read([]mut u8 buf) !ConsoleErr`, `.try_read([]mut char buf)` | Like `read`, returning the error. |
| `@nopanic pub u1 .try_read_line(&mut [char] line) !ConsoleErr \| HeapErr` | Like `read_line`, returning the error, or `OutOfMemory` if no memory is left for the line. |
| `pub u1 .read_line(&mut [char] line)` | Reads the next line of standard input into `line`, replacing its contents, without the line break (`\n` or `\r\n`); a last line without a line break is read too. Returns `false` at the end of the input. Reads byte by byte, so nothing after the line is consumed (a started program or a later `BufReader` sees the rest); for many lines `io::try_readln()` or a `BufReader` is faster. Panics if reading fails. *Since 0.0.9*; replaces the function `io::read_line()`. |

## Buffered streams

*Since 0.0.9.* `BufReader` reads its source in chunks of `BUFFER_SIZE` bytes into a buffer and hands the bytes out from
there; `BufWriter` collects small writes in a buffer and passes them on in chunks. Many small reads or writes then
cost few system calls. Both implement `Read` or `Write` themselves, so they have the stream methods, and generic
code takes them like any stream.

A `BufReader` is linear exactly when its source is (`@linear(R)`, *since 0.0.9*, Q98b): a reader of a linear source
(a type of the program) must be consumed with `r->into_inner()`, which gives the source back, while a reader of
standard input, a file or a socket (affine *since 0.0.16*) may simply go out of scope, which closes the file or the
socket.

A `BufWriter` is linear: it must be consumed, so a program that forgets one does not compile, and bytes still in its
buffer are never dropped unnoticed. `w->finish()!` passes them on, flushes the destination and returns it (Q98a). If
that fails, the error leaves the function and the writer is given up by its
[error-path destructor](../../language-reference/book/errors.html#error-path-destructors): the bytes are dropped and the
destination is given up by its own error-path destructor or destroyed if it is affine, so a file is closed.
Destinations without either (a linear type of the program) cannot be buffered; affine ones (a `File`, the console's
`Writer`) need nothing. There is no implicit
flush when a writer goes out of scope: a destructor could not report a failed write.

Reading line by line belongs to `BufReader` (Q98c): a plain stream (a `File`, a socket) has no `read_line`, since
reading a line from it unbuffered would cost one system call per byte. Calling it is an error whose hint wraps the
stream: `mut r := BufReader(f)`, then `r.read_line(&mut line)`.

| Item | Description |
|---|---|
| `pub usize BUFFER_SIZE = 8192` | The size of the buffer of a `BufReader` or `BufWriter`, in bytes. |
| `@linear(R) pub struct BufReader[R: Read]` | A buffered reader of the source `R`, linear exactly when `R` is. Implements `Read`. |
| `pub Self init(R inner)` | A buffered reader of `inner`: `BufReader(file)`. |
| `pub u1 mut.read_line(&mut [char] line) !IoErr` | Reads the next line into `line`, replacing its contents, without the line break (`\n` or `\r\n`); a last line without a line break is read too. Returns `false` at the end of the source. The bytes are taken as text (not checked to be UTF-8). |
| `pub R into_inner(Self self)` | Returns the source. Bytes read ahead into the buffer and not handed out yet are lost. |
| `@linear pub struct BufWriter[W: Write]` | A buffered writer to the destination `W`. Implements `Write`; `flush` passes the buffered bytes on and flushes the destination. |
| `pub Self init(W inner)` | A buffered writer to `inner`: `BufWriter(file)`. |
| `pub W finish(Self self) !IoErr` | Passes the buffered bytes on, flushes the destination and returns it. On an error the writer and the destination are given up by their error-path destructors. |
| `@implicit(on_error) pub u0 give_up(Self self)` | Gives the writer up where an error leaves a function that holds it: drops the buffered bytes and gives the destination up by its own error-path destructor. `w->give_up()` does it on purpose (*since 0.0.9-preview*; before, the method was the public destructor `drop`, which a linear type can no longer have). |

If writing fails, the bytes not written stay in the buffer, so a later `flush` tries them again.

```oof
use std.io
use std.io::{ BufReader, BufWriter }

// Numbers the lines of standard input.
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

## Example

The program reads lines until the end of its input; given the two lines `Ada` and `Alan`, it prints:

```oof
use std.io

u8 main() {
    out := io::stdout()
    out.try_write_line("names:") catch e {
        io::eprintln(f"cannot write: {e}")
        return 1
    }
    mut count := 0
    mut line := new [char]
    while io::stdin().read_line(&mut line) {
        count += 1
        io::println(f"{count}: hello, {line}!")
    }
    io::println(f"{count} lines")
    0
}
```

```text
names:
1: hello, Ada!
2: hello, Alan!
2 lines
```
