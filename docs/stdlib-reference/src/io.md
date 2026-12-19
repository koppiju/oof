# std.io

Input and output: the byte stream traits `Read` and `Write`, printing values and f-strings, writers for standard
output and standard error, and reading standard input. The console part is built on
[`sal.console`](sal.md#salconsole).

```oof
use std.io
use std.io::{ Read, Write }     // for the trait methods (`f.read_to_end(..)`, `s.write_text(..)`)
```

## Buffering

Standard output is buffered, in the C library's buffer that `print` and `println` share, so the order of all
output to it is kept. It is flushed when the program ends normally (also through `process::exit`), by
`Writer::flush`, and before input is read. Standard error is unbuffered. A panic ends the program without
flushing, so output printed shortly before a panic may be lost.

## Streams: `Read` and `Write`

*Since 0.0.8.* A byte stream is read through the trait `Read` and written through the trait `Write`. Both are
implemented by files ([`fs::File`](fs.md)), the console's `Reader` and `Writer` below, and the stream sockets
`TcpStream` and `UnixStream` of [std.net](net.md); generic code takes any of them (`[R: Read]`). An implementation
defines `read` or `write` (and `flush` if it buffers); the other methods are provided, built on them. Calling a
trait method with `.` needs the trait in scope: `use std.io::{ Read, Write }`.

| Item | Description |
|---|---|
| `pub errset EndErr ( UNEXPECTED_END )` | Why a stream ended too early: `read_exact` reached the end before its buffer was full. |
| `pub errset IoErr = FsErr \| NetErr \| ConsoleErr \| EndErr` | Why a stream operation failed: the union of the error sets of all streams. Ids with the same name in several sets (`INTERRUPTED`, `INVALID`, `OTHER`, ...) are named through their own set: `FsErr::INTERRUPTED`. |
| `pub trait Read` | A source of bytes. |
| `usize mut.read([]mut u8 buf) !IoErr` | Required. Reads into the start of `buf`; returns the number of bytes read, 0 only at the end of the stream (or for an empty `buf`), possibly fewer than `buf.len` before the end. |
| `u0 mut.read_exact([]mut u8 buf) !IoErr` | Fills all of `buf`, repeating partial reads; `UNEXPECTED_END` if the stream ends first. |
| `u0 mut.read_to_end(&mut [u8] out) !IoErr` | Reads to the end of the stream and appends the bytes to `out`, which keeps what was read before an error. |
| `u0 mut.read_text_to_end(&mut [char] out) !IoErr` | The same, appending the bytes as text (not checked to be UTF-8). |
| `pub trait Write` | A destination of bytes. |
| `usize mut.write([]u8 bytes) !IoErr` | Required. Writes from the start of `bytes`; returns the number of bytes written, possibly fewer than `bytes.len`. |
| `u0 mut.write_all([]u8 bytes) !IoErr` | Writes all of `bytes`, repeating partial writes; after an error an unknown part has been written. |
| `u0 mut.write_text([]char text) !IoErr` | Writes all of `text`. |
| `u0 mut.write_line([]char text) !IoErr` | Writes all of `text` and a line break. |
| `u0 mut.flush() !IoErr` | Passes buffered data on; by default nothing (`Writer` flushes standard output). |

The provided methods fail with `IoErr`, because they are written once for every stream. The types' own methods
come first in a call and keep their precise error sets: `File::read` fails with `FsErr`, `TcpStream::write_all` with
`NetErr`, `Writer::write_line` with `ConsoleErr`. The trait methods add what a type does not have itself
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

The `%` form of 0.0.1 to 0.0.6 (`io::println("x = %", x)`) is an error whose fix writes the f-string.

## Writers and readers

| Item | Description |
|---|---|
| `pub use sal.console::{ ConsoleErr }` | Why console input or output failed: `errset ConsoleErr ( BROKEN_PIPE, INTERRUPTED, NO_SPACE, INVALID, OTHER )`, see [`sal.console`](sal.md#salconsole). |
| `@copy pub struct Writer(u1 to_err)` | A place text goes to: standard output or standard error. Implements `Write`; its own methods below write everything and need no mutable place. |
| `pub Writer stdout()` | The writer of standard output (buffered, shared with `print`). |
| `pub Writer stderr()` | The writer of standard error (unbuffered). |
| `pub u0 .write([]char text) !ConsoleErr` | Writes all of `text`, repeating partial writes. Fails with `BROKEN_PIPE` if the reader has gone, and with the other ids of `ConsoleErr`. |
| `pub u0 .write([]u8 bytes) !ConsoleErr` | Writes all of `bytes`. |
| `pub u0 .write_line([]char text) !ConsoleErr` | Writes `text` and a line break. |
| `pub u0 .flush() !ConsoleErr` | Writes the buffered output now; does nothing for standard error. |
| `@copy pub struct Reader()` | The reader of standard input. Implements `Read`. |
| `pub Reader stdin()` | The reader of standard input. |
| `pub usize .read([]mut u8 buf) !ConsoleErr` | Reads into the start of `buf`, after flushing standard output. Returns the number of bytes read, 0 at the end of the input; it may be fewer than are available. |
| `pub usize .read([]mut char buf) !ConsoleErr` | The same for text. |
| `pub ?[char] read_line() !ConsoleErr` | The next line of standard input without its line break (`\n` or `\r\n`), or `none` at the end of the input; a last line without a line break is returned too. Reads byte by byte, so nothing after the line is consumed. The caller owns the line. |

## Example

The program reads lines until the end of its input; given the two lines `Ada` and `Alan`, it prints:

```oof
use std.io

u8 main() {
    out := io::stdout()
    out.write_line("names:") catch e {
        io::eprintln(f"cannot write: {e}")
        return 1
    }
    mut count := 0
    loop {
        line := io::read_line()!! ?? break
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

## Planned

Buffered readers and writers.
