# std.io

Input and output on the console: printing values and f-strings, writers for standard output and standard error,
and reading standard input. Built on [`sal.console`](sal.md#salconsole).

```oof
use std.io
```

## Buffering

Standard output is buffered, in the C library's buffer that `print` and `println` share, so the order of all
output to it is kept. It is flushed when the program ends normally (also through `process::exit`), by
`Writer::flush`, and before input is read. Standard error is unbuffered. A panic ends the program without
flushing, so output printed shortly before a panic may be lost.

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
| `@copy pub struct Writer(u1 to_err)` | A place text goes to: standard output or standard error. |
| `pub Writer stdout()` | The writer of standard output (buffered, shared with `print`). |
| `pub Writer stderr()` | The writer of standard error (unbuffered). |
| `pub u0 .write([]char text) !ConsoleErr` | Writes all of `text`, repeating partial writes. Fails with `BROKEN_PIPE` if the reader has gone, and with the other ids of `ConsoleErr`. |
| `pub u0 .write([]u8 bytes) !ConsoleErr` | Writes all of `bytes`. |
| `pub u0 .write_line([]char text) !ConsoleErr` | Writes `text` and a line break. |
| `pub u0 .flush() !ConsoleErr` | Writes the buffered output now; does nothing for standard error. |
| `@copy pub struct Reader()` | The reader of standard input. |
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

`Reader` and `Writer` traits, and buffered readers and writers.
