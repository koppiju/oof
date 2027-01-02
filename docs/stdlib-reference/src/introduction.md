# Introduction

This book describes the library that comes with the oof compiler. It is for looking things up: every page begins with
what a module is for and a small program that uses it, followed by an entry for each function and type.

If you are new to oof, start with the [language reference](../../language-reference/book/introduction.html). The compiler
`oofc` is described in the [compiler reference](../../compiler-reference/book/introduction.html), and the build tool
`poof` in the [poof reference](../../poof-reference/book/introduction.html).

## Using the library

The library is part of the compiler; there is nothing to install. A module is imported with `use`, and its functions are
then called through the last part of its name:

```oof
use std.io
use std.time::{ Duration }

u8 main() {
    io::println("waiting")
    Duration::from_millis(10).sleep()
    io::println("done")
    0
}
```

```text
waiting
done
```

`use std.time::{ Duration }` imports a single type, which is then used without the module name.

Some things need no `use`:

- the items of the [prelude](prelude.md), such as `Clone`, `Eq` and `swap`,
- the methods and constants of the [built-in types](builtin-types.md): `"a,b".split(',')`, `u32::MAX`.

Most operations are methods of the value they work on, so typing `.` after a value in an
[editor](../../compiler-reference/book/editors.html) shows what it can do. Functions that create a value belong to its
type: `File::open("notes.txt")`, `u32::parse("42")`.

## Which module for what

| Task | Module |
|---|---|
| print and read input | [std.io](io.md) |
| numbers: limits, conversion from text, overflow | [std.num](num.md) |
| mathematics | [std.math](math.md) |
| text | [std.str](str.md) |
| search and take apart text with patterns | [std.regex](regex.md) |
| sort and search arrays | [std.array](array.md) |
| maps, sets and queues | [std.collections](collections.md) |
| files and directories | [std.fs](fs.md) |
| command-line arguments, environment variables | [std.process](process.md) |
| start other programs | [std.process](process.md) |
| network | [std.net](net.md) |
| time | [std.time](time.md) |
| random numbers | [std.random](random.md) |
| threads | [std.thread](thread.md), [std.atomic](atomic.md) |

## How to read an entry

An entry begins with the declaration as it is in the source of the library:

```oof,item
pub Duration .plus(Duration other)
```

The type comes before the name: this function returns a `Duration`. The dot before the name marks a method, called as
`d.plus(other)`. A method written `mut.name()` changes its receiver, which must therefore be mutable. A function of a type
without a dot is called through the type: `Duration::from_secs(2)`. `!E` after the parameters means that the function can
fail with an error of the type `E`, see [error handling](../../language-reference/book/errors.html).

For a type with private fields, only the name is shown. Attributes such as `@nopanic`, which promises that a function never
panics, are explained under [capabilities](../../language-reference/book/items/capabilities.html).

**What a result guarantees.** A condition after `ensure` is a promise about the result, in which the name of the function
stands for the result:

```oof,item
pub [char] .to_upper() ensure to_upper.len == this.len
```

The compiler has proven the promise and relies on it in your program. After `upper := s.to_upper()`, the access
`upper[i]` needs no check wherever `s[i]` needs none. The language reference explains
[postconditions](../../language-reference/book/conditions.html#postconditions).

**Functions in two forms.** Many operations can fail but rarely do, such as reading from an open file. They exist twice:
the plain function panics if there is an error, and the one whose name starts with `try_` returns the error. Operations
that often fail, such as opening a file, always return the error.

Every program on these pages is complete. The tests of the compiler run each of them and compare the output with the one
shown.

## No hidden checks

The oof compiler proves that a program uses memory safely, and where it cannot, it inserts a check that runs with the
program; the [report](../../language-reference/book/hbc/report.html) lists them all. The library itself contains none of
these checks, and the tests of the compiler make sure that this stays true. Checks in the report are always about your
own code.

## The three layers

The library consists of three parts, each built on the ones after it:

- `std`, the standard library: portable modules for programs. Most programs use nothing else.
- [`sal`](sal.md), the *system abstraction layer*: the small set of functions through which `std` reaches the operating
  system.
- [`cix`](cix.md), the *compiler intrinsics*: operations that correspond to single machine instructions.

`sal` and `cix` are open to all programs, but only low-level code such as a memory allocator needs them.

The library supports Linux, macOS and Windows.
