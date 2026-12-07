# Introduction

This book is the reference of *liboof*, the library that comes with the oof compiler: the standard library `std`,
the extended standard library `estd`, the system abstraction layer `sal` and the compiler intrinsics `cix`. Each module page lists every public item
with its exact declaration, says what it does, how it fails and what it takes ownership of, and shows an example.
The examples are complete programs; the test suite of the compiler builds and runs every one of them and compares
their output with the output shown here.

The language itself is described in the [language reference](../../language-reference/book/introduction.html),
the compiler program `oofc` in the [compiler reference](../../compiler-reference/book/introduction.html), the build
tool `poof` in the [poof reference](../../poof-reference/book/introduction.html).

## The layers

liboof is organized in four layers. Each layer builds only on the layers below it, and the compiler enforces
this for the library's own modules.

| Layer | Path root | Contents | Builds on |
|---|---|---|---|
| extended standard library | `estd` | larger, opinionated libraries that do not belong into `std`, such as a terminal user interface ([estd](estd.md), preview) | `std`, `cix` |
| standard library | `std` | portable, safe modules written once for every target: text, numbers, collections, files, processes, time, ... | `sal`, `cix` |
| system abstraction layer | `sal` | the small interface to the operating system: console, files, environment, clocks, processes, heap, threads. One *port* implements it per target. | `cix`, the C library |
| compiler intrinsics | `cix` | machine-level operations the compiler implements itself: bit counting, overflow-aware arithmetic, math functions, atomics, volatile accesses, hints | nothing |

`std` reaches the operating system only through `sal`; it contains no foreign function declarations apart from
calls into the compiler's own runtime. `estd` builds on `std` alone (and `cix`), never on `sal`, so it is portable
wherever `std` is; see [The extended standard library](estd.md). Programs normally import only `std` and `estd`
modules. `sal` and `cix` are open to
programs too, because drivers, allocators and other low-level code need them; see [Lower layers](cix.md).

## Using the library

The library is embedded in the compiler: an installed `oofc` needs no other files. A module is imported with
`use`, and its items are then named through the last component of its path:

```oof
use std.io
use std.time::{ Duration }
use std.time

u8 main() {
    io::println("waiting")
    Duration::from_millis(10).sleep()
    io::println(f"done: {time::unix_secs() > 0}")
    0
}
```

```text
waiting
done: true
```

A few names need no import at all: those of the [prelude](prelude.md) (`Copy`, `Clone`, `Eq`, `Ord`, `Fmt`,
`replace`, `swap`, ...).

Wherever an operation has a natural subject, it is a method of the subject's type, so typing `.` after a value
shows what can be done with it: `p.read_dir()` for a path, `s.trim()` for text, `a.sort()` for an array,
`x.checked_add(y)` for a number, `d.as_millis()` for a duration. Functions that make a value of a type are its
associated functions: `File::open(p)`, `u32::parse("42")`. The methods, functions and constants of the built-in
types (`u32::MAX`) are declared by modules of the standard library, which the prelude loads into every program, so
they need no `use` ([Built-in types](builtin-types.md)). Module-level functions remain for entry points without a
subject: `env::args`, `process::exit`, `io::println`.

Build and run a program with the compiler:

```sh
oofc build hello.oof -o hello     # compile to an executable
./hello
oofc check hello.oof --report     # check only, and print the instrumentation report
```

or, in a project with a `poof.toml`, with [`poof run`](../../poof-reference/book/commands.html). Only the library functions a program actually uses are
compiled into it: a program that never reads its command-line arguments, for example, gets a C `main` without
parameters.

## Static by construction

Hybrid borrow checking lets a program use memory freely and inserts a runtime check wherever the compiler cannot
prove an access safe, reporting every such check. The library holds itself to the strictest standard: **liboof
contains no runtime check at all**. Using it adds no entry to a program's
[instrumentation report](../../language-reference/book/hbc/report.html), so a program whose own code is free of
checks stays free of them.

Concretely, no library function contains

- a memory-safety check of hybrid borrow checking (lifetime, ownership, relocation or access check), a `lock` or an
  `assume`,
- integer arithmetic that could overflow or divide by zero (the library uses the wrapping and saturating
  operators, the functions of [`cix.arith`](cix.md#cixarith) and explicit guards instead),
- an index or a slice the compiler cannot prove in range, or a failed unwrap.

Where an interface could not be proven statically, its shape was changed instead: the caller passes the buffer,
or a function returns a copy rather than a link. A library function may still count a link it creates, but only
when a check in the program's own code needs that count.

The test suite of the compiler checks this: it compiles programs that use every module (`tests/liboof.rs`) with the
full report (`--report=all`) and fails if a report entry or an operation that may panic lies in library code. It
also fails if the library has a warning. The functions that never wait, panic or allocate are declared with the
[capability attributes](../../language-reference/book/items/capabilities.html) `@nowait`, `@nopanic` and
`@noalloc`, which the compiler checks like those of a program, so code with capabilities can call them.

## Platforms

The `sal` root resolves to the *port* of the target. One port exists so far, `posix`, built on the C library. It
supports **Linux** and **macOS** (and in principle other Unix systems with a POSIX C library), and it is selected
automatically for every hosted target; there is no option to choose another one yet. Where Linux and macOS differ
(the location of `errno`, the values of the `O_*` constants, the layouts of `struct stat` and `struct dirent`, the
futex call), the port uses small C helpers that the compiler builds into the programs that need them.

Ports for bare metal, WASI and Windows are planned, as are the modules `std.utf` (Unicode), `std.net`,
`std.thread`, `std.sync`, `std.alloc` and fixed-capacity collections.
