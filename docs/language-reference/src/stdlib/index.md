# The library: liboof

Every oof program can use the library that comes with the compiler, *liboof*. Nothing has to be installed for it. A
program imports the modules it needs:

```oof
use std.io
use std.collections::{ Map }

u8 main() {
    Map[[char], u32] ages = [("ada", 36), ("alan", 41)]
    for (name, age) in &ages { io::println(f"{name} is {age}") }
    0
}
```

```text
ada is 36
alan is 41
```

This chapter describes how the library is organized, and the parts of it that belong to the language. The modules with
all their functions are documented in the
[standard library reference](../../../stdlib-reference/book/introduction.html).

The library has four layers. The first name of a [module path](../items/modules.md#module-paths) says which one is
meant:

| Root | Layer | Contents |
|---|---|---|
| `std` | the standard library | safe modules that work the same on every system: `std.io`, `std.fs`, `std.fmt`, … |
| `sal` | the [system abstraction layer](sal.md) | the small interface to the operating system: `sal.fs`, `sal.time`, … |
| `rt` | the language runtime | the parts of the runtime that are written in oof ([below](#the-runtime-in-oof)) |
| `cix` | the [compiler intrinsics](cix.md) | single machine operations, such as counting bits |

Programs normally import only `std`. `sal` and `cix` are open to every program too, since drivers, allocators and other
low-level code need them.

One more root, `dep`, names the modules of [dependencies](../items/modules.md#dependencies): libraries that are not
part of liboof.

## Modules

| Modules | Contents |
|---|---|
| the prelude, `std.cmp`, `std.fmt` | what every module knows without an import: the basic traits (`Copy`, `Clone`, `Eq`, `Ord`, `Fmt`), `min` and `max`; formatting |
| `std.io`, `std.fs`, `std.fs.path` | the console, files and paths |
| `std.env`, `std.process`, `std.time`, `std.random` | arguments and environment, other programs, clocks, random numbers |
| `std.str`, `std.string` | the methods of texts: `s.trim()`, `parts.join(", ")` |
| `std.collections`, `std.hash` | `Map`, `Set`, `Deque`, `Heap`, and hashing |
| `std.num`, `std.bits`, `std.math` | [numeric bounds](numeric-bounds.md), arithmetic with overflow handling, parsing, bit operations, functions for floats |
| `std.slice`, `std.range`, `std.mem` | searching and sorting, ranges as values, copying and filling memory |
| `std.thread`, `std.atomic` | [tasks](../concurrency.md) and executors, atomic integers |
| `std.net` | addresses, TCP, UDP and Unix domain sockets, name resolution, event loops |
| `std.term` | terminals: size, raw mode, waiting for input |
| `std.meta`, `std.test` | [generators](../items/annotations.md) that write code, helpers for tests |

## Static by construction

The library adds no [runtime check](../hbc/runtime-checks.md) to a program. All its functions are proven when they are
compiled, so the [instrumentation report](../hbc/report.md) of a program only lists checks for the program's own code.

A function of the library may *count* a link that it creates, but only if a check in the program's own code needs the
count. An example is a program that stores the slice returned by `s.trim()` in one of its heap objects.

Some functions still panic, where their documentation says so: the
[plain forms](../errors.md#plain-and-try_-forms) of operations that can fail, and everything that allocates, when the
memory is exhausted. Functions that never wait, panic or allocate declare it with the
[capabilities](../items/capabilities.md#the-library) `@nowait`, `@nopanic` and `@noalloc`, so that code with these
capabilities can call them.

## Layers

*The rest of this page is for those who work on the library itself or bring it to a new system.*

A layer may use only the layers below it. The compiler checks this for the modules of the library:

| Layer | May use | Must not use |
|---|---|---|
| `cix` | other `cix` modules | `sal`, `std`, `extern` blocks |
| `rt` | `cix`, other `rt` modules, `extern "C"` (its system table `rt.sys`) | `sal`, `std` |
| `sal` | `cix`, `rt`, other `sal` modules, `extern "C"` | `std` |
| `std` | `cix`, `rt`, `sal`, other `std` modules | `extern "C"`, except functions of the language runtime (`oofrt_…`) |
| programs | everything | — |

So `std` reaches the operating system only through `sal`, and is written and tested once for all systems. The language
runtime, which the compiler links into every program, belongs to the compiler and not to the operating system.
Therefore `std` may call it directly.

## The runtime in oof

The *runtime* is the code that every program needs in the background, for example to format numbers. One part of it is
written in C, another in oof: the modules of the layer `rt`. Two rules hold for them:

- **Always static.** They are compiled in the mode `@static(all)`, whatever the program asks for. A check that remains
  in a runtime function is a compile error. So the runtime never depends on its own checks.
- **Unchecked code is visible.** What cannot be proven is written in ordinary [`unsafe`](../unsafe.md) contexts. The
  summary of the [report](../hbc/report.md) counts them.

| Module | Contents |
|---|---|
| `rt.sys` | the *system table*: the functions and constants of the C library that the runtime needs |
| `rt.decimal` | reading decimal numbers as `f64` and `f32` |
| `rt.text` | the text buffers behind `.to_str()` and `std.fmt` |
| `rt.fmt` | writing integers, `u1`, `char` and texts in f-strings |

**Exported functions.** The code that the compiler generates calls the runtime by C names. The attribute `@export`
gives a function of the runtime such a name:

```oof,item
@export("oofrt_text_len")
pub unsafe usize len(#mut u8 text) { .. }
```

An exported function has a signature that C can call: no type parameters, no receiver, no errors, and only
[C-compatible](../unsafe.md#interfacing-with-c) types. Its name starts with `oofrt_`. A module with exported functions
has no globals and no text literals. `@export` is allowed only in `rt`; a program passes function pointers to C
instead.

The exported functions are compiled once, kept in a cache (`~/.cache/oof/rt`, or the directory in `OOFC_RT_CACHE`) and
linked into every program.

## The extended standard library

`std` stays small and changes rarely. Larger libraries, such as one for user interfaces in the terminal, are not
shipped with the compiler. They live in the repository `oof-cc-estd` and are added to a project as
[dependencies](../items/modules.md#dependencies):

```console
poof add git@github.com:koppiju/oof-cc-estd.git//tui
```

The program then imports the library with `use dep.tui`.

| Library | Contents |
|---|---|
| `tui` | user interfaces in the terminal: widgets, layout, key events, and a screen buffer that writes only what has changed |

## Ports

`sal` is only an interface. A *port* implements it for one kind of system. There is one port, `posix`, for Linux, macOS
and other Unix systems; it uses the C library. See [`sal`](sal.md#the-interface-and-its-ports).

## Entry hooks

Some modules of a port need a preparation before `main` runs. They mark one function with `@entry_hook`:

```oof,item
// liboof/sal/ports/posix/env.oof
@entry_hook
u0 receive_args(i32 argc, #mut #mut char argv) {
    unsafe sys::oofsal_set_args(argc, argv)
}
```

The hook runs before the global variables are initialized, and only in programs that use other code of its module. In
all other programs it is not even compiled. So only a program that reads its command line arguments pays for receiving
them.

A hook has either no parameters or those of the C function `main`, as above, and returns `u0`. `@entry_hook` is allowed
only in `sal`, once per module, and not on methods or generic functions.

## Source layout

liboof lies in the directory `liboof/` of the compiler's repository:

| File | Module |
|---|---|
| `liboof/std/a/b.oof` | `std.a.b` |
| `liboof/cix/a.oof` | `cix.a` |
| `liboof/rt/a.oof` | `rt.a` |
| `liboof/sal/api/a.oof` | the interface of `sal.a` |
| `liboof/sal/ports/posix/a.oof` | `sal.a` in the port `posix` |
