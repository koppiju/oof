# The library: liboof

> **Preview** (*since 0.0.8*): the layer structure and the path roots are in place; the modules grow version by
> version. Planned parts are marked as such.

The compiler ships with *liboof*, the library every oof program can use without installing anything. It is
embedded in the compiler: an installed `oofc` needs no other files. It is organized into four layers, each named
by a path root of [`use`](../items/modules.md#module-paths):

| Root | Layer | Contents |
|---|---|---|
| `estd` | the extended standard library (*preview*, D233) | larger, opinionated libraries built on `std` that do not belong into it: `estd.tui`, … |
| `std` | the standard library | portable, safe modules written once for every target: `std.io`, `std.cmp`, `std.fmt`, … |
| `sal` | the system abstraction layer | the minimal interface to the operating system or board (`sal.rt`, `sal.fs`, …), implemented by one *port* per target |
| `cix` | the compiler intrinsics | machine-level operations the compiler lowers directly (bit operations, overflow-aware arithmetic, …) |

A fourth root, `dep`, is reserved for the dependencies of a package (`use dep.json`). Until the build tool `poof`
manages packages, a `dep` path is an error:

```text
error: dependencies are not supported yet
   = note: 'dep.<package>' will name a dependency declared in poof.toml once poof manages packages
```

## Modules

The modules, their items and examples are documented in the
[standard library reference](../../../stdlib-reference/book/introduction.html). In short:

| Modules | Contents | Status |
|---|---|---|
| prelude, `std.cmp`, `std.fmt` | the core traits (`Copy`, `Clone`, `Eq`, `Ord`, `Fmt`), `min`/`max`, formatting | since 0.0.1 |
| `std.io`, `std.fs` (with `std.fs.path`), `std.env`, `std.time`, `std.random`, `std.process` | console, files and paths, arguments and environment, clocks, randomness, other programs | preview, since 0.0.8 |
| `std.str`, `std.string` | the methods of text (`s.trim()`, `parts.join(", ")`) | preview, since 0.0.8 (methods since 0.0.9) |
| `std.term` | terminals: size, raw mode restored on drop, exit, panic and signals, waiting for input with a timeout (D233) | preview (not in a released version yet) |
| `std.net` | IP and socket addresses, linear TCP, UDP and Unix domain sockets, name resolution, `PollSet` for event loops | preview (not in a released version yet) |
| `std.hash`, `std.collections` | `Hash`; `Map`, `Set`, `Deque`, `Heap` | preview, since 0.0.8 |
| `std.num`, `std.bits`, `std.math` | the numeric core: [numeric bounds](numeric-bounds.md), checked/wrapping/saturating arithmetic, parsing, bit operations, float functions | preview, since 0.0.8 |
| `std.mem`, `std.slice`, `std.atomic` | copying and filling slices, searching and sorting, atomic integers | preview, since 0.0.8 |
| [`sal.*`](sal.md) | the system abstraction layer: `rt`, `console`, `fs`, `env`, `time`, `random`, `heap`, `process`, `thread`, `sync`; `net` (not in a released version yet) | preview, since 0.0.8 |
| [`cix.*`](cix.md) | compiler intrinsics: bit operations, overflow-aware arithmetic, math, atomics, volatile accesses, hints | preview, since 0.0.8 |
| `estd.*` | the extended standard library (see [below](#the-extended-standard-library)) | preview (not in a released version yet) |

## Static by construction

The whole library is proven statically: **no function of liboof contains a runtime check**, so it never adds a
check to the [instrumentation report](../hbc/report.md) of a program. Inside, the library may use raw pointers and
`unsafe` code to achieve this; where an API could not be proven, its shape was changed instead (the caller passes
the buffer, a value is returned by copy). A library function may still count a link it creates, but only when a
check *in the program's own code* needs that count, for example when the program keeps a slice returned by
`s.trim()` into one of its heap objects; a program whose own code is static has no runtime operation in the
library at all. Neither does library code panic: it contains no integer arithmetic that could overflow and no
index or slice the compiler cannot prove in range (it uses the [wrapping and saturating
operators](../expr/operators.md#wrapping-and-saturating-arithmetic), `cix.arith` and guards instead). The test suite
checks these properties for programs that use every module.

*Since 0.0.13 (preview)* the functions that never wait, panic or allocate say so with the [capability
attributes](../items/capabilities.md#the-library) `@nowait`, `@nopanic` and `@noalloc` (the helpers of `std.num`,
`std.bits` and `std.math`, `std.atomic`, the clocks of `sal.time`), so that code with capabilities can call them;
the compiler checks these declarations like the program's.

Programs normally import only `std`. `sal` and `cix` are open to user code too, since drivers, allocators and
other low-level code need them.

## Layers

The layers build on each other only downwards. The compiler enforces these rules on the library's own modules:

| Layer | May use | Must not use |
|---|---|---|
| `cix` | other `cix` modules | `sal`, `std`, `extern` blocks |
| `sal` | `cix`, other `sal` modules, `extern "C"` | `std` |
| `std` | `cix`, `sal`, other `std` modules | `estd`, `extern "C"`, except functions of the language runtime (`oofrt_…`) |
| `estd` | `cix`, `std`, other `estd` modules | `sal`, `extern` blocks |
| user code | everything | — |

`std` reaches the operating system only through `sal`, so that it is written and tested once for all targets.
The language runtime that the compiler links into every program is part of the compiler, not of the operating
system, so `std` may call it directly (the formatting machinery of `std.fmt` does). `estd` skips `sal` on purpose:
`std` is its portable base, so an `estd` library never depends on the interface of one port, and whatever it needs
from the system first becomes part of `std` (D233).

## The extended standard library

*Preview (D233).* `std` stays small: the building blocks every program needs, with an API that changes rarely. Larger
libraries with opinions of their own, such as a terminal user interface, live one layer up, in `estd`. They are
shipped with the compiler like `std`, need no installation, and follow the same rules: no runtime checks, no
operations that may panic, a doc comment on every public item, a page in the library reference. The difference is
the contract: an `estd` library may grow and change faster than `std`, and a program that does not `use` it pays
nothing for it.

| Module | Contents | Status |
|---|---|---|
| `estd.tui` | terminal user interfaces: a cell buffer drawn with as few writes as possible, widgets, layout, key events | preview |

## Ports

`sal` resolves to the port of the target. The only port so far is `posix`, for Linux, macOS and the other Unix
systems, built on the C library. It is selected for every hosted target. Ports for bare metal (`none`), WASI and
Windows are planned. Each port is one directory of `liboof/sal/ports/` (`liboof/sal/ports/posix/`), next to the
interface in `liboof/sal/api/`.

## Entry hooks

A program starts like a C program: without features that need preparation, the oof `main` runs right after the C
library's startup, with no setup of its own. A SAL port module that needs preparation marks one function
`@entry_hook` (*since 0.0.8*). It runs before the global variables are initialized and before `main`, but only in
programs that use other code of its module; in all others it is not even compiled. It takes no parameters or the C
`main`'s arguments, `(i32 argc, #mut #mut char argv)`, and returns `u0`:

```text
// liboof/sal/ports/posix/env.oof
@entry_hook
u0 receive_args(i32 argc, #mut #mut char argv) { unsafe sys::oofsal_set_args(argc, argv) }
```

So only a program that uses the command-line arguments gets a C `main(int argc, char **argv)`; every other program
gets `main(void)`. `@entry_hook` is allowed only in `sal` modules, at most once per module, and not on methods or
generic functions.

## Source layout

liboof lives in the directory `liboof/` of the compiler repository: `liboof/std/a/b.oof` is the module `std.a.b`,
`liboof/estd/a.oof` the module `estd.a`, `liboof/sal/ports/<port>/a.oof` the module `sal.a` of the port `<port>`, and
`liboof/cix/a.oof` the module `cix.a`. Below `liboof/sal/`, `api/` holds the SAL interface (`liboof/sal/api/a.oof`
is the reference module of `sal.a`, see [SAL](sal.md#the-interface-and-its-ports)) and every directory of `ports/`
is a port.
