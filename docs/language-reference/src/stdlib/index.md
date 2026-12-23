# The library: liboof

> **Preview** (*since 0.0.8*): the layer structure and the path roots are in place; the modules grow version by
> version. Planned parts are marked as such.

The compiler ships with *liboof*, the library every oof program can use without installing anything. It is
embedded in the compiler: an installed `oofc` needs no other files. It is organized into four layers, each named
by a path root of [`use`](../items/modules.md#module-paths):

| Root | Layer | Contents |
|---|---|---|
| `std` | the standard library | portable, safe modules written once for every target: `std.io`, `std.cmp`, `std.fmt`, … |
| `sal` | the system abstraction layer | the minimal interface to the operating system or board (`sal.rt`, `sal.fs`, …), implemented by one *port* per target |
| `rt` | the language runtime | the parts of the runtime written in oof (*preview, 0.0.21*, see [below](#the-runtime-in-oof)); `std` builds on it |
| `cix` | the compiler intrinsics | machine-level operations the compiler lowers directly (bit operations, overflow-aware arithmetic, …) |

A further root, `dep`, names the modules of the package's [dependencies](../items/modules.md#dependencies)
(`use dep.tui`): libraries outside liboof, which `poof` fetches and passes to the compiler.

## Modules

The modules, their items and examples are documented in the
[standard library reference](../../../stdlib-reference/book/introduction.html). In short:

| Modules | Contents | Status |
|---|---|---|
| prelude, `std.cmp`, `std.fmt` | the core traits (`Copy`, `Clone`, `Eq`, `Ord`, `Fmt`), `min`/`max`, formatting | since 0.0.1 |
| `std.io`, `std.fs` (with `std.fs.path`), `std.env`, `std.time`, `std.random`, `std.process` | console, files and paths, arguments and environment, clocks, randomness, other programs | preview, since 0.0.8 |
| `std.str`, `std.string` | the methods of text (`s.trim()`, `parts.join(", ")`) | preview, since 0.0.8 (methods since 0.0.9) |
| `std.term` | terminals: size, raw mode restored on drop, exit, panic and signals, waiting for input with a timeout (D233) | preview (not in a released version yet) |
| `std.net` | IP and socket addresses, TCP, UDP and Unix domain sockets (closed where they are destroyed), name resolution, `PollSet` for event loops | preview (not in a released version yet) |
| `std.hash`, `std.collections` | `Hash`; `Map`, `Set`, `Deque`, `Heap` | preview, since 0.0.8 |
| `std.num`, `std.bits`, `std.math` | the numeric core: [numeric bounds](numeric-bounds.md), checked/wrapping/saturating arithmetic, parsing, bit operations, float functions | preview, since 0.0.8 |
| `std.mem`, `std.slice`, `std.atomic` | copying and filling slices, searching and sorting, atomic integers | preview, since 0.0.8 |
| [`sal.*`](sal.md) | the system abstraction layer: `rt`, `console`, `fs`, `env`, `time`, `random`, `heap`, `process`, `thread`, `sync`; `net` (not in a released version yet) | preview, since 0.0.8 |
| [`cix.*`](cix.md) | compiler intrinsics: bit operations, overflow-aware arithmetic, math, atomics, volatile accesses, hints | preview, since 0.0.8 |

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
| `rt` | `cix`, other `rt` modules, `extern "C"` (its system table `rt.sys`) | `sal`, `std` |
| `sal` | `cix`, `rt`, other `sal` modules, `extern "C"` | `std` |
| `std` | `cix`, `rt`, `sal`, other `std` modules | `extern "C"`, except functions of the language runtime (`oofrt_…`) |
| user code | everything | — |

`std` reaches the operating system only through `sal`, so that it is written and tested once for all targets.
The language runtime that the compiler links into every program is part of the compiler, not of the operating
system, so `std` may call it directly (the formatting machinery of `std.fmt` does).

## The runtime in oof

*Preview, planned for 0.0.21 (D-2026-12-19a).* The language runtime, written in C so far (`oofrt`), moves into oof
module by module, starting with the parts that are pure logic. Its modules form the layer `rt` and are compiled with
every program that needs them, by the program's backend for the program's target, so no runtime is precompiled per
target. Two rules keep the runtime from depending on itself:

- **Always static.** The layer is compiled in `@static(all)` mode, whatever the program asks for: a runtime check,
  bounds check, arithmetic that may panic or stack check left in a runtime function is a compile error. So the
  runtime never calls the runtime's checks, and adds none to a program.
- **Unchecked code is visible.** What the runtime cannot prove it writes in ordinary [`unsafe`](../unsafe.md)
  contexts, as the rest of liboof does; there is no attribute for it, and no other code can mark itself so. Its
  `unsafe` contexts are trusted like the library's, but the summary of the [report](../hbc/report.md) counts them,
  e.g. `…; the runtime in oof: 7 functions, 2 unsafe contexts, no checks`.

**Exported functions.** The code the compiler generates calls the runtime by C symbols (`oofrt_…`), and so does
the C runtime while parts of it remain. A runtime function becomes callable from C with `@export`, which names its
symbol:

```oof
@export("oofrt_text_len")
pub unsafe usize len(#mut u8 text) { .. }
```

An exported function has a C signature (not generic, no receiver, no error, FFI-safe parameters and result), its
symbol starts with `oofrt_`, and a program using its module compiles it even if no oof code calls it, since C may.
Hybrid borrow checking assumes nothing about its arguments: C may pass any. `@export` is allowed only in modules of
`rt`; a program passes function pointers to C instead.

The exported functions form the *runtime library*: compiled once per compiler, C compiler and flags into the cache of
the compiled runtime (`~/.cache/oof/rt`, `OOFC_RT_CACHE`) and linked into every program, so they cost build time
only in the first build (compiling them with each program made the build of a hello world a third slower in a
measurement, 237 ms → 326 ms of CPU time). Its functions are local to its object and never clash with the program's;
a program that uses an `rt` module itself compiles its own copies, whose exports give way to the library's. A module
of `rt` with exports has no globals and no string literals (its constants are functions), since the library takes
nothing from the C parts of a program.

For one release the C runtime keeps its versions of the ported functions as weak definitions: `OOFC_RUNTIME=c`
builds a program with them instead of the library, as the oracle to compare against (the differential tests
compare both versions directly, by their reference names `oofrt_c_…`).

The runtime reaches the C library through its *system table* `rt.sys`: the few functions, constants and struct
layouts it needs, declared in oof types (`f64 strtod(#char text, #mut usize end)`) instead of through C headers.

| Module | Contents | Replaces |
|---|---|---|
| `rt.sys` | the system table | the C headers of the runtime |
| `rt.decimal` | decimal text to `f64`/`f32` (`f64::parse`) | `oofrt_parse_f64`, `oofrt_parse_f32` |
| `rt.text` | text buffers (`.to_str()`, `std.fmt`), exported | `oofrt_text_*` |
| `rt.fmt` | integers, `bool`, `char` and strings in format holes, exported | `oofrt_fmt_*` but floats |

## The extended standard library

*Preview (D233, D237).* `std` stays small: the building blocks every program needs, with an API that changes rarely.
Larger libraries with opinions of their own, such as a terminal user interface, are not shipped with the compiler:
they live in the repository `oof-cc-estd`, one [library](../items/modules.md#dependencies) per directory, and a
project adds the ones it needs as dependencies:

```sh
poof add git@github.com:koppiju/oof-cc-estd.git//tui
```

```oof
use dep.tui
```

| Library | Contents |
|---|---|
| `tui` | terminal user interfaces: a cell buffer drawn with as few writes as possible, widgets, layout, key events |

They may grow and change faster than `std`, at their own versions. (Until D237, they were a fourth layer of liboof,
`estd`; a path `estd.x` is now an error that says how to add the library.)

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
`liboof/sal/ports/<port>/a.oof` the module `sal.a` of the port `<port>`, and `liboof/cix/a.oof` the module `cix.a`.
Below `liboof/sal/`, `api/` holds the SAL interface (`liboof/sal/api/a.oof` is the reference module of `sal.a`, see
[SAL](sal.md#the-interface-and-its-ports)) and every directory of `ports/` is a port.
