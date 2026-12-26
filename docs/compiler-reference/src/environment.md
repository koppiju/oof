# Environment variables

These variables change how `oofc` and `poof` build a program. For example, this builds an optimized program for the
processor of this computer:

```console
$ OOFC_CFLAGS="-O2 -march=native" oofc build main.oof
```

## Building

### `OOFC_CFLAGS`

Additional flags for clang and for linking, separated by spaces. They follow the default flags, so `-O2` replaces the
default `-O1`. `-fsanitize=address,undefined` helps to find mistakes in `unsafe` code.

### `OOFC_CLANG`

The clang to use. The default is `clang`. It compiles the program and the *runtime*, the small C library that every oof
program contains.

### `CC`

The program that links the executable. The default is `cc`.

### `OOFC_C_UNITS`

Into how many parts the generated code is split. Clang compiles the parts at the same time, which makes the build of a
large program faster. By default, C code of more than 200 KB is split into parts of at least 128 KB, at most one for each
processor core, and LLVM IR in the same way at twice these sizes. Nothing is split with `-O2` or higher, and so in a release
build of `poof`, because calls between parts cannot be inlined, which makes the program slower. `1` turns the splitting off.

### `OOFC_RT_CACHE`

Where `oofc` keeps the compiled runtime. Because it is the same for every program, it is compiled only once for each version
of clang and set of flags. The default is the directory `oof/rt` in the user's cache (see [`XDG_CACHE_HOME`](#xdg_cache_home)).
With `off`, the runtime is compiled for every build. The directory can be deleted at any time.

### `OOFC_THREADS`

How many threads the compiler itself uses for its analyses. The default is one per processor core. The result does not
depend on it.

## Messages

### `NO_COLOR`

If this is set to anything but an empty text, the output has no colours, unless `--color=always` is given.

### `OOFC_TIME_PASSES`

Set to any value, it shows how long each step of the compiler takes, like [`--time-passes`](options.md#time-passes).

### `OOFC_PROBE_MS`

How many milliseconds [`--report=panics`](options.md#report) may spend on
[trying functions with different inputs](../../language-reference/book/items/capabilities.html#test-runs-of-preconditions).
The default is 500; 0 turns this off.

### `OOFC_DUMP_MIR`

Set to any value, it prints the intermediate representation of the program (MIR) to standard error. This is meant for work
on the compiler.

### `OOFC_AUDIT_LINKS`

Set to any value, [`oofc run --interpret`](options.md#interpret) audits the link counts of the program while it runs. The
interpreter then counts the links that point into every object by itself, from the values the program stores, and compares
its number with the link count that the program keeps. It stops with `error: wrong link count` when a count is lower than
the number of links, when a link is released that was never counted, or when a link is released whose target was already
freed. The message names the object, its count and, if links are missing in the count, the variables that hold them. Such
a stop is a mistake of the compiler, not of the program: the compiler left a link uncounted. The exit status is 123.

The comparison of the two numbers needs a program in which every link is counted, so it is made only with `--hbc=full`.
Without that option, the compiler leaves out counts that no check reads, and some of them fall below zero. That is no
mistake, so the audit only stops when a check reads a count that was below zero at any time before, or when it finds a
link to a freed object. At the end it prints how many counts fell below zero. This is meant for work on the compiler; the
tests of the compiler run every test program this way.

### `OOFC_FOLLOW`

Set to any value, `oofc run --interpret --assert-proofs`
([Testing the static proofs](testing.md#testing-the-static-proofs---assert-proofs)) also checks how the proofs about linked
structures see the memory of the program. These proofs execute every function with symbols instead of values, and keep a description of
what each variable and field holds. The interpreter compares the description with its real memory before every statement.
It stops with `error: wrong static proof: no state of the check of … agrees with the memory` when no description fits, for
example because it says that two links lead to different objects and they lead to the same one. The message names the
function, the place and the contradictions. Such a stop is a mistake of the compiler. The exit status is 123.

At the end it prints how many statements it has compared, and why it stopped to follow some calls: the proofs give a function
up when it does something they do not model, and the comparison ends there too. A program with several threads is not
followed once a second one runs. This is meant for work on the compiler.

## Directories

### `XDG_CACHE_HOME`

The directory for caches. If it is not set, this is `~/.cache`, and `~/Library/Caches` on macOS. `oofc` puts its files into
the directory `oof` there: the compiled runtime, the [formatters for debuggers](debugging.md#showing-oof-values), copies of
the library sources for [editors](editors.md#navigating-into-the-library), and the
[dependencies](../../poof-reference/book/dependencies.html#fetching-and-the-cache) that `poof` has fetched.
