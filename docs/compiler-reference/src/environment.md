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

## Directories

### `XDG_CACHE_HOME`

The directory for caches. If it is not set, this is `~/.cache`, and `~/Library/Caches` on macOS. `oofc` puts its files into
the directory `oof` there: the compiled runtime, the [formatters for debuggers](debugging.md#showing-oof-values), copies of
the library sources for [editors](editors.md#navigating-into-the-library), and the
[dependencies](../../poof-reference/book/dependencies.html#fetching-and-the-cache) that `poof` has fetched.
