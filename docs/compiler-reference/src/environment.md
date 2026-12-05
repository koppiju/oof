# Environment variables

| Variable | Effect |
|---|---|
| `CC` | the C compiler `oofc build` runs (default `cc`). It is called with `-std=c11 -O1 -pthread`, the generated C file and the runtime `oofrt.c`. *Since 0.0.12*: the two files are compiled at the same time, then linked with a generated unit that holds the stack bounds (the defaults of the runtime where none were computed); GCC 10 or later (recognised by its predefined macros) also gets `-fcallgraph-info=su`, from whose output the build computes the [stack bounds](../../language-reference/book/hbc/stack.html) |
| `OOFC_CFLAGS` | additional flags for the C compiler, separated by whitespace, appended after the default flags (e.g. `OOFC_CFLAGS="-O2 -march=native"`, or `-fsanitize=address,undefined` when testing the runtime) |
| `NO_COLOR` | when set to a non-empty value, `--color=auto` prints no colours |
| `OOFC_DUMP_MIR` | when set, `oofc build` and `oofc check` print the MIR of every function and the chosen object header layouts to standard error (for debugging the compiler) |
| `XDG_CACHE_HOME` | *since 0.0.12 (preview)*: the cache directory of the language server, which writes read-only copies of the library sources there for [navigating into the library](editors.md#navigating-into-the-library) (default `~/.cache`, on macOS `~/Library/Caches`) |
