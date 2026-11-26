# Environment variables

| Variable | Effect |
|---|---|
| `CC` | the C compiler `oofc build` runs (default `cc`). It is called with `-std=c11 -O1 -pthread`, the generated C file and the runtime `oofrt.c` |
| `OOFC_CFLAGS` | additional flags for the C compiler, separated by whitespace, appended after the default flags (e.g. `OOFC_CFLAGS="-O2 -march=native"`, or `-fsanitize=address,undefined` when testing the runtime) |
| `NO_COLOR` | when set to a non-empty value, `--color=auto` prints no colours |
| `OOFC_DUMP_MIR` | when set, `oofc build` and `oofc check` print the MIR of every function and the chosen object header layouts to standard error (for debugging the compiler) |
