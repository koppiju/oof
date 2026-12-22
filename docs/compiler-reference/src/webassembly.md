# The WebAssembly build

*Since 0.2.8 (preview).* The compiler also builds for WebAssembly (`cargo build --release --target wasm32-wasip1 --bin
oofc`). The website's tour and playground run this build in the browser, through a small WASI implementation in
JavaScript. It checks programs (`oofc check`); it cannot build them, because there is no C compiler in the browser.

## The solver

The [solver tier of the conditions](../../language-reference/book/conditions.html#the-solver) needs z3, and z3 is not
part of the WebAssembly build. The compiler asks its *host*, the program that runs it, to decide each query, through
three functions it imports from the wasm module `oof_host`. All strings are UTF-8 in the compiler's memory, given as
a pointer and a length; `goal` is the name of the Boolean constant that stands for the obligation in the query (an
SMT-LIB 2 script), and `rlimit` is z3's resource limit (`--solver-rlimit`).

| Import | Answer |
|---|---|
| `z3_decide(text, text_len, goal, goal_len, rlimit) -> i32` | `1`: the obligation holds (the query with `(not goal)` is unsatisfiable); `2`: it fails (unsatisfiable with `goal`, satisfiable with `(not goal)`); `3`: unknown |
| `z3_unsat(text, text_len, goal, goal_len, rlimit, assume) -> i32` | `1`: the query is unsatisfiable, assuming nothing (`assume` = 0), `(not goal)` (1) or `goal` (2); `2`: not shown |
| `z3_model(text, text_len, goal, goal_len, rlimit, names, names_len, out, cap) -> i32` | a model of the query with `(not goal)`: the values of the integer constants `names` (separated by newlines), written to `out` (at most `cap` bytes) as decimal numbers separated by newlines; the answer is the number of bytes written plus one |

**`0` always means "no answer"**: the obligation stays unknown, nothing is unsatisfiable, there is no model. A host
without a solver provides the three imports and answers `0`, and the compiler then behaves as with `--solver=none`.
The imports must be provided, though: a WebAssembly module whose imports are missing cannot be instantiated.

The website's host answers with z3 compiled to WebAssembly (single-threaded, with Emscripten), loaded the first time the
compiler asks for it; that run is then repeated with the solver. To give the same verdicts as the native compiler,
the host's z3 must

- be of the version in `compiler/src/passes/07_hbc/conditions/solver/z3-version.txt` (currently 4.16.0), and
- run each query exactly as the native compiler does: a fresh context per query, the same parameters and the same
  calls in the same order, so that z3's resource limit counts the same steps. `z3wrap.c` next to that file does this,
  as a C API for the host.

With both, the verdicts are identical. The resource limit is deterministic and counts the same steps on WebAssembly as
natively: the least limit at which a query is decided is the same in both.

The native compiler links the system's libz3; with the version of `z3-version.txt` it gives the playground's verdicts. The feature `bundled-z3` builds z3 from the crate `z3-src` instead, which currently contains z3 5.4.1: its
verdicts can differ from the playground's for queries close to the resource limit.
