# Fuzzers

All generate random oof programs and look for programs on which the compiler breaks its guarantees.

| Directory | What it looks for |
|---|---|
| [`soundness`](soundness/README.md) | memory errors: programs with owners, links, moves, tasks and locks, run with the sanitizers of clang (Rust, `cargo run -p oof-fuzz`) |
| [`differential`](differential/README.md) | wrongly removed runtime checks: programs that behave differently with `--hbc=full` (Python, `run.py`) |
| [`floats.py`](floats.py) | floating point operations whose result depends on where it is computed: by the optimizer, the processor, in a vectorized loop or by the interpreter (Python, `floats.py --help`) |
