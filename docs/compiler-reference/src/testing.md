# Testing the compiler

The tests live in `compiler/tests`; `cargo test` in `compiler/` runs all of them except the slow runs below. It
needs a C compiler (`cc`) for the runtime and the end-to-end programs (`tests/programs`, see the `README.md` there
for their directives).

| Command | What it runs |
|---|---|
| `cargo test` | the whole suite (unit tests, end-to-end programs in both modes of hybrid borrow checking, runtime tests, the language server, ...) |
| `cargo test --test programs` | the end-to-end programs only |
| `OOF_INTERPRETER_SKIPPED=update cargo test --test interpreter` | rewrites the list of programs the interpreter skips, after programs changed |
| `OOF_LLVM_SKIPPED=update cargo test --test programs programs_llvm` | rewrites the list of programs the LLVM backend does not compile yet |
| `cargo test --release --test programs -- --ignored tsan` | the routine ThreadSanitizer run (below) |

`OOF_KEEP_TEST_FILES=1` keeps the generated files of a run (C code, executables) under the target directory.

## ThreadSanitizer

*Preview (owner decision 2026-12-21).* The runtime does not check the lock discipline of `sync` storage: the
compiler enforces it statically in every mode (see [No checks for the
lock](../../language-reference/book/concurrency.html)). Data races in the generated code or in the runtime are
found by ThreadSanitizer instead, in two runs:

- `concurrent_programs_are_race_free` (part of `cargo test`): the programs that use `sync` storage or `spawn`, built
  with the default backend and `-fsanitize=thread`, skipped if the compiler cannot build with it;
- `tsan_concurrent_programs_with_clang` (ignored by `cargo test`, run it explicitly with the command above, e.g.
  before a release or after changes to the concurrency parts of the compiler or the runtime): every `//@ run`
  program that starts threads or takes locks — the `concurrency_*` programs and every program that mentions `sync`,
  `spawn`, `context`, `lock`, `thread` or a task — built with the C backend (`--backend=c`) by clang (`OOF_TSAN_CC` names another compiler) with
  `-fsanitize=thread -g`, in both modes of hybrid borrow checking. A run fails on any ThreadSanitizer report
  (`TSAN_OPTIONS=halt_on_error=1`) and on an exit status or panic other than the program's directives expect.

The runtime's own C tests run under ThreadSanitizer as part of `cargo test --test runtime`.

Set `TMPDIR` for long runs if `/tmp` is small: the programs run in scratch directories there.
