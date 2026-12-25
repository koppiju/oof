# Testing the compiler

The tests live in `compiler/tests`; `cargo test` in `compiler/` runs all of them except the slow runs below. It
needs a C compiler (`cc`) for the runtime and the end-to-end programs (`tests/programs`, see the `README.md` there
for their directives).

| Command | What it runs |
|---|---|
| `cargo test` | the whole suite (unit tests, end-to-end programs in both modes of hybrid borrow checking, runtime tests, the language server, ...) |
| `cargo test --test programs` | the end-to-end programs only |
| `cargo test --test books` | the examples in the books (below) |
| `OOF_INTERPRETER_SKIPPED=update cargo test --test interpreter` | rewrites the list of programs the interpreter skips, after programs changed |
| `cargo test --release --test programs -- --ignored tsan` | the routine ThreadSanitizer run (below) |

`OOF_KEEP_TEST_FILES=1` keeps the generated files of a run (C code, executables) under the target directory.

## The examples in the books

`tests/books.rs` compiles every `oof` block of the books and runs the programs; a `text` block directly after a
program is the output it must print. A page shows a fragment and hides the declarations around it: lines that start
with `# ` belong to the tested program, but not to the page. Examples that must fail say so in the info string
(`oof,error`, `oof,panic`), and so do blocks that are no programs (`oof,item`). The start of `tests/books.rs`
lists all words. `OOF_BOOK_PAGE=concurrency` tests only the pages whose path contains `concurrency`.

## Testing the static proofs (`--assert-proofs`)

`oofc run --interpret --assert-proofs <file.oof>` is a hidden mode for testing the compiler itself: it checks the
program as usual (and prints its report), then checks it again with the full instrumentation (`--hbc=full`) and runs
that build in the interpreter, testing at run time what the static proofs of the first check claim:

- **every removed check** runs, and if one fails, the proof that removed it was wrong;
- **every proven object invariant** (a parent link points to the holder, a back link mirrors a forward link, no two
  entries of a bucket share a key, ...) is evaluated over a snapshot of the heap at every point where the analysis
  assumes it: when a function whose entry is a sync point is entered and when a call whose return is a sync point
  returns, outside of destructors;
- **the proven facts of functions** (a field of an argument is `none` at the entry, the result has the key that was
  passed, the result lies below a parameter's object, ...) are evaluated at the entries and returns where the
  analysis assumes them.

A claim that does not hold stops the run with `error: wrong static proof: ...` and exit status 123, even if no check
was lost yet: the error names the claim, the function and where it does not hold. The mode prints a note for the
claims it does not evaluate (the facts of loop heads, whose blocks are those of the bodies as the analysis executes
them; the placement of index elements, which would call the program's placement function; the facts about index
contents at returns). Struct values in variables are not part of the snapshot (a variable keeps stale bytes after a
move): an object that only such a value holds counts as held for the claims about objects nothing holds, so the
test may miss a violation there but never reports one that is none. The test costs time in the size of the heap at
every sync point; it skips sync points once its work outgrows a budget proportional to the steps the program
executes, so a large program is tested at its first sync points and then at a part of the rest.

`tests/interpreter.rs` runs the corpus programs about object invariants, ownership and owning indexes
(`object_invariants_*`, `ownership_*`, `owning_index_*`, `lru_*`) in this mode (`programs_keep_their_proofs`), and
with them the wrong proofs the fuzzer found (`fuzz/findings/*_wrong-proof.oof`).

## ThreadSanitizer

*Preview (owner decision 2026-12-21).* The runtime does not check the lock discipline of `sync` storage: the
compiler enforces it statically in every mode (see [No checks for the
lock](../../language-reference/book/concurrency.html)). Data races in the generated code or in the runtime are
found by ThreadSanitizer instead, in two runs:

- `concurrent_programs_are_race_free` (part of `cargo test`): the programs that use `sync` storage or `spawn`, built
  with `-fsanitize=thread`, skipped if the compiler cannot build with it;
- `tsan_concurrent_programs_with_clang` (ignored by `cargo test`, run it explicitly with the command above, e.g.
  before a release or after changes to the concurrency parts of the compiler or the runtime): every `//@ run`
  program that starts threads or takes locks — the `concurrency_*` programs and every program that mentions `sync`,
  `spawn`, `context`, `lock`, `thread` or a task — built and linked by clang (`OOF_TSAN_CC` names another linker) with
  `-fsanitize=thread -g`, in both modes of hybrid borrow checking. A run fails on any ThreadSanitizer report
  (`TSAN_OPTIONS=halt_on_error=1`) and on an exit status or panic other than the program's directives expect.

The runtime's own C tests run under ThreadSanitizer as part of `cargo test --test runtime`.

## AddressSanitizer and UndefinedBehaviorSanitizer

Several tests of `tests/programs.rs` build programs with AddressSanitizer: the leak tests of f-string temporaries
and optional operators, the programs that manage raw memory, and `runtime_edge_cases_are_sanitizer_clean`, which
also adds UndefinedBehaviorSanitizer (`-fno-sanitize-recover=undefined`, so a report stops the run) for the runtime's
edge cases: empty slices, which may have no address, passed to the runtime, and allocations too large for the
memory. The runs other than the leak tests use `ASAN_OPTIONS=allocator_may_return_null=1:detect_leaks=0`: a failed
allocation then returns no block, as without the sanitizer, so that `heap_out_of_memory` sees the failure it tests.

Set `TMPDIR` for long runs if `/tmp` is small: the programs run in scratch directories there.
