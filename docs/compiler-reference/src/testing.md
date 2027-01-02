# Testing the compiler

This page is for those who work on the compiler. For testing programs written in oof, see [`oofc test`](commands.md#oofc-test).

The tests are in `compiler/tests`. In the directory `compiler`, `cargo test` runs all of them except the slow ones; it needs
clang and a C compiler (`cc`).

```console
$ cd compiler
$ cargo test
```

| Command | What it runs |
|---|---|
| `cargo test` | all tests except the slow ones |
| `cargo test --test programs` | the oof programs in `tests/programs`; the `README.md` there explains how they state what they expect |
| `cargo test --test books` | the examples in the books, see [below](#the-examples-in-the-books) |
| `cargo test --test stdlib_book` | whether the standard library reference shows every item of the library with its signature |
| `OOF_INTERPRETER_SKIPPED=update cargo test --test interpreter` | writes the list of programs that the interpreter skips again |
| `cargo test --release --test programs -- --ignored tsan` | the long run with [ThreadSanitizer](#threadsanitizer) |

With `OOF_KEEP_TEST_FILES=1`, the generated files stay in the target directory. The programs run in directories below
`TMPDIR`; set it if `/tmp` is small.

## The examples in the books

`tests/books.rs` compiles every `oof` block of the books and runs the programs; a `text` block directly after a program
is the output it must print. A page shows a fragment and hides the declarations around it: lines that start with `# `
belong to the tested program, but not to the page. Examples that must fail say so in the info string (`oof,error`,
`oof,panic`), and so do blocks that are no programs (`oof,item`). The start of `src/utils/book_examples.rs` lists all
words. `OOF_BOOK_PAGE=concurrency` tests only the pages whose path contains `concurrency`.

The website shows what the language server says about these examples: hovers, errors and the checks at run time.
`cargo run --release -p book-code -- ../docs language-reference out.json` collects it for a book.

## Testing the static proofs (`--assert-proofs`)

The compiler leaves out a runtime check if it can prove that it never fails. A mistake in such a proof would make programs
unsafe without anyone noticing. This hidden mode of the interpreter finds such mistakes:

```console
$ oofc run --interpret --assert-proofs main.oof
```

The compiler checks the program twice, once as usual and once with all checks (`--hbc=full`). The interpreter runs the second
version and compares it with what the first one claims:

- Every check that was left out is carried out.
- Every *object invariant* is examined, a rule that the compiler found for all objects of a type, such as "a parent link leads
  to the owner".
- Every fact that the compiler assumes when a function is called or returns is examined, such as "this field is `none`".
  This includes facts the compiler draws no conclusion from.

If a claim is wrong, the run stops with `error: wrong static proof: …` and exit code 123, and the message names the claim, the
function and the place.

The mode does not examine everything: facts about loops and about the contents of indexes are left out, which it says in a note.
An object that is held only by a value in a local variable counts as held, so a wrong claim about it can be missed. In large
programs, only a part of the calls is examined, to limit the time.

[`OOFC_FOLLOW`](environment.md#oofc_follow) goes further for the proofs about linked structures: it compares every step
of a proof with the memory, not only its result.

The test `tests/interpreter.rs` runs the programs `object_invariants_*`, `ownership_*`, `owning_index_*` and `lru_*` in this
mode, and the programs with which wrong proofs were found (`tools/fuzz/soundness/findings/*_wrong-proof.oof`).

## Floating point numbers

The optimizer computes operations with constant arguments, the processor and the C library all others. Both must give the same
results, because conditions rely on it. `tools/fuzz/floats.py` compares them, and the interpreter, for random arguments:

```console
$ python3 tools/fuzz/floats.py --oofc compiler/target/release/oofc --values 500
```

It also applies the operations to arrays in loops, where the optimizer uses vector instructions with
`--cflags="-O3 -march=native"`, and compares each element with the operation on its own.

## ThreadSanitizer

The compiler guarantees that programs have no data races, so the runtime does not check it. ThreadSanitizer, a tool of clang and
GCC, tests whether this is true. There are two runs:

- `concurrent_programs_are_race_free` is a part of `cargo test`. It is skipped if the C compiler does not support
  ThreadSanitizer.
- `tsan_concurrent_programs_with_clang` runs every test program that uses threads or locks, with all checks and with the usual
  ones. It takes longer and must be started with the command in the table above, for example after changes to the parts for
  threads. `OOF_TSAN_CC` names another program for linking.

`a_data_race_in_generated_code_is_reported` tests the opposite: a program with a data race in `unsafe` code
(`tests/sanitizers/raw_write_race.oof`) must be reported. If it isn't, ThreadSanitizer doesn't check the code that the
compiler generates, and the runs above say nothing.

The C tests of the runtime also run with ThreadSanitizer: `cargo test --test runtime`.

## AddressSanitizer and UndefinedBehaviorSanitizer

AddressSanitizer finds wrong memory accesses and memory that is never freed. Several tests in `tests/programs.rs` use it: those
about memory leaks, those with `unsafe` code, and `runtime_edge_cases_are_sanitizer_clean`. The last one also uses
UndefinedBehaviorSanitizer and tests special cases such as empty slices and allocations that are too large.
`a_use_after_free_in_generated_code_is_reported` makes sure that AddressSanitizer checks the generated code.
