# difffuzz: differential fuzzing of check elimination

`difffuzz` generates oof programs aimed at the analyses that remove runtime checks, builds each program twice, with
the default analysis and with `--hbc=full`, runs both, and reports every program on which the two builds behave
differently. Run it before landing a change to an analysis that removes checks.

It needs Python 3 (standard library only), a C compiler (`cc`, or `$CC`) and a built `oofc`.

```sh
cd compiler && cargo build --release && cd ..
python3 tools/fuzz/differential/run.py --family all --seeds 1..301 --jobs 4 --oofc compiler/target/release/oofc
```

## Usage

| Option | Meaning |
|---|---|
| `--family F` | a family (see below), or `all` |
| `--shape S` | only scenarios of this shape of the family (repeatable) |
| `--seeds A..B` | the seeds `A` to `B - 1` (default `1..101`); a program depends only on its family, shapes and seed |
| `--jobs N` | programs judged in parallel (default 4) |
| `--oofc PATH` | the compiler under test |
| `--asan` | build both modes with `-fsanitize=address,undefined` (added to `OOFC_CFLAGS`, which is honoured too) |
| `--out DIR` | where the reproducers of findings go (default `difffuzz-findings`) |
| `--work-dir DIR` | temporary files (default: a new directory under `$TMPDIR`) |
| `--reduce` | shrink each reproducer with a line-based reducer (keeps the original as `.orig.oof`) |
| `--run-timeout S` | seconds per run of a built program (default 10) |
| `--check-power` | `--oofc` is a compiler with known holes: report the hit rate (see below) |
| `--reference PATH` | with `--check-power`: count a hit only if this compiler gets the program right |
| `--print SEED` | print the program of the seed and exit |
| `--list` | list the families, their shapes and their power checks |

Each finding is saved as `<family>-<seed>-<verdict>.oof`, with a `.txt` that holds the verdict and the commands that
reproduce it. The exit status is 1 if there was a finding, or if the compiler rejected every program of a family (the
generator no longer fits the language).

## Verdicts

| Verdict | Meaning | Finding |
|---|---|---|
| `agree` | same output, exit status and failure (a check's kind and location, or a panic) in both builds | no |
| `reject` | the compiler rejects the program in the full build, or in the default build for a static reason (a check that always fails, an obligation it cannot prove) | no |
| `mismatch` | the builds behave differently, e.g. the full build fails a check and the default build runs on (`missed check`); or the default build rejects a check as always failing that never fails in the full build | yes |
| `asan` | a sanitizer reports in one of the builds (only with `--asan` or sanitizer flags in `OOFC_CFLAGS`); the detail names the builds | yes |
| `timeout` | exactly one of the builds runs into the timeout | yes |
| `crash` | the compiler panics or does not finish | yes |

## Families

Every family pairs a fact the analyses derive with a route that changes the fact behind the analysis' back, then a
use that relies on the fact: a division, an index, an addition that may overflow, a loop up to an old length, an
access through a held link. Many programs are meant to fail a check; the full build fails it, and the default
build must fail it too. Each module's docstring describes its shapes.

| Family | Shapes | What it aims at |
|---|---|---|
| `shifts` | `held_links`, `condition_copies` | tests and ranges of values reached through links, shifted in place (`b -= 1`) or written through another route; tests copied into `u1` variables |
| `resize` | `reborrowed_holders`, `kept_links`, `hidden_lengths` | arrays grown, shrunk or replaced while a link into them, or their length, is held: reborrowed holders, `get_mut`, links kept by callees, lengths read through links with a hidden target |
| `element_ranges` | `array_flow`, `fixed_slices`, `nested_lengths` | the elements of arrays and slices: constants, views redirected and re-sliced, writes through slices, element links, callees and kept raw addresses; lengths of inner arrays read through a second view |
| `result_ranges` | `call_results`, `known_results`, `poked_results` | the ranges of call results: random small functions, `min`/`max`/`clamp`/`saturating_pow` on edge values, results zeroed through raw pointers |
| `object_invariants` | `box_moves`, `inline_parts`, `linked_overwrite`, `scoped_shells`, `wrapped_holders`, `registry_keys`, `origin_bases` | invariants of whole objects (a list's tail link, registry keys, owner origins) across box moves, refills, inline parts, stale links and reinterpreting casts; needs `--asan` to see most holes |
| `raw_pointers` | `shared_to_write`, `length_word`, `typed_views` | shared links turned into write access by raw-pointer routes (casts, slots, `mem::copy`, the link's bits read with `volatile::read` or `atomic::load`) and foreign code that hands a pointer back writable (`exlib/hand_back.c`); raw pointers of another type |
| `sync` | `local_storage`, `heap_owner`, `read_only_owner`, `field_owner`, `array_owner`, `optional_owner` | shared-mutable storage (a `sync` local, owners `*mut sync T` and `*sync T` in variables, fields, arrays and optionals) ended while links to it may be held: `&sync T` and `&mut sync T` in `sync` globals, heap holders and link arrays, writable links made read-only by a function result, links given to a task; needs `--asan` to see most holes |

A program of `object_invariants` holds a single scenario: the helpers of one scenario write the same types through
links and make the analysis more conservative for the others, which hides holes. A program of `sync` holds a single
scenario too: its type `Cell` and the holders of links to it are declared once.

### Power check

A fuzzer that finds nothing is only useful if it would find the holes it was made for. Each family records the
commits of the `preview` branch that closed holes it finds, and a commit before them (`run.py --list`; a few fixes
are not committed yet and are named by their subjects). Build that commit and run the family against it:

```sh
git worktree add --detach ../oof-buggy <buggy commit>
(cd ../oof-buggy/compiler && cargo build --release)
python3 tools/fuzz/differential/run.py --family shifts --seeds 1..301 --oofc ../oof-buggy/compiler/target/release/oofc \
    --check-power --reference compiler/target/release/oofc
```

With `--reference`, a hit counts only if the current compiler gets the program right (other differences between the
old and the current compiler are listed as `pre-existing`). The exit status is 1 if a family has no hit. Measured
with 300 seeds per family against a compiler of the current tree as the reference:

| Family | Buggy compiler | Hit rate |
|---|---|---|
| `shifts` | `352c6e537` | 14 of 275 run programs (5.1 %) |
| `resize` | `352c6e537` | 2 of 293 (0.7 %); `--shape hidden_lengths` alone: 4 of 100 |
| `element_ranges` | `c18f6f6d9` | 66 of 252 (26 %) |
| `element_ranges` | `b352cb49c` | 10 of 252 (4.0 %) |
| `result_ranges` | the result-range change with its stored-pointer fix reverted | 6 of 214 (2.8 %) |
| `raw_pointers` | `c18f6f6d9` | 108 of 201 (54 %) |
| `raw_pointers` | `b352cb49c` | 34 of 226 (15 %) |
| `object_invariants` | the current tree, with `--asan` | the holes are still open: see below |
| `sync` | parent of the root-types fix, with `--asan` | 39 of 300 (13 %), 6 of them only there (root types) |
| `sync` | parent of the converted-links fix, with `--asan` | 33 of 300 (11 %) |

The holes `reborrowed_holders`, `kept_links` and `registry_keys` were made for were found in reviews of changes
before they landed, so no commit of `preview` has them; those shapes guard against their return. For
`object_invariants`, links into the inline part of a variable that is overwritten whole are still a known hole
(`linked_overwrite` finds it in about 5 % of its programs with `--asan`); its power check is that it finds them.

## What the oracle cannot see

- **The full build is an oracle only for removed checks.** It keeps every runtime check, so a check that the default
  build drops wrongly shows up as a difference. Bugs that both builds share do not: a precondition the compiler
  proves wrongly in every mode, an instrumentation that misses a case in the full build too, wrong code generation.
  Such bugs need the sanitizers (`--asan`), and then only if they corrupt memory.
- **Only observable consequences count.** A wrongly removed check is found only if the program then behaves
  differently: the generators make the unchecked operation observable (a division by zero traps, an index reads
  past a table, an overflow changes the printed sum), but a dropped check whose operation happens to be harmless
  for the chosen values goes unseen.
- **Rejections are not judged.** If the compiler rejects a program it is not run. The default build may reject
  statically what the full build checks at run time; only a rejection as "always fails" of a program that never
  fails is a finding.
- **No races.** The families are sequential, except for the tasks of `sync`, which are joined right after they are
  spawned; races and the concurrency runtime are covered by the Rust fuzzer in `tools/fuzz/soundness` (`oof-fuzz`), which
  also covers the broad space of random programs in sixteen compiler configurations. `difffuzz` is the small and
  fast complement: shapes from reviews of check-elimination rules.
- **Unsafe code is part of the programs.** The raw-pointer and some element-range shapes write through raw
  pointers on purpose. Those writes are legal unsafe code, but the analyses must assume them; a sanitizer report in
  both builds there may be the program's own fault.

## Adding a family

Write a module in `difffuzz/families/` with a docstring that names and describes its shapes, and a `SHAPES` dict
from shape names to functions that add one scenario to a `Builder` (see `builder.py`: items are deduplicated by key,
and all randomness goes through the builder). Register it in `families/__init__.py` with the commit of a compiler
that still has the holes it is meant to find, and check its power. The unit tests
(`python3 -m unittest discover -s tests` in this directory, also run by `cargo test --test difffuzz`) check that
every shape is deterministic and well formed; `cargo test --release --test difffuzz -- --ignored` runs every family
for three seeds against the built compiler.
