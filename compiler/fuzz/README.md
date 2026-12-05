# oof-fuzz — a soundness fuzzer for hybrid borrow checking

`oof-fuzz` generates random, type-correct oof programs that exercise owners, links, moves and runtime checks,
compiles each of them in every compiler configuration with AddressSanitizer and UndefinedBehaviorSanitizer, runs
them, and reports programs on which the compiler's guarantee breaks. Violating programs are minimized automatically
and saved to `findings/`.

## Usage

Run from `compiler/` (the fuzzer is a member of the workspace; a release build is much faster):

```sh
cargo run -p oof-fuzz --release -- --seed 1 --count 2000 --jobs 16
```

| Option | Meaning |
|---|---|
| `--seed S` | seed of the first program; program `i` of the campaign uses seed `S + i` (default 1) |
| `--count N` | number of programs (default 100) |
| `--jobs J` | parallel jobs (default 4); each job runs one program at a time (16 compilations + 16 runs) |
| `--statements N` | approximate maximum number of statements per program (default 36) |
| `--context-weight W` | weight of context blocks among the statements (default 5; e.g. 20 for a campaign on contexts) |
| `--sequential` | no `lock` blocks and no shared-mutable variables among the statements; with `--context-weight 0` the programs are sequential, so that analyses that are off in programs with threads or locks (the object invariants) see every program |
| `--graph-percent P` | percentage of programs with graph and callback scenarios (default 30; e.g. 100 for a campaign on them) |
| `--insert-percent P` | percentage of programs with scenarios of insert functions and constructors (default 30; e.g. 100 for a campaign on them) |
| `--lend-percent P` | percentage of programs with lending scenarios: links lent by match arms and `lock` blocks to helpers (default 20) |
| `--mirror-percent P` | percentage of programs with mirror scenarios: doubly linked lists, parent links, pairs of links (default 30) |
| `--payload-percent P` | percentage of programs with scenarios of links into enum payloads that leave their match arm (default 20) |
| `--destructor-percent P` | percentage of programs with destructor scenarios: explicit and error-path destructors, generic wrappers (default 20) |
| `--thread-local-percent P` | percentage of programs with thread-local scenarios: links and slices into the storage of `@tls` globals, held over calls and recursion that grow it (default 20) |
| `--structure-percent P` | percentage of programs with structure scenarios: random operations on an intrusive doubly linked list and a search tree with parent links (default 20; e.g. 100 for a campaign on them) |
| `--structure-break-percent P` | probability, in percent, that an operation of a structure scenario breaks an invariant of the structure (default 3; `0`: the structures stay intact, and no check inside them may fail) |
| `--count-percent P` | percentage of programs with counting scenarios: intrusive lists, parent links, local worklists, objects owned by locals (default 30; with `--context-weight 0` the node types of most of them get typed count updates) |
| `--configs C1,C2,..` | compile every program only in these configurations, named as in the reports (e.g. `full/parent,optimized/parent` for quick runs of a modified compiler; default: all sixteen) |
| `--max-per-signature K` | minimize and save at most `K` violations per signature (default 2; `0`: only report) |
| `--reduce-budget N` | candidates tried per minimization (default 600) |
| `--timeout-ms T` | timeout of one run of a compiled program (default 10000) |
| `--work-dir D` | temporary files (default `target/oof-fuzz`) |
| `--findings D` | where findings are saved (default `fuzz/findings`) |

Subcommands for working with single programs:

```sh
cargo run -p oof-fuzz --release -- gen 1234                  # print the program of seed 1234
cargo run -p oof-fuzz --release -- check fuzz/findings/001_x.oof   # outcomes in all configurations + verdict
cargo run -p oof-fuzz --release -- reduce some_program.oof   # minimize a violating program and save it
```

At the end of a campaign the fuzzer prints the number of programs, the acceptance rate (programs the compiler
accepts with full instrumentation), how many failed a runtime check, the most frequent rejection reasons (to tune the
generator), every violation signature with the seeds that showed it, and the saved findings.

## Oracle

Every program is compiled in sixteen configurations — `--hbc=full` and `--hbc=optimized`, each with
`--ownership-repr=parent`, with `--ownership-repr=label`, with `--ownership-repr=descent` (the default), with `--ownership-repr=parent --metadata=header` (the
metadata of roots in headers instead of the table of the runtime), with `--ownership-repr=parent
--mirror-tier=off` (no ownership walk along mirrored back links) and with `--no-pins` (no pinned windows), and
`--hbc=optimized --no-count-fusion`, `--hbc=optimized --no-empty-slots`, `--hbc=optimized --no-start-roots` and
`--hbc=optimized --no-object-invariants` — all with `--runtime-asserts` (the count updates that skip the lookup in
the table check that they update the first byte of a live start root; a failed assertion is a panic that no other
configuration shows) and with
`OOFC_CFLAGS="-fsanitize=address,undefined ..."`,
and run with `ASAN_OPTIONS=detect_stack_use_after_return=1:detect_leaks=1` (on macOS without `detect_leaks`: there is
no LeakSanitizer there, so leaks are not found). The compiler itself runs in a child
process (the hidden `compile-worker` subcommand), so crashes and hangs are observed, not suffered.

A program violates the guarantee if

| Kind | Meaning |
|---|---|
| `compiler-crash`, `compiler-hang` | the compiler panics or does not terminate |
| `invalid-c` | the generated C code does not compile |
| `asan-*`, `leak`, `ubsan` | a sanitizer reports an unsafe access, a leak (programs exit normally only when everything was destroyed) or undefined behavior |
| `missed-check` | the optimized program runs on where the fully instrumented one fails a check |
| `mode-divergence` | full and optimized instrumentation differ in stdout, exit status or the failing check |
| `repr-divergence` | the ownership representations differ |
| `metadata-divergence` | the program behaves differently with the metadata of roots in the table and in headers |
| `fusion-divergence` | the optimized program behaves differently with and without count fusion |
| `mirror-divergence` | the program behaves differently with and without the ownership walk along mirrored back links |
| `empty-slots-divergence` | the optimized program behaves differently when every write through a link and every call ends what is known about `none` slots (`--no-empty-slots`) |
| `start-roots-divergence` | the optimized program behaves differently when every heap object with metadata is registered in the table and every counted link is looked up (`--no-start-roots`) |
| `pin-divergence` | the program behaves differently with and without pinned windows (`--no-pins`) |
| `spurious-refutation` | the optimized analysis rejects the program (`check ... always fails`, or an access that conflicts with a running context), but the full instrumentation runs the refuted statement without failing (confirmed by re-running with a marker printed before it; a refuted check that may lie in a `catch` fallback, or after a possible early exit from its block, is not confirmed this way and not reported) |
| `optimized-only-rejection`, `full-only-rejection` | the modes disagree on whether the program is valid for another reason |

The optimized analysis may legitimately reject what the full instrumentation only detects at run time; that is not
a violation. Neither is a rejection for a static obligation that only the optimized analysis checks (D104: a function
that may wait is called while a lock is held; D124: a link variable that may link into storage that is destroyed or
moved is used afterwards), even if the program runs without failing.

Violations are deduplicated by a *signature*: the kind, refined by the failing check (`L`, `R`, `O`, `A`, ...),
the crashing compiler location, the C error, or the configuration of a sanitizer report.

## Generator

`src/generator/` builds programs by construction from a small typed grammar, so that nearly all of them type-check:

- `items.rs`: two or three structs with `i32`, optional owner (`?*mut S`), owner (`*mut S`), inline struct, optional
  link (`?&S`, `?&mut S`, `?&i32`) and buffer (`[i32]`, `[*mut S]`, `[&S]`) fields, destructors that print, an enum
  `A(i32) | B(*mut S) | C | D(&S)` (owners always have mutable targets; the last variant in some programs), an error
  set, and functions and methods with link, owner, optional, buffer-link and struct
  parameters and returned links/owners (calls only go to earlier functions, so nothing recurses).
- `stmt.rs`: declarations, overwrites (which destroy the old value), stores of links into heap objects, arrays of
  links in locals (`a := [&p, &q]`), buffer
  `push`/`pop`/growth loops/element accesses (guarded by `if b.len > K`), loops over the elements of growable arrays
  (consuming `for x in b`, copying, and linking `for &x` / `for &mut x`), calls, `if`/`while`/`for`, blocks,
  `if some(..) =` (by value or as a link), `lock` blocks, `match`, early `return`, `oof::E` failures,
  `break`/`continue`, `discard`, and `assume unlinked(..)` / `assume unviewed(..)` / `assume unlocked` (a runtime
  test in both modes, a fact for the optimized analysis afterwards).
- `expr.rs`: expressions of a required type: literals, reads of places, arithmetic kept below 1000 (no overflow),
  constructors, links `&p`/`&mut p`/sub-slices (half of them into heap storage owned by a variable), `?!`, and calls with `!`, `!!` or `catch`.
- `conditions.rs`: calls of functions with preconditions (D86) after tests (sometimes invalidated before the call),
  `assume`s, and variables with conditions (D148) that are updated; the helpers rely on their preconditions (no
  division or bounds check), so a wrongly proven condition shows up as a `ubsan` or `asan-*` violation.
- `tuples.rs`: tuples (D153) holding values of every generated type, packed and unpacked, with an element moved
  out and replaced or left to the implicit destruction of the tuple; links returned in a tuple (`fz_pair`) and
  written through; tuple patterns in `match`; `for &mut (u, v) in ..` over an array of tuples; and the derived
  `Fmt` (also `{t:#}`) and `Eq` of tuples.
- `indexing.rs`: reads with a variable `usize` index compared with the length of an integer array (a fixed-size
  array literal or an array or slice in scope) and then changed directly, through a link to it, by a function given
  a link to it (`fz_bump`) or by the destructor of a value storing such a link (`FzBump`), before the access: facts
  of the bounds analysis about locals whose address is taken must not survive these changes.
- `exchange.rs`: `replace(&mut place, value)` (the old value lives on in a new local) and `swap(&mut a, &mut b)` of
  owners, optional owners, whole structs, arrays and links; `fz_relinkN(&mut h, link)`, a callee that replaces the
  link in a link variable through a link to the variable.
- `concurrency.rs`: context blocks — with statements, with a value moved in (which must be isolated), or *quiet*
  ones that only compute an integer from what they read — a few statements of the enclosing code while the context
  is not joined, and the join (directly, or by the helper `fz_join`, which joins the promise passed to it: D149 ends
  the context's views and links there); shared-mutable integers (`smu i32` locals, the global `smu i64 fz_shared`)
  and `lock` blocks on them: updates `v += t` and `v = (v + t) % 1000` and reads that copy the value out of the
  block — the shapes that become atomic accesses on a one-word global — and, on the locals, reads that print inside.
  `fz_shared` has a type no other variable has, so that no remaining check on an `i32` keeps its lock.
  **Contexts are deterministic:** the two sides never run at the same time. They hand over through a shared-mutable
  flag (`fz_wait`/`fz_signal`): either the context runs first and the enclosing code continues while its views are
  still held, or the context starts only when the enclosing code has reached the join — and then uses whatever the
  enclosing code wrongly relocated or destroyed. Data races are therefore not what this fuzzer looks for (the test
  suite runs the concurrent programs under ThreadSanitizer); the checks that prevent them are.
- `graphs.rs`: graph and callback scenarios (D155), each a function `fg_runN()` called first by `main`: observers
  `FgS` and subjects `FgT` owned by two different local growable arrays (declared in either order) link to each other
  (`?&mut FgT back`, `[&mut FgS] items`, a union-find `?&mut FgS parent`) through helpers with two link parameters
  (`fg_attach`, `fg_join`, `fg_find` returning a link derived from its parameter); single kills (overwrite, `pop`,
  a subject replaced), sometimes after a sweep that removes every stored link into the victims; and callbacks
  through function pointers in a struct field (`FgH.run`, only harmless ones), in locals reassigned on branches, in
  optionals, fixed-size arrays and parameters (`fg_each`, `fg_walk`), lambdas — some of them relink the subject being
  walked (`fg_cut`) or destroy an element of the array whose element the caller still links to (`fg_renew`,
  `fg_shrink`, `fg_trenew`), next to harmless ones of the same signature. The arrays die at the end of the scope as
  one group, or one of them explicitly first; the subject's destructor may read through its links to observers.
- `inserts.rs`: linked structures built by functions (each scenario a function `fl_runN()` called by `main`, with a
  random stream of its own): rings `FlR` that own their nodes in a growable array and link to them; insert functions
  in both orders — "link first, then move in" (`fl_link_first`, by value `fl_adopt`, into an optional owner
  `fl_spare`) and "move in first, then link" (`fl_move_first`) — and inserts whose node ends elsewhere: destroyed in
  the callee (`fl_maybe`), in the other ring (`fl_cross`), in a global (`fl_stray`), in a ring found through a stored
  link (`fl_found`, and `fl_shift` for owners that already have links to them); constructors returning self-linked
  values (`fl_make`, `fl_make_opt`, `fl_make_boxed`); optional-returning functions with link payloads (`fl_pick`,
  `fl_last`, `fl_newest`), whose results are used across kills and inserts; kills (`pop`, overwrites, a replaced
  ring), with and without a sweep of the links first, and exchanges of owners between the rings.
- `payloads.rs`: links into enum payloads that leave their match arm (each scenario a function `pl_runN()` called by
  `main`, with a random stream of its own): accessors returning links into the inline payload of an enum
  (`pl_val`, `pl_many`, through a wrapper `pl_val2`) or of an optional (`pl_opt`), and into the element storage a
  payload owns (`pl_child`); the links are used inside `if some(..)` or kept in variables, across nothing, writes
  through the link, or breakers (overwrites and clears of the enum, a callee that changes the variant directly,
  through a struct argument or through the element array, `swap`, a move out, a push onto the children). The
  compiler must reject a breaker while a link into the inline payload may still be used; one it accepts must be
  harmless or caught at run time.
- `destructors.rs`: destructor scenarios (each a chain of fallible workers `dt_wN_J(&mut DtKeep k, i32 x) !DtE` and a
  function `dt_runN()`, run first by `main`, that calls the last worker for `x` in `0..8` and reads the link left in
  `k`): linear handles `DtRes` with an error-path destructor (`@implicit(on_error)`) that stores a link into its
  object in the thread-local `dt_seen`, plain handles `DtPlain` with only an explicit destructor, link holders
  (`DtLnk`, linear; `DtA`, affine with an `@implicit` destructor that reads through the link), the generic wrappers
  `DtWrap[T]` (like `BufWriter`: an empty error-path destructor and a `finish` that may fail) and `DtRd[R]`
  (`@linear(R)`, like `BufReader`) over linear and affine values, optionals, tuples and `DtPair`. Workers store links
  into the handles' objects in `k`, fail at random points (`dt_fail(..)!`, `oof`, rethrows from `catch`, a failing
  `finish` or callee), and consume the handles on the success path by `close`, by naming the destructor
  (`r->drop()`, `DtRes::drop(r)`), through function pointers (`dt_pick`) or by unpacking (link holders too, binding,
  ignoring or skipping the link) — so destructors are reached by named calls, by the calls inserted at error exits
  and through pointers.
- `structures.rs` (items in `structures.oof`): intrusive structures used through their operations (each scenario a
  function `st_runN()` called by `main`, with a random stream of its own): a doubly linked list `StL` (owning
  `next`, links `prev` and `tail`; `push_back` in the two-line shape `t.next = new ..; this.tail = t.next`) and a
  search tree `StTree` with parent links, written like the programs of users. Two lists and a tree get a random
  sequence of pushes and pops at both ends, inserts behind and removals of a node found by its value, splices,
  clears, swaps, tree inserts, removals with the successor, rotations through the owner slot, promotions to the
  root and walks along `prev` and `parent`. These operations keep the invariants an analysis may infer and rely
  on (`head` and `tail` are `none` together, the tail has no successor, `prev` and `parent` mirror the owners, no
  link from outside points to a node). With probability `--structure-break-percent` an operation breaks one of
  them instead (`bk_` functions, declared only in the programs that call them: two lists sharing a tail, a stale tail or `prev`,
  a head dropped under its tail, a node removed through the other list, a splice that leaves the old tail behind,
  a child that keeps the parent link to a removed node, a rotation that leaves the parent links behind, a
  redirected parent link, a subtree grafted into another tree): the checks an invariant would have proven must
  then still be there and fail identically in all configurations. Walks along links are bounded, since a broken
  structure may have cycles of links.
  Further operations, each declared only in the programs whose scenarios call it (parts `//? name` of
  `structures.oof`, so that one function an analysis cannot follow does not cost every program its invariants):
  an in-place `reverse` that takes the list apart in a loop and rebuilds it (the done part in a variable, `prev`
  links fixed on the way; `reverse_lazy` leaves the `prev` of the rest behind until its node is moved over), `remove_value` with a trailing cursor (`before` / `cur`), `bump` (a walk with a
  mutable cursor), `first_or` and `ensure` (a link to the target of the optional `head`, with a branch on
  `none`), rotations through a link to the root (`rot_root`), to a field of a node (`rot_child`) and to a variable
  that owns the detached subtree (`rot_detached`), and values of `StS` that hold a link to themselves, to their
  own field or inside an object they own and are moved out of the storage the link points to after the link was
  cleared (`st_self_heap`, `st_self_inner`, `st_self_ret`, `st_self_field` with `clear = true`). Their breakers:
  a `reverse` that stores the wrong chain at the end (`bk_reverse_lose`) or pushes while the list is taken apart
  (`bk_reverse_push`), a cursor removal that leaves the tail behind (`bk_remove_value`), an empty list that
  takes the other list's tail on its `head == none` path (`bk_sneak`), a child hoisted through the owner slot
  with its parent link left behind (`bk_hoist`), a subtree overwritten through the slot while a parent link
  points into it (`bk_overwrite`), and the self-linked values moved with the link in place (`clear = false`).
- `counting.rs`: the structures the counting rules are made for, each scenario a function `ct_runN()` on heap
  objects of types of their own (`Ct*`): intrusive lists `CtL` of nodes `CtN` with the idioms of a doubly linked
  list (push and pop at both ends, append, splice with a cursor, copies of the tail link held across destructions
  with and without the stored link that covers them, a copy held by different variables on different paths,
  new nodes owned by a local across other destructions or moved away and destroyed after all), trees with parent
  links (rotations, adoption, a predicate `ct_empty`, a callee that fills a taken slot again), local worklists of
  links (breadth first by index, depth first by `pop`, held across a destruction, passed to a function), boxes
  whose links are written while slots of other types are known to be `none`, and in an eighth of the programs each
  links to a node that is a local value or lies inside another object (either takes the node type out of the typed
  count updates).
- global variables: an immutable `i32 FZ_K` (links to it never dangle), a shared-mutable `smu i64 fz_shared`, and a
  thread-local `@tls mut ?*S fz_slot`, which owns heap storage that no local owns.
- `scope.rs`: the variables in scope with the static move state the compiler tracks (whole and partial moves, moves
  in loops, merges after branches), and the places reachable from them, so that moved values are not used again.

Dynamic violations — dangling links, relocation of linked buffers, ownership cycles, conflicts with held views — are *not* avoided: the runtime checks have to catch them, identically in all
configurations. Programs are deterministic and print their values (and a checksum `cs`).

## Reducer

`src/reduce.rs` minimizes a violating program line by line (the generator prints one statement per line): it deletes
blocks and lines, replaces blocks by their bodies (or by one branch of an `if`/`else`), and replaces conditions by
`true`/`false` and literals by `0`/`1`, keeping every change for which a violation with the same signature persists
in the configurations that showed it. The hand-overs of contexts (`fz_wait`, `fz_signal` and their definitions) are
never removed, so a reduced program still behaves the same on every run. The result is saved as `findings/NNN_<kind>.oof` with a header comment
describing the violation and the outcomes in all configurations (source locations in the header refer to the program
without the header).
