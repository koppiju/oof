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
| `--payload-percent P` | percentage of programs with scenarios of links into enum payloads that leave their match arm, and of takes of an optional's value inside a shared arm on it (default 20) |
| `--destructor-percent P` | percentage of programs with destructor scenarios: explicit and error-path destructors, generic wrappers (default 20) |
| `--thread-local-percent P` | percentage of programs with thread-local scenarios: links and slices into the storage of `@tls` globals, held over calls and recursion that grow it (default 20) |
| `--frozen-percent P` | percentage of programs with frozen-storage scenarios: implicit destructors that pop, push, clear, overwrite or swap the elements of an array they reach through a link, also while a destruction walks it (default 10) |
| `--enclosing-percent P` | percentage of programs with enclosing-storage scenarios: implicit destructors that replace an owner or inline struct above the place they are overwritten in, the place itself or a sibling, or change the array they are an element of, through a link to the top of their structure (default 10) |
| `--structure-percent P` | percentage of programs with structure scenarios: random operations on an intrusive doubly linked list and a search tree with parent links (default 20; e.g. 100 for a campaign on them) |
| `--structure-array-percent P` | percentage of the structure scenarios that work on structures with arrays of owners — an n-ary tree, a graph, a bag of mirrored pairs — instead of the lists and the search tree (default 40; `0`: only lists and the search tree, `100`: only the structures with arrays) |
| `--structure-keyed-percent P` | percentage of the structure scenarios that work on keyed structures instead — a scheduler with an observer link that is cleared by task id, a cache with an index of links that are taken out by key, a bucketed cache with a hash index of links (default 15; `100` for a campaign on them) |
| `--structure-bucketed-percent P` | percentage of the keyed structure scenarios that work on the bucketed cache `StBCache` alone; the others work on a random non-empty set of the scheduler, the cache and the bucketed cache (default 40; `100` with `--structure-keyed-percent 100` for a campaign on the bucketed cache) |
| `--structure-unique-percent P` | percentage of the keyed structure scenarios that work on the graph with unique ids `StU` alone (vertices in an array of owners found by id, mirrored out-edges and back edges; checked before `--structure-bucketed-percent`; default 20; `100` with `--structure-keyed-percent 100` for a campaign on it) |
| `--structure-owning-percent P` | percentage of the keyed structure scenarios that work on the owning cache `StOCache` alone (buckets that own the entries, a recency list of links: the shape of the `lru` benchmark; checked after `--structure-unique-percent`; default 30; `100` with `--structure-keyed-percent 100` and `--structure-unique-percent 0` for a campaign on it) |
| `--structure-call-percent P` | percentage of the structure scenarios on lists and trees (search tree, n-ary tree) that also take objects out and put them back across calls: helpers that return a detached node and helpers that re-attach it, nodes held in variables and owner parameters across calls (default 30; `0`: the operations of earlier campaigns only) |
| `--structure-pub-percent P` | percentage of the programs with structure scenarios that declare one or two `pub` functions which nothing calls and which would break an invariant of a structure the program uses (default 10): the program stays legal, but the checks the invariant would have proven must stay |
| `--structure-break-percent P` | probability, in percent, that an operation of a structure scenario breaks an invariant of the structure (default 3; `0`: the structures stay intact, and no check inside them may fail) |
| `--count-percent P` | percentage of programs with counting scenarios: intrusive lists, parent links, local worklists, objects owned by locals (default 30; with `--context-weight 0` the node types of most of them get typed count updates) |
| `--error-percent P` | percentage of programs with error scenarios: chains of fallible functions whose errors are values (text, structs, enums with payloads, union enums, a linear handle, an owner), forwarded, converted, caught and stored as results (default 20; e.g. 100 for a campaign on them) |
| `--extreme-percent P` | percentage of programs with claims about values near the limits of the integer types: sums, differences and products with the smallest and largest values of a type, compared, around a division, another operation that may overflow or an index (default 20; e.g. 100 for a campaign on the arithmetic of the analyses) |
| `--configs C1,C2,..` | compile every program only in these configurations, named as in the reports (e.g. `full/parent,optimized/parent` for quick runs of a modified compiler; default: all sixteen) |
| `--max-per-signature K` | minimize and save at most `K` violations per signature (default 2; `0`: only report) |
| `--reduce-budget N` | candidates tried per minimization (default 600) |
| `--timeout-ms T` | timeout of one run of a compiled program (default 10000) |
| `--work-dir D` | temporary files (default `target/oof-fuzz`) |
| `--findings D` | where findings are saved (default `tools/fuzz/soundness/findings`) |

Subcommands for working with single programs:

```sh
cargo run -p oof-fuzz --release -- gen 1234                  # print the program of seed 1234
cargo run -p oof-fuzz --release -- check ../tools/fuzz/soundness/findings/001_x.oof   # outcomes in all configurations + verdict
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
a violation. Neither is a rejection for a static obligation that only the optimized analysis checks (D104: a
potential deadlock, such as a function that may wait called while a lock is held; D124: a link variable that may link
into storage that is destroyed or moved is used afterwards; D236: a link into the elements of a growable array is used
after a `push` or `pop` on the array), even if the program runs without failing.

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
  is not joined, and the join (directly, or by the helper `fz_join`, which joins the future passed to it: D149 ends
  the context's views and links there); shared-mutable integers (`sync i32` locals, the global `sync i64 fz_shared`)
  and `lock` blocks on them: updates `v += t` and `v = (v + t) % 1000` and reads that copy the value out of the
  block — the shapes that become atomic accesses on a one-word global — and, on the locals, reads that print inside.
  `fz_shared` has a type no other variable has, so that no remaining check on an `i32` keeps its lock. Some programs
  have the shared value `sync FzWorld fz_world` (an array of cells with growable arrays inside) and `lock` blocks
  with inner locks on it (hierarchical locks): writes of one cell or of two cells together, pushes onto the array,
  writes of a field, and reads of a cell under a read lock.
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
- `structures.rs` (items in `structures.oof`; every structure is a part of that file that only the programs
  using it declare): intrusive structures used through their operations (each scenario a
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
  mutable cursor), `first_or` and `ensure_head` (a link to the target of the optional `head`, with a branch on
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
- `structures/owned_arrays.rs` (items in the parts of `structures.oof` on arrays): the structure scenarios on
  structures that own their objects through growable arrays (`--structure-array-percent` of the structure
  scenarios; each works on one to three of the families, and the structs of a family are declared only in the
  programs that use it):
  - an n-ary tree `StKTree` of nodes `StK(i64 id, [*mut StK] kids, ?&mut StK parent)`: `add`, a recursive and an
    iterative `find`, `detach` (clears the parent link, `swap_remove`), `attach`, `reparent`, `remove`, `merge`
    (a `pop` loop that moves the children to another node), walks (`hash`, `size`, `path_of` along the parent
    links), whole arrays of children moved and swapped with the parent links fixed afterwards (`adopt_all`,
    `swap_kids`), an element replaced (`replace_child`), pushed by a helper that only gets a link to the array
    (`push_via`), taken out and pushed again (`cycle_kids`) or popped (`pop_kid`), a subtree moved to the other
    tree (`st_k_move`) or kept in a free array while its tree is destroyed (`st_k_local`), whole trees destroyed
    by an overwrite, in a callee (`st_k_reset`, `st_k_eat`) and at the end of the scope; and a detached subtree in the
    variable `held` across other operations, put back into either tree or dropped;
  - a graph `StG` that owns its vertices `StV(i64 id, [&mut StV] out, [&mut StV] inc, i64 mark)` in `verts`:
    `add_vertex`, `add_edge`, `remove_edge`, `remove_vertex` and `remove_last` (unlink by id with the help of the
    back edges, then `swap_remove` / `pop`), `bfs` with a queue of links, links to vertices in the array `pins`
    of the scenario (taken out before a vertex dies) and in a local array of a function (`st_g_collect`);
  - a bag `StBag([*mut StPair] items)` whose pairs are mirrored with peers outside the bag (`pair.peer` /
    `peer.pair`): `add`, `unpair`, `clear` (unlinks the peers, then pops), `pass` to the other bag, `retarget`,
    `renew` (an element replaced with the peer's link moved over), a bag that lives inside a function
    (`st_bag_scope`), peers replaced after `st_peer_free`.

  Only a random part of the optional operations is used by one scenario — none, a few or most of them, and
  among them the statements `swap(&mut k, &mut k2)`, `swap(&mut bag, &mut bag2)` and the subtree taken out of
  `held` by `replace` instead of a move — so that programs differ in the functions an analysis has to follow. The operations keep "the parent link of a node in `q.kids` is `none` or
  `q`" and "no link from outside points to what is destroyed". Their breakers (with
  `--structure-break-percent`, like those of the lists; most are followed by the destruction of the target of
  the link they leave behind — `remove`, `st_k_reset` or an overwrite of the tree — and then fail the lifetime
  check `L` in the fully instrumented program, unless the search for a node failed or the node with the stale
  link is destroyed together with the target):
  a `detach` that leaves the parent link in place while the subtree lives in `held` (`bk_detach`: fails when
  the old parent or the tree is destroyed first, by the caller, in a callee or at the end of the scope; legal if
  the subtree is dropped or attached first), a child pushed into one node's array with the parent link to
  another node (`bk_reparent`), an array of children moved or swapped without fixing the parent links
  (`bk_take_kids`, `bk_swap_kids`), an element replaced by a node whose parent link points elsewhere
  (`bk_replace_child`), such a node pushed through a link to the array (`bk_push_via`), a subtree in a free
  array with its parent link into the tree that is destroyed (`st_k_bk_local`: always fails if the node is
  found), a properly detached subtree in `held` whose parent link is set to a node of the tree again
  (`st_k_bk_aim`: no array holds the subtree, so the invariant of the arrays still holds — the destruction of
  the target must fail nevertheless); a vertex removed with its incoming or its outgoing edges left in place
  (`bk_remove_vertex`, `bk_remove_source`: fail when the vertex has such an edge), a vertex or the whole graph
  destroyed while `pins` or a local array links to a vertex (`st_g_bk_collect`); a pair destroyed while its peer
  links to it (`bk_drop`, `bk_unpair`, `bk_renew`, a bag overwritten or left by `st_bag_bk_scope` without
  `clear`), a peer replaced while its pair links to it, and — in scenarios with breakers — sometimes no
  cleanup at the end, before a tree, the graph or a bag is consumed by a function (`st_k_eat`, `st_g_eat`,
  `st_bag_eat`) and destroyed there under the links of the variables that stay behind (what lives to the end of
  the scope dies together with them, which is legal).
- `structures/across_calls.rs` (optional parts of `structures.oof`; `--structure-call-percent` of the scenarios
  on lists and trees): objects that are taken out of their structure and put back *across calls*, so that an
  analysis has to know what a callee does while the structure is not in the shape of its invariants.
  - search tree: a subtree is taken out of its slot with the parent link cleared, a function is called — an empty
    one (`hold_nop`), one that reads the detached node (`hold_weigh`), one that writes a scalar field of it
    through a link (`hold_touch`) — and the subtree is put back, by the same function or by a helper that gets
    the slot link and the owner (`hold_put` with `st_t_put_back`); a helper that returns the detached subtree
    and a second one that grafts it in again (`take_sub`, `graft_sub`: in one function as `regraft`, or with
    the subtree in the variable `hsub` of the scenario across other operations, grafted into either tree);
  - lists: a node popped by a helper (`take_front`), held in the variable `hn`, in a function (`roll`) or in
    an owner parameter while the rest of its list is destroyed (`st_l_carry`), read and written through links
    (`st_n_peek`, `st_n_set`), and pushed back by a helper (`put_back`, `put_front`);
  - n-ary tree: `st_k_take_first` / `st_k_take_last` remove a child with `swap_remove` / `pop`, clear its
    parent link and return it, `st_k_adopt` sets the link and pushes (`take_kid`, `adopt_kid`); the child goes
    back into the same node (`recycle`), is held by a function across the destruction of another subtree
    (`st_k_hold`; `st_k_carry` holds it in an owner parameter), or lives in `held` across other operations
    including the destruction of its old parent.

  Their breakers (half of the breakers of such a scenario) keep a link that should have been cleared or set
  while the object is held across the destruction of the link's target: a subtree, child or list node that is
  taken out with its `parent` / `prev` link in place and kept by the caller (`bk_take_sub`, `bk_grab_kid`,
  `bk_take_back`; the scenario then destroys the tree, the old parent or the list most of the time), by the
  function that destroys the tree itself (`bk_hold_wipe`, `bk_grab_wipe`) or through a callee (`bk_hold_call`,
  `st_k_bk_hold`), or passed as an argument to a function that holds it while it calls the function that
  destroys the tree (`st_t_bk_keep`, `st_k_bk_keep`); a helper that hangs the object below another node
  without setting its parent link, followed by the destruction of the old parent (`bk_rehang` with
  `st_t_hang` into the other tree, `bk_move_kid` with `st_k_bk_adopt`); and the whole array of children moved
  into a local variable before the node is destroyed (`bk_kids_local`). Each fails the lifetime check `L`
  identically with full and optimized instrumentation when the node is found and has a parent (a child).
- `structures/keyed.rs` (the last parts of `structures.oof`; `--structure-keyed-percent` of the structure
  scenarios): structures whose links are taken away *by key* before an object is destroyed, which is correct
  only because keys are unique — nothing is proven for them, the checks have to stay.
  - a scheduler `StSched` in the shape of a round-robin task queue: two intrusive FIFO queues `StQ` of tasks
    (`next` owns, `tail` links), the observer link `last` to the task that ran last; `spawn` (unique ids),
    `step`, `wake_all` (a splice), `kill(id)` (looks the task up — one that never ran cannot be `last` —, clears
    `last` if its id is `id`, then removes and destroys the task with that id), schedulers destroyed with tasks
    queued. Breakers: a kill that leaves `last` (`bk_kill_keep`), one that compares `last` with another id
    (`bk_kill_other`), a `step` that sets `last` before the finished task is destroyed (`bk_step_keep`), and a
    second task with the id of the one that ran last (`bk_twin_asleep`: the legal `kill` then looks at the
    twin, which never ran, and destroys the other task under `last`);
  - a cache `StCache` in the shape of an LRU cache: the entries in a recency list (`next` owns, `prev` and
    `tail` link), one link per entry in the array `index`; `put` (update or insert, eviction of the tail),
    `get` (moves to the front), `remove(key)` and `evict` (take the link with the key out of the index, then
    destroy the entry), `clear`. Breakers: an entry destroyed with its link in the index (`bk_forget`,
    `bk_clear_list`) or after the link of another key was taken out (`bk_unindex_other`), and a second entry
    with a key in use at the tail (`bk_twin_tail`: the legal `evict` then takes the other entry's link out);
    `clear` also as a loop that pops every link (`clear_pop`);
  - a bucketed cache `StBCache` in the shape of an LRU cache with a hash index (`structures/keyed/bucketed.rs`):
    the recency list as in `StCache`, one link per entry in `[[&mut StBE]] buckets`, in the bucket
    `bucket_of(key) = key % buckets.len`; the constructor `with_capacity(buckets, capacity)` builds the buckets
    in a local loop (1 to 5 buckets, capacity 2 to 5, keys `0..8`). Here the facts an analysis can prove without
    annotations — every link of the index points to an entry of the cache's own list, lies in the bucket of its
    key, the keys of a bucket are distinct, the number of buckets is fixed after construction, and the results of
    `lookup` / `unindex` — make the destructions in `evict`, `remove`, `clear` and of the cache itself free of
    checks. Operations: `put` (update, or insert with eviction at capacity), `get`, `remove`, `evict`, three
    clears (`clear`: a loop replacing every bucket; `clear_fresh`: a fresh array of buckets of the same length;
    `drain`: a loop popping every link), `rehash(n)` (a new number of buckets, every link placed anew), a loop of
    gets and puts in a helper (`st_bc_churn`), puts and removals through helpers (`st_bc_put`, `st_bc_remove`),
    one or two caches alive at once (`bc`, `bd`; entries never move between them, the caches may be swapped),
    caches destroyed with entries (reassigned, consumed by `st_bcache_eat`, at the end of the scope). Breakers,
    each followed by the legal operations after which it fails where that is needed: a second entry with a key
    in use (`bk_put_twin`, then `evict`), an eviction that keeps the link (`bk_evict_keep`), a link in the wrong
    bucket (`bk_put_misplaced`, then evictions), a clear that forgets bucket 0 (`bk_clear_skip`), a link into
    another cache whose owner then destroys the entry (`bk_cross_index`, or `st_bc_bk_cross` with a local second
    cache), a key changed while indexed (`bk_rekey`, then evictions), the link of another key taken out before
    the destruction (`bk_unindex_wrong`), an entry moved into another cache's list with its link left in the
    first index (`bk_move_entry`, or `st_bc_bk_move` with a local cache that destroys it), and a second link to
    an entry pushed by a helper (`bk_double_index`, then `remove`). When it triggers, each fails the lifetime
    check `L` identically with full and optimized instrumentation;
  - an owning cache `StOCache` in the shape of the `lru` benchmark (`structures/keyed/owning.rs`): the buckets
    own the entries (`[[*mut StOE]] buckets`), the recency list is made of links only, and every entry owns a
    payload. The facts an analysis can prove without annotations — the list links of an entry and the ends of
    the list point into the cache's own buckets, an entry lies in the bucket of its key, the keys of a bucket are
    distinct — make the destructions in `evict` and `remove` free of checks (where the program declares neither
    the payload destructor nor `move_to`). Operations: `put`, `get`, `remove`, `remove_swap` (the owner taken out
    with `swap_remove`), `evict`, `clear`, `move_to` (an entry moves to the front of the other cache), a loop of
    gets and puts (`st_oc_churn`), puts and removals through helpers, one or two caches (`oa`, `ob`; swapped,
    reassigned, returned by `st_oc_make`, consumed by `st_ocache_eat`), a payload destructor with a side effect
    (`st_o_drops`), and outside `--sequential`: a get that locks the shared-mutable counter `ST_O_HITS` while it
    holds a link to the entry (`get_counted`), a cache moved into a task and given back at the join, a cache made
    and destroyed in a task (`st_oc_in_task`). Breakers: an eviction that forgets to unlink (`bk_o_evict_keep`),
    an entry in the wrong bucket (`bk_o_put_misplaced`, then evictions), an unlink that leaves `oldest` behind
    (`bk_o_unlink_keep_end`), an unlink that repairs one neighbour only (`bk_o_unlink_half`), a second entry with
    a key in use (`bk_o_put_twin`, then evictions), an entry moved into the other cache's buckets but left on the
    list (`bk_o_move_keep`, then a clear of the other cache, or `st_oc_bk_move`), an entry taken out with
    `swap_remove` without being unlinked (`bk_o_swap_keep`, also inside a task);
  - in the graph of `owned_arrays.rs`: a second vertex with an id in use and an edge to each of the two
    (`bk_twin`), after which the legal `remove_vertex` unlinks the edge to the wrong one.
- unused `pub` functions (`--structure-pub-percent`; `DECOYS` in `structures.rs`): one or two of `pub_steal`,
  `pub_cut`, `st_pub_share` (lists), `pub_graft`, `pub_aim` (search tree), `pub_loose` (n-ary tree),
  `pub_cut_vertex`, `pub_lose`, `pub_kill`, `pub_forget`, `pub_unlist` (bucketed cache) are declared for the
  structures a program uses. Each would break an invariant (a shared tail, a stale parent link, an object
  destroyed under a link), and nothing calls it: the program behaves as without it, but an analysis must not
  assume that it never runs. These are the only items that are declared without being used.
- `errors.rs`: error scenarios (D228), each a chain of two to four fallible workers `er_wN_J(&mut ErKeep k, i32 x) !E`
  and a runner `er_runN()`, run early by `main`, that calls the last worker for `x` in `0..8`. The error types are
  text (`[char]`), a struct with an owned field (`ErMsg`), an enum with payloads that owns heap objects (`ErP`), a
  C-like enum (`ErA`, carried in the error word), union enums (`ErU = ErA | ErB`, `ErW = ErA | ErP` with a member
  that holds values, `ErX = ErB | ErP` whose members both declare `Code`, raised as `oof::ErP::Code(..)`), an enum
  with `@implicit` constructors from `ErMsg` and `ErA` (`ErC`), a linear handle (`ErH`) and an owner (`*mut ErN`).
  Workers raise (`oof value`, `oof::V(args)`, a conversion by `oof e`), call the previous worker and forward its
  error with `!` (into a union enum or by an `@implicit` constructor), catch it (`catch e { .. }` that uses, moves,
  prints, drops or rethrows it, or raises a new one), or store the outcome (`r := ..`) and then match it, move it,
  pass it to `er_res_*`, widen it (`Result[i32, ErW] w = r`), collect it in an array, return it (`return r`), handle
  it later or drop it unhandled. Further failure points: the generic `er_gen[E]`, lambdas of the type
  `fn i32 (i32) !E`, `Fallible` (`ErTry`) and `FromError` (`er_serveN`, which returns an `ErOut`). Live locals —
  values with printing destructors (`ErD`), heap objects linked from `k` (cleared before most failure points),
  handles closed before the next failure point — are destroyed on the error paths, and some errors are raised while
  `k` links into the object they own or into the value itself (`oof n` after `k.l = some(&*n)`): the error leaves the
  worker like a returned value, so the lifetime checks must catch the link when the caller destroys the error, and
  no payload may leak. A few scenarios (breakers) lose a linear value — a handle alive at a failure point, a linear
  error caught without a binding, a linear stored result dropped — which the compiler must reject.
- `extremes.rs`: claims about values near the limits of the integer types, each a function
  `ex_fN(T a, T b, T c)` of one of the ten integer types (a 64-bit one half of the time) and a runner `ex_runN()`,
  run last by `main`. The function computes up to three values with checked `+`, `-` and `*` from its parameters
  and constants at the limits of `T` (smallest and largest value, their halves and neighbours, powers of two),
  tests comparisons of them and inside the test observes a division or remainder, another operation that may
  overflow, or an index into an array of five elements. The analyses that remove these checks compute with the
  bounds of such values (up to about 2^127 for a product of two `u64` values), and a computation of theirs that
  leaves its range must lose the proof, not make one; four in ten functions compare a product by a constant around
  half of the largest value with a sum or difference of parameters, two results whose bounds lie that far apart.
  The generator evaluates each function for the arguments it passes: up to four calls in which nothing fails, and
  last, in most scenarios, a call in which the observed operation fails if it finds arguments for one (a panic,
  the same one in every configuration: only a wrongly removed check makes a difference). In three of ten functions
  the first parameter is a const parameter (`ex_fN[T a](T b, T c)`) with a value at a limit of `T` or a small one,
  given directly or computed by a generic function (`ex_viaN[T m]` calls `ex_fN[m + 1]`).
- global variables: an immutable `i32 FZ_K` (links to it never dangle), a shared-mutable `sync i64 fz_shared`, and a
  thread-local `@tls mut ?*S fz_slot`, which owns heap storage that no local owns (declared last, so that it is
  destroyed before the globals that the destructor of its value may have links into).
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
