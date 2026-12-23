# The instrumentation report

For every function the compiler records each check and each bookkeeping operation it inserted. The collection of
these records is the **instrumentation report** of the program.

The report is **complete**: every runtime operation inserted for memory safety has exactly one entry, and a program
whose report contains no check performs no memory safety check at run time. The report is not required to be
minimal — a more precise analysis proves more and reports less. The sections of this chapter name cases the compiler
is required to prove (for example the ones listed under [Lifetime protection](lifetime.md#when-no-counting-is-needed));
whether code that relies only on these cases is accepted in [static mode](static-mode.md) therefore does not depend
on the compiler version.

Besides the checks, the compiler reports what it cannot prove about the program's behaviour in reports of their
own: the sites that break a [capability](../items/capabilities.md#reports) (`--report=waits`, `--report=panics`,
`--report=allocs`) and, *since 0.2.8, preview*, the loops and recursions that are not proven to end
(`--report=termination`, [termination](../items/capabilities.md#termination-halts-and-diverges)). These are no
runtime checks and are not counted here.

`oofc check --report` and `poof check` print the report. `poof run` and `poof build` print only a summary line and
the checks that are new since the previous build (*since 0.0.22, preview*; see
[Runtime checks after a build](../../../poof-reference/book/commands.html#runtime-checks-after-a-build)).

## Entries

Each entry consists of

| Field | Content |
|---|---|
| identifier | category code and number, e.g. `L0003`; see below |
| kind | *check* (also the check `N` of an [`unreachable`](../expr/control-flow.md#unreachable) the compiler cannot prove, category *reachability*), *check (assumed)* (the check of an [`assume`](assume.md), `S`, listed only with `--report=all`), *check (invariant)* (a check that states an invariant of the program's data, see [below](#invariants-and-gaps), *since 0.0.12*), *test* (a [memory predicate](assume.md#memory-predicates) outside of `assume`), *bookkeeping*, *unsafe* or *blocking* (an operation that may wait for another thread, `K`) |
| category | lifetime, relocation, access, ownership, bounds, isolation, deadlock, stack ([the stack](stack.md), *since 0.0.12, preview*), blocking, condition (an assumed condition), reachability (an `unreachable`, *since 0.0.12, preview*), precondition (the [check of a precondition](../conditions.md#checked-preconditions) at a call, `C`, *since 0.2.10, preview*), or arithmetic (an integer operation that may panic, [below](#arithmetic-checks), *since 0.0.9-preview*) |
| location | the source location of the operation that is instrumented |
| operation | what is being done, e.g. "destroying `head` at the end of the scope" |
| message | the headline as a sentence: what happens and why it needs a runtime operation, e.g. "overwriting `prev.next` destroys the `Node` it holds, and the compiler cannot prove that no link still points into it" (*since 0.0.7*) |
| explanation | complete sentences: what is checked and what happens if the check fails, why it can't be proven (each reason with what the compiler is missing for it), why an old value may not be `none` (*since 0.0.7*) |
| checks | for checks and tests: what is checked at run time, in plain words (*since 0.0.7*) |
| reasons | why the operation is needed here |
| unproven | for checks: what the compiler does not know, so that it could not prove the check (*since 0.0.7*) |
| hints | suggested changes after which the entry may disappear |
| observed by | for bookkeeping: the reported checks, checks of `assume` statements and tests that read it (*since 0.0.7*) |

## Checks and their bookkeeping

*Since 0.0.7 (D133).* A bookkeeping operation exists only so that some check can see what it maintains: a link
count for the lifetime check of the object the link points into, an ownership parent for an ownership check, a view
registration for an access check. The report therefore groups by check. Each remaining check (or test) is shown once,
at its site, with

- a headline that says what happens and why a runtime check is needed ("overwriting `curr.next` destroys the
  `Node` it holds, and the compiler cannot prove that no link still points into it"),
- its explanation in complete sentences: *What is checked* (and what happens if the check fails), *Why it can't be
  proven* (each reason, with what the compiler is missing for it) and, for an optional that is overwritten, *Why the
  old value may not be `none`* ("the compiler knows that `curr.next` is `none` only after a failed `some(..)` test,
  after `none` was assigned to it or its value was moved out, or in a new object built with `none` there (each with
  no later write that may reach it), and none of these is the case here"),
- *How to remove it* (`hints`), and
- every bookkeeping operation it needs as a labelled location of the same message, also when the operation lies in
  another function or file: "counts the link stored in `curr` so that the check in line 27 can see it". A bookkeeping
  operation needed by several checks appears with each of them; when the last of them is proven, it disappears too.

Bookkeeping belongs to the reported operations that read what it maintains at run time: checks, the checks of
`assume` statements and the tests of memory predicates. A check that is not an entry of its own leads to the entry it
is part of: the test `unlinked(a)` in `assume unlinked(a)` is part of the assumption's check `S0001`, so the link counts
the test reads belong to `S0001`. Since the program writes the `assume` (D157), bookkeeping that only such checks read
is hidden with them; `--report=all` lists it under `S0001` ("counts the link returned by `max` so that the `assume` in
line 11 can test `unlinked(a)`"). For example

```oof
&Point max(&Point a, &Point b) {
    if a.x > b.x {a}
    else {b}
}
u8 main() {
    &Point r
    b := Point(24, 45)
    {
        a := Point(23, 45)
        r = max(&a, &b)
        assume unlinked(a)
    }
    u32 new_x = r.x
    0
}
```

has an empty report; with `--report=all` it is reported as one message at the `assume`, with the link count of the argument `&a` in `main` and the two link counts
of the returned links in `max` as its labels ("counts the link `&a` passed to `max` so that ..."). With optimized
instrumentation, a bookkeeping operation that no reported operation reads does not exist: the analysis erases it.
Only `--hbc=full`, which keeps every operation without analysing which check reads it, shows bookkeeping on its own.
The counts are unchanged: the summary still counts every check and every bookkeeping operation once (see
[Summary](#summary)).

Identifiers are numbered from 1 in source order *within the item* that contains the operation, separately for each
category code: `L0001` is the first lifetime-check site of the item, `l0001` its first link-count bookkeeping site. Together with the item's
path (`list::push_front`) they identify the entry; inserting code in other items does not change them.

## Generic code

Generic items are [monomorphized](../types/generics.md#monomorphization): every instantiation the program uses is
a separate item, analysed on its own, with its own report entries. The item path of an instantiation shows its type
arguments:

| Item | Path in the report |
|---|---|
| generic function | `max[i32]`, `slice::max[Version]` (declared in module `std.slice`) |
| function of a generic type | `Stack[*Item]::push`, `Pair[u8, u1]::left` |
| provided trait function, instantiated for a type | `Version::lt` (in the module of the trait: `cmp::Version::lt`) |
| function the language implements | `*Tree::clone`, `i32::cmp` |

Identifiers are numbered within each instantiation, so `L0001` of `List[i32]::pop_front` and `L0001` of
`List[*Name]::pop_front` are different entries at the same source location. Per-instance entries are the price of
precision: the instances are checked separately, so a check can be eliminated in one instance (where, say, the
element type contains no links) and remain in another, and the report says which. The alternative, one entry per
source location, would have to report a check as remaining as soon as any instance keeps it and would hide which
type arguments cause it. Since an instance's identifiers depend only on the generic code and its type arguments,
they are as stable as those of non-generic items: adding a new instantiation elsewhere adds entries but changes
none.

## Checks inside the library

*Since 0.0.9.* A runtime operation inside a function of the library (`std`, `sal`, `cix`) is there because the
program calls that function, so the report lists it where the program's own code causes it: at the outermost calls
from the program's code into the library that reach it (a call, or a destruction whose destructor reaches it). The
entry keeps its identifier and the library function it belongs to (runtime failures name them), and it is listed
under the program's function with the first such call, at that call. The headline names both, the library location
is a secondary location, and every further call that reaches it is labelled:

```text
Advice: runtime check R0001 in `collections::Map[usize, usize]::insert` (called from `fib`): `push` onto
        `this.entries` may relocate its buffer, and the compiler cannot prove that no link or slice points into its
        elements
    ╭─[ main.oof:8:50 ]
  8 │     else { r := fib(n - 1) + fib(n - 2); discard m.insert(n, r); r }
    │                                                  ───────┬──────
    │                                                         ╰──────── relocation check inside `collections::Map[usize, usize]::insert`
    ├─[ main.oof:7:23 ]
  7 │     else if some(r) = m.get(&n) { *r }
    │                       ────┬────
    │                           ╰────── returns a link that may point into the elements (R0001)
    ├─[ <std.collections>:83:9 ]
 83 │         this.entries.push(Entry(key, value))
    │         ──────────────────┬─────────────────
    │                           ╰─────────────────── the relocation check: `push` onto `this.entries` may relocate its buffer
```

A relocation check (`R`) also shows where the links that may point into the elements come from in the program's
code: its own link creations into such elements, and its calls of library functions that return such a link (here
`m.get(&n)`). A link that a library function creates and does not return ends inside the library and is not shown.
Its explanation says why the compiler cannot see that these links are dead at the check (the elements of a growable
array are linked through counted links, and the check is the run-time test of that count), when it fails (only if
such a link is still in use when the array grows: code that does not keep one across the call is fine as written,
at the cost of testing a counter), and how to remove it in the program's terms: if the called library function has a
counterpart that returns a copy (`get_copy` for `get`), the hint names the call to write instead.

The text form lists the library location, the calls and the link sources as lines of the entry, the JSON form as
the fields `inside` (`item`, `location`), `called_at` and `links_from` (each with `item`, `location`, the source
text `code` and the label `what`). Library operations that no call of the program reaches (and bookkeeping, which
is shown with the checks that need it) stay listed in their library function.

## Unsafe contexts

Besides checks and bookkeeping, the report lists every `unsafe` task (an `unsafe` block or call) as an entry of
kind *unsafe* with the code `U`: a place where memory safety is not checked but assumed, because the programmer is
responsible for it (see [Unsafe code and FFI](../unsafe.md)). These entries never cause runtime work. A program whose
report contains neither checks nor *unsafe* entries is memory safe by static proof alone.

Since 0.0.6 the kind is called *unsafe*; before, it was called *assumption*.

## Arithmetic checks

*Since 0.0.9-preview* (D-2026-12-17a). Integer arithmetic is checked: an operation whose result does not fit its type,
or a division by zero, panics. Every such operation in the program's own code that the compiler cannot prove safe is
an entry of kind *check* and category *arithmetic*:

| Code | Operations | Fails if |
|---|---|---|
| `V` | `+`, `-`, `*`, the negation `-x` of a signed integer, `<<`, `>>` | the result does not fit the type (for unsigned `-`: the result would be negative); the shift amount is not below the width |
| `Z` | `/`, `%` | the divisor is 0, or the operation is `MIN / -1` (`MIN % -1`) of a signed type |

The entries carry the same advice as `--report=panics` and the errors of `@nopanic`: the
[missing precondition](#missing-preconditions) where one proves the operation (`d != 0`, `b <= a`, the largest
bound that keeps a sum in range), with its quick fix, else the general ways (a test before the operation, a wider
type, the wrapping or saturating operator). *Since 0.2.2, preview*, `--report=panics` also runs pure functions
for the inputs their preconditions admit and shows an input that panics although it meets them, as a test result
under the site ([test runs of preconditions](../items/capabilities.md#test-runs-of-preconditions)). Operations that cannot panic have no entry: `+%`, `-%`, `*%`, `+|`, `-|`,
the methods `try_add` and friends (which return `none` instead), and every operation whose operands the compiler
bounds by constants, conversions, masks, tests, preconditions or the conditions of variables and
[struct fields](../conditions.md#facts-in-other-checks). The integer operations of the library (`std`) are not
listed; those of [dependencies](../items/modules.md#dependencies) are, like their other checks.

```text
average (score.oof:2)
  Z0001  check           arithmetic      score.oof:2:39
         `points / rounds` divides by a value that may be 0, and the compiler cannot prove that it is not
         What is checked: before dividing, the program checks at run time that the divisor is not 0; otherwise it panics.
         Why it can't be proven: nothing in `average` excludes 0 for the parameter `rounds`: `points / rounds` panics when `rounds` is 0.
         How to remove it: add the precondition `rounds != 0` to the parameter `rounds` of `average` (`u32 rounds: rounds != 0`); ..
```

The summary counts them among the checks, in their own category (`3 checks (2 arithmetic, 1 bounds)`); they are not
among the "runtime operations" of hybrid borrow checking that the summary says were eliminated. A function with
several arithmetic checks lists the further ones one line each after its first one (`Also: V0002 ...`, in the source
excerpts as labels of the first one's excerpt); `--report=all` explains each of them in full, and `--report=json`
always lists them all.

`--no-arith-report` (`arith-report = false` in `poof.toml`) leaves them out of the report and its summary, for
programs that accept their arithmetic checks. `--static=arith` (or `@static(arith)` on an item) makes them [errors](static-mode.md#categories), and so does
`--strict=arith` (`@strict(arith)`), which allows the checks that the program writes with `assume`.
[`@nopanic`](../items/capabilities.md) covers them as before, in the function and everything it calls.

## Deliberate leaks

*Since 0.0.7.* `ignore(p)`, which gives up an [owning raw pointer](../types/indirection.md#owning-raw-pointers)
without freeing its memory, is written in the source like the [explicit operations](#explicit-operations) below,
so it is not an entry of the report.

## Explicit operations

*Since 0.0.7 (D141, D157).* Acquiring and releasing what a `lock` block takes — the reader-writer locks of shared-mutable
storage (`K`) and the views registered on ordinary storage (`a`) — is written by the program, as are the views of a
match arm with in-place bindings, and the check of an [`assume`](assume.md) statement (`S`) with the bookkeeping only
it reads. These operations are therefore not entries of the report and are not counted in its summary (also not in
"N of M runtime operations"); `--report=all` (or `report = "all"` in `poof.toml`) lists and counts them as well.
*Preview.* The bookkeeping among them that remains at run time costs the same as any other, so the summary still
mentions how much of it there is: `0 bookkeeping operations (+5 for explicit operations, see --report=all)` (in the
JSON `summary`: `explicit_bookkeeping`). An
`assume` the compiler proves still gets the warning that asks to remove it. The checks they cause elsewhere
stay reported at their own sites: an access check (`A`) where an access may conflict with a held view, a deadlock
check (`D`) at a `lock` that may wait while another lock is held.

Every diagnostic about a `lock` block — a deadlock error, a move out of a locked place, its deadlock check, the
counting of the link its binding holds — is located at the block's header `lock a as mut x`, never at the whole
block; the views of a match arm are located at its in-place binding.

## Reasons

A reason names a fact the analysis could not establish and why. The report states each in plain words (*since
0.0.7*: as a sentence under *Why it can't be proven*, which adds what the compiler is missing for it; in JSON the
reason under `reasons`, what it means for the proof under `unproven`); the kinds are:

| Reason | Meaning |
|---|---|
| *unknown callee* | a call through a function pointer, to an `extern` function, or to a function whose effects are not known |
| *stored link* | a link is loaded from or stored into a heap object, so its lifetime is not bounded by a scope |
| *path join* | the fact holds on some control-flow paths but not on others; for a check in a tracked region: the named link variables may still point into the checked storage (they are used afterwards: a lifetime check is then a compile error, see below) |
| *loop* | the fact holds in the first iteration of a loop but cannot be shown to hold in later ones |
| *dynamic index* | the accessed element depends on a value computed at run time |
| *parameter* | the fact depends on the arguments passed by the callers |
| *held view* | the function itself holds a view (a `lock` block, a match arm that binds in place, a task it started) that may be on the accessed storage |
| *heap target* | links may point into a heap object that is not part of a tracked [region](lifetime.md#links-into-owned-storage) (it is reached through a parameter whose callers the analysis cannot vouch for, or its region was opened); such links are counted at run time |
| *threads* | the storage may be used by several threads: a task holds a view on it, or it is shared-mutable storage that another thread may lock |
| *metadata use* | another runtime operation (an access or ownership check or its bookkeeping) reads the metadata of the local variable, so it keeps its metadata and the links into it stay counted |
| *maybe some* | an optional is destroyed or overwritten where the compiler cannot show that it is `none` (when it is, nothing is destroyed and no check is needed, D132) |
| *assumed* | the program assumes the condition of an [`assume`](assume.md) statement, which the analysis does not prove |
| *removal* | the destroyed value was removed from a structure that stays alive; it marks the check as an [invariant](#invariants-and-gaps) (*since 0.0.12*) |

An access check (`A`) is worded after what holds the view it guards against, since each needs a different fix: a
`lock` block (access the value through the block's binding), a match arm that binds in place (copy what is needed out
of the binding, or make the access after the arm), a running task (join it first), or the lock of shared-mutable
storage. A view of the running function adds the reason *held view*, and the entry labels where it is held: the
`lock` block's header, the task start, or for a match arm the matched expression and every in-place binding that
points into it. A view of a caller is described by the root types it may be held on, by their names in the source
(`[?Entry]`, `List[u32]`):

```text
Advice: runtime check A0002 in `f`: write to `m.slot` while a view may be held, and the compiler cannot prove that
no match arm binding in place holds a conflicting view of the value
    ╭─[ slot.oof:11:13 ]
    │
 11 │             m.slot = S::B(0)
    │             ────────┬───────
    │                     ╰───────── access check
    │
    ├─[ slot.oof:9:11 ]
    │
  9 │     match &m.slot {
    │           ───┬───
    │              ╰───── matched in place: the arm holds a view of `m.slot` until it ends
 10 │         S::A(e) => {
    │              ┬
    │              ╰── `e` points into `m.slot` while the arm runs
    │
    │ Note 1: What is checked: before the access, the program checks at run time that no match arm binding in place
    │ holds a conflicting view of the value; if one does, it stops with a panic instead of letting a binding point
    │ into a payload that was overwritten or destroyed.
    │
    │ Note 2: Why it can't be proven: a match arm that binds in place is still running, and its binding may point
    │ into the storage accessed here: writing `m.slot` would overwrite or destroy the payload the binding still
    │ points into.
    │
    │ Note 3: How to remove it: copy what you need out of `e` before this access, or make the access after the arm
    │ ends: the arm keeps its view of the matched value while `e` may point into it.
────╯
```

The reason *unused link* of earlier versions is gone since 0.0.6: a link variable that is not used after a check has
ended at its last use (see [How long a link lives](lifetime.md#how-long-a-link-lives)).

## Invariants and gaps

*Since 0.0.12 (D187).* Most remaining checks are gaps of the analysis: the program is safe for a reason the compiler
does not see, and a rewrite (or a better compiler) removes them. Some checks are different: they state an invariant
of the program's data that no reading of the code around the check can establish. The report marks the clear case
of these as kind *check (invariant)* (and counts them in the summary, `2 checks (1 invariant, ..)`): a lifetime
check on an object **removed from a structure that stays alive** and is reached through a link or an owner —
moved out of a field or an element there (`if some(n) = b.next`, `victim := *link`, an overwrite of
`this.items[i]`), or popped from such a growable array (`this.units.pop()`) — that stays only because links stored
in other objects may point to it. Whether such a link is left behind depends on what the
structure contains: "no unit targets a dead unit", "no transfer refers to the closed account". In C this is where a
dangling pointer would be left; the check stops the program instead.

```oof
u0 mut.bury(usize i: i < this.units.len) {
    last := this.units.len - 1
    swap(&mut this.units[i], &mut this.units[last])
    discard this.units.pop()    // L0001, check (invariant): other units may still target the removed one
}
```

Such a check is worth keeping, or making explicit: test `unlinked(..)` of the object first and handle the other case
(`if !unlinked(*this.units[i]) { return false }`), so that the check never fails. The criterion is deliberately
narrow: a check on a removed object with another reason as well (a path join, a parameter, an optional that may not
be `none`), or the removal of a whole group (`dead` blocks collected in a local array and destroyed at the end of
its scope), keeps the kind *check* even where it states an invariant too. A check of kind *check (invariant)* is
still an error in [static mode](static-mode.md).

## Object invariants

*Preview.* A lifetime check that an inferred [object invariant](runtime-checks.md#object-invariants) would have
proven names it under *Why it can't be proven*: for an overwritten slot an invariant that shows the slot empty, for
a destruction one that bounds the links into the destroyed object. If that invariant fell because another one it
rests on fell first, both are named. The text says why the invariant does not hold and where: the write that breaks
it, with its location and function.

For a destruction, an invariant is said to prove the check ("the links into the destroyed object would be known if
this held everywhere") only if the proof, run again with that invariant assumed, bounds every kind of link into the
destroyed objects on every path. Where no invariant would be enough, the text says where the proof fails instead, for
example "the destroyed objects include some that the invariant check cannot name (held in a growable array, ...), and
no invariant bounds the links in `Cache.newest` into those". Where the
proof stops before it gets to the links, an invariant that bounds some of them is only named as one that does not
hold ("one invariant that would bound some of these links does not hold: ..."), without the claim that it would be
enough.

```text
Why it can't be proven: the fields `Node.prev` and `List.tail` can hold links into a `Node`; the slot would be known
to be empty if this held everywhere: the target of List.tail has Node.next == none which rests on: the target of
List.tail is owned by its holder (it does not: the target of the link may not be owned by the object that holds it
at a return of steal_tail; the write at list.oof:102:35 in `steal_tail` breaks it), ...
How to remove it: if the slot is empty here on every path, state it: `assume t.next == none` before this statement
```

Fixing the write named there (here: `steal_tail` hands a node of one list to another) restores the invariant and
removes the check together with every other check that rests on it. Where the slot is known to be empty for another
reason, the hint offers the [`assume`](assume.md) that states it (in the editor as a quick fix, when the statement
starts its line); it is checked at run time, so a wrong `assume` panics instead of corrupting memory.

## Lifetime checks of live link variables

*Since 0.0.6.* A lifetime check that a link variable (or a local value of links) may make fail, while the variable is
used after the check, is a static obligation: with optimized instrumentation the program is rejected with an error
that names the destruction or move, where the link was created and where it is used afterwards, instead of
reporting the check (`--hbc=full` leaves the check to run time). `assume unlinked(..)` before the destruction keeps
it as the runtime check of the assumption. The checks that only links stored in heap objects may make fail stay
runtime checks.

## Refuted checks

A check that fails *whenever it is executed* — a lifetime check while a link definitely still points into the
destroyed storage, a lock or join while a lock is definitely held — is not reported as an entry but rejected with a compile error (with optimized instrumentation;
`--hbc=full` reports nothing as refuted and leaves the failure to run time).

The relocation check of a `push` is never rejected this way: a `push` relocates the elements only when the array is
full, which the compiler does not know, so a `push` while a link points into the elements need not fail. A link into
the elements that is used after the `push` (or `pop`), or after a call that may `push` onto the array it is lent, on every path is rejected nonetheless (D236, *preview*): it would dangle whenever the array grows there (see
[Relocation checks](runtime-checks.md#relocation-checks)). Like the static obligations above, the check stays in the
table but is no entry of a report, since the program does not compile.

Refutation requires that the check can be executed at all. A check is not refuted if it lies on a path that no
execution takes: code reached only when a call fails, where the called function **cannot fail** — it is declared
fallible (`T f(..) !E`) but contains no reachable failure (no `return oof::E`, no `!` propagating the failure of a
call that can fail). This is typical for a `catch` fallback or a `!` on a function whose failures were removed, or
are yet to be written. Such a check stays a runtime check with the reason the analysis would give it otherwise; the
failure path is not used to remove it. Beyond this, the compiler does not decide whether a path is taken at run
time: a check that fails on every execution of a reachable statement is rejected even if a particular run of the
program never executes it, as with any other compile error.

## Output

```text
$ oofc check append.oof --report --diagnostics=plain
Node::append (append.oof:21)
  L0001  check           lifetime        append.oof:27:9
         overwriting `curr.next` destroys the `Node` it holds, and the compiler cannot prove that no link still
           points into it
         What is checked: before the value is destroyed, the program checks at run time that no link still points
           into it; if one does, it stops with a panic instead of leaving a dangling link.
         Why it can't be proven: the field `Node.prev` can hold links into a `Node`, and the compiler does not track
           which object a link points to once it is stored in another object or passed on.
         Why the old value may not be `none`: the compiler knows that `curr.next` is `none` only after a failed
           `some(..)` test, after `none` was assigned to it or its value was moved out, or in a new object built
           with `none` there (each with no later write that may reach it), and none of these is the case here.
         How to remove it: clear the links into the object before it is destroyed (for example, set the `prev`
           fields that point to it to `none`), test that an optional is `none` before overwriting it, or keep the
           linked objects in one destruction group.
         Needs: l0001  append.oof:22:30 counts the link stored in `curr` so that the check in line 27 can see it
         Needs: l0004  append.oof:25:20 counts the link stored in `curr` so that the check in line 27 can see it
         Needs: l0005  append.oof:27:43 counts the link stored in the new `Node` in `curr.next` so that the check in
           line 27 can see it

1 check (1 lifetime), 3 bookkeeping operations, 0 unsafe contexts, in 1 function; 14 of 18 runtime operations
  eliminated statically
```

(Long lines are wrapped here.) A bookkeeping operation is listed under each check that needs it, with its own
identifier and location.

`oofc check file.oof --report` prints the report without producing an executable. `--hbc=full` keeps the full
instrumentation (nothing is eliminated; every operation is reported). Identifiers are those of the full
instrumentation, so they do not change when the analysis proves more.

`--report=json` produces the same information in a machine-readable format, suitable for comparing the reports of
two versions of a program. It keeps one entry per operation, with the fields `id`, `kind` (`"check"`, `"check
(assumed)"`, `"check (invariant)"`, `"test"`, `"bookkeeping"`, `"unsafe"` or `"blocking"`), `category`, `location`, `operation`, `message`
and `explanation` (the sentences shown on the terminal), `checks`, `reasons` and `unproven` (the same as short
phrases), `hints` and `observed_by` (*since 0.0.7*: for bookkeeping, the reported operations that read
it, as `{"item": "Node::append", "check": "L0001"}`, the assumption `S0001` for a test in an `assume`); the
`summary` counts `checks` (the assumed ones and the invariants included), `assumed`, `invariant` (*since 0.0.12*), `bookkeeping`, `unsafe`, `blocking` and `tests`,
besides the numbers of functions and of instrumented, eliminated and disabled operations. *Since 0.0.6* the field
`unsafe` replaces `assumptions`. *Since 0.0.12 (preview)* the `summary` also counts `stack_checks` (the [stack checks](stack.md#stack-checks),
included in `checks`), and the report of `oofc build` has a field `stack` with the [stack bounds](stack.md#bounds):
`entries` (one per entry point, `main` first, each with `entry`, `bytes`, `checked` and `unbounded`, the reason
where there is no bound), `reserve` and `external` (the allowance per call of a C function). *Since 0.0.19* every
build has it (the field `stack_checks_assuming_frames` of 0.0.18 is gone: no build lacks the frame sizes any more).
*Preview (D186):* the field `locks` lists every `lock` block on `sync` storage with
what it costs at run time ([locks that cost nothing](../concurrency.md#locks-that-cost-nothing)): `item`,
`location`, `lowering` (`"none"`: nothing is acquired, `"atomic"`, or `"lock"`) and `targets`, each with `target`
and `lowering`. The text report only counts the blocks, with `--report=all`; the JSON `summary`
then has `locks` too, with the numbers `blocks`, `erased`, `atomic`, `kept`, `targets` and `kept_targets`.

*Preview.* The field `subsumed` lists the [subsumed checks](runtime-checks.md#subsumed-checks), and the `summary`
counts them in `subsumed` (they are among the `eliminated` operations). *Since 0.2.6 (preview)* the field
`solver_proven` lists the [conditions proven by the solver](#proven-by-the-solver), counted in
`summary.solver_proven` (both are left out when there are none).

The compiler also prints a one-line summary of the report after every build. The full report is not shown by
default, so that prototypes with many checks remain usable.

## Hints for bounds checks

*Preview.* The advice of a remaining bounds check (`B`) says what is missing where the compiler can tell — in "Why
it can't be proven" the case that fails, in "How to remove it" the change — so that following the report removes
the check.

### Missing preconditions

Often a check fails to be proven only because a fact about a parameter is missing, a fact that the callers know but
the function does not state. The compiler then names that fact as a **precondition** (D242):

```oof
&Player best([]Player players) {
    mut usize top = 0
    for i in 1..players.len {
        if players[i].score > players[top].score { top = i }
    }
    &players[top]
}
```

```text
Why it can't be proven: `top` is smaller than `players.len` on every path except when `players` is empty: then
`top` is 0.
How to remove it: add the precondition `players.len > 0` to the parameter `players` of `best` (`[]Player players:
players.len > 0`); the callers then show it where they call `best`. Or, if callers may pass an empty `players`,
return an optional (`?&Player`): test `players.len > 0` and return `none` otherwise.
```

The precondition is also a quick fix: the editor offers "add the precondition `players.len > 0`", which writes
`: players.len > 0` after the parameter (or `&& players.len > 0` after a condition it already has), and the JSON
report lists it in the entry's `fixes` (`title`, `location`, `insert`; a fix that replaces source text also has
`replaced`, the number of bytes it replaces). Static-mode errors carry the same fix.

The compiler tries a few forms of conditions over the parameters the function never assigns:

| What the compiler sees | Suggested precondition |
|---|---|
| the index is a parameter | `i < a.len` (`i < N` for an array `[T; N]`; `src < n` for an array the function built with `n` elements; `i < this.n` for a field it knows) |
| the index is below (or at most) a parameter (`for i in 0..n`) | `n <= a.len` (`n < a.len`) |
| a row-major index `row * n + col` with `row, col < n` | `n * n <= grid.len` |
| the index is a constant, or below the length on every path but one (`top` starts at 0) | `a.len > k`, the smallest `k` that works |

A condition is suggested only if the analysis proves the check with it: the compiler assumes the condition at the
start of the function, exactly as it does for a written precondition, and runs the analysis again. So writing the
suggested precondition removes the check (and the weakest condition of its form is the one suggested). The calls
must then show the condition; a call that does not is a compile error that names it.

The same advice is given for integer operations that may panic, which `--report=panics` and `@nopanic` errors list
([capabilities](../items/capabilities.md#reports)): `d != 0` for a divisor (`d > 0` if it is signed), `b <= a` for an
unsigned `a - b`, `a >= 5` for `a - 5`, and for `+`, `*` and shifts the largest bound under which the operation
cannot overflow (`b <= 155` for `a + b` of `u8` with `a: a <= 100`; `s <= 31` for `x << s` of `u32`). Where only
bounds on both operands help, both are named, without a quick fix.

**Shared storage.** No precondition is suggested for an index into an array reached through the binding of a `lock`
block on `sync` storage: the condition would hold where the function is called, but other tasks may change the
length before the block acquires its lock. What removes the check is a test inside the block, where the lock keeps
the length fixed ([hierarchical locks](../concurrency.md#hierarchical-locks)):

```oof
u0 reward(usize i) {
    lock world as w {
        lock w.players as ps {
            lock ps[i].stats as mut s { s.score += 10 }
        }
    }
}
```

```text
Why it can't be proven: the index `i` comes from a parameter and the length from shared data: a precondition
`i < ps.len` would hold only where the function is called, and other tasks may change `ps.len` before the `lock`
block holds it.
How to remove it: test `i < ps.len` inside the `lock` block, around the access: the lock keeps the length fixed
while the block runs (`if i < ps.len { .. }`); a precondition cannot do this.
```

Where the statement of the check starts its line, the quick fix "test `i < ps.len` around the statement" wraps it
in `if i < ps.len { .. }`.

### Other hints

| What the compiler sees | Advice |
|---|---|
| the index is below a local bound that is not the length (`n := 3; for i in 0..n { a[i] }`), and nothing in the loop around the check may change the length | why: "the index is below `n`, which is not known to be at most `a.len`"; how: "iterate with `for i in 0..a.len`, or test `n <= a.len` before the index is used" |
| the same index expression was checked before (`p.nodes[first as usize]` twice) | "bind `first as usize` to a variable once and index with it" |
| the index is read from memory (`p.nodes[p.free]`), returned by a call, a remainder, or a constant | why: "the index `p.free` is read from memory, and nothing compares it with `p.nodes.len`"; how: "test `p.free < p.nodes.len` before indexing, or use `p.nodes.get(p.free)`, which returns `none` instead of panicking" ([`get`](../../../stdlib-reference/book/slice.html)) |
| a loop over the length (`for x in p.nodes`, `for i in 0..a.len`) calls a function that may resize or replace arrays of the array's type reached through links, or writes through a link (*since 0.0.16*) | why: "the loop calls `Log::note`, which may change the length of `p.nodes` .."; how: "keep calls that resize or replace arrays of the type of `p.nodes` out of the loop, or index a slice of `p.nodes` taken before the loop: no call changes the length of a slice" |

Otherwise the advice is the general one ("iterate with `for x in a` or `for i in 0..a.len`, or index with
constants"). A precondition moves the obligation to the callers, which must show it where they call the function
(a call that does not is a compile error that names the condition).

## Subsumed checks

*Preview.* A check the compiler erases because an earlier check [subsumes](runtime-checks.md#subsumed-checks) it
keeps its place in the report: the text report (`--diagnostics=plain`) lists it before the totals as *erased*, with
the check that subsumes it, and the JSON report has it in `subsumed` (`item`, `id`, `location`, `by`,
`by_location`):

```text
erased by subsumption
  A0003  erased          step            particle.oof:5:5: subsumed by the check A0001 at particle.oof:4:5
  A0004  erased          step            particle.oof:5:5: subsumed by the check A0001 at particle.oof:4:5
  A0005  erased          step            particle.oof:5:5: subsumed by the check A0002 at particle.oof:4:5
```

for the function `step` of the example in [Subsumed checks](runtime-checks.md#subsumed-checks), called while a view of
another `Particle` is held.

So every site of the full instrumentation is accounted for: listed with its reasons, listed as subsumed, or proven
and counted among the eliminated operations.

## Proven by the solver

*Since 0.2.6, preview* (D216). A [condition](../conditions.md) that only the [solver](../conditions.md#the-solver)
proved costs nothing at run time either, but its proof relies on z3 rather than on the compiler's own facts. The
same holds for an overflow, division or bounds check the solver removed
([Checks](../conditions.md#the-solver)). The report therefore lists every such condition and check as a class of
its own, after the entries, one line each with the function, where, and what was proven:

```text
proven by the solver (z3)
  tile            area.oof:4:31: the precondition `w * h <= 10000` of `area`
  mid             area.oof:9:5: the bounds check of `a[w.lo + (w.hi - w.lo) / 2]`
```

The summary ends with their numbers (`; 1 condition and 1 check proven by the solver`), the JSON report lists them
in `solver_proven` (`item`, `location`, `condition`, and `kind`: `condition` or `check`) and counts them in
`summary.solver_proven`, the checks among them in `summary.solver_proven_checks`. Conditions are no runtime
operations, so they are not among the instrumented or eliminated ones; a bounds check the solver proved is also
counted among the eliminated operations, like every proven check. With `--solver=none` the list is empty and
the obligations are errors instead.

## Summary

The report ends with a summary of what remains, counted by kind, and of what the analysis eliminated:

```text
2 checks (1 relocation, 1 stack), 0 bookkeeping operations, 0 unsafe contexts, in 1 function; 44 of 46 runtime
  operations eliminated statically
```

The checks are counted by category (`lifetime`, `relocation`, `access`, `ownership`, `bounds`, `stack`, `arithmetic`
(*since 0.0.9-preview*), `precondition` (*since 0.2.10, preview*), ...), and
how many of them are checks of `assume` statements or [invariants](#invariants-and-gaps) follows after a semicolon
(`3 checks (2 lifetime, 1 condition; 1 assumed, 1 invariant)`); blocking operations and tests are added when there
are any. "N of M runtime operations" covers every kind of runtime operation the report lists, stack checks included
(one per function of a recursion; a recursion whose depth is proven bounded eliminates it), so M − N is exactly
the number of remaining checks (except the [arithmetic checks](#arithmetic-checks), which are no runtime operations
of hybrid borrow checking), bookkeeping operations, tests and blocking operations. `--hbc=full` appends
`[full instrumentation]`.

*Preview (0.0.21).* A program that compiles functions of the [runtime written in
oof](../stdlib/index.md#the-runtime-in-oof) gets one more part, e.g. `; the runtime in oof: 7 functions, 2 unsafe
contexts, no checks` (JSON: `runtime_functions`, `runtime_unsafe`). The runtime's `unsafe` contexts are trusted like
the rest of the library and not listed as entries, but counted, so the unchecked code a program contains stays
visible; the runtime never has checks.

The compiler prints the same line, prefixed with `hbc:`, after every build or check on standard error, except when
it prints the text report, which already ends with it (`--report=json` keeps the line: the JSON object has the
numbers in `summary`, with the checks by category in `by_category`).

## Output on the terminal

*(since 0.0.4)* `oofc build` and `oofc check` print errors and warnings, and the report requested with `--report`,
as source excerpts: the message, the file, line and column, the source lines with the locations underlined and
labelled, then the notes, with hints marked as help (in the report, *since 0.0.7*, the explanation of a check ends
with *How to remove it* instead). The report shows one such excerpt per check (*since 0.0.7*,
with the bookkeeping it needs as labelled locations) and per entry without a check (unsafe contexts, leaks, blocking
operations), followed by the totals. The excerpt of a check starts with the check itself; the bookkeeping sites
follow in excerpts below it, each headed by the location of its first site, also in other files:

```text
$ oofc check append.oof --report
Advice: runtime check L0001 in `Node::append`: overwriting `curr.next` destroys the `Node` it holds, and the compiler
        cannot prove that no link still points into it
    ╭─[ append.oof:27:9 ]
    │
 27 │         curr.next = new Node(value, none, curr)
    │         ───────────────────┬───────────────────
    │                            ╰───────────────────── lifetime check
    │
    ├─[ append.oof:22:30 ]
    │
 22 │         mut &mut Node curr = this
    │                              ──┬─
    │                                ╰─── counts the link stored in `curr` so that the check in line 27 can see it (l0001)
    │
 25 │             curr = next
    │                    ──┬─
    │                      ╰─── counts the link stored in `curr` so that the check in line 27 can see it (l0004)
    │
 27 │         curr.next = new Node(value, none, curr)
    │                                           ──┬─
    │                                             ╰─── counts the link stored in the new `Node` in `curr.next` so
    │                                                  that the check in line 27 can see it (l0005)
    │
    │ Note 1: What is checked: before the value is destroyed, the program checks at run time that no link still
    │         points into it; if one does, it stops with a panic instead of leaving a dangling link.
    │
    │ Note 2: Why it can't be proven: the field `Node.prev` can hold links into a `Node`, and the compiler does not
    │         track which object a link points to once it is stored in another object or passed on.
    │
    │ Note 3: Why the old value may not be `none`: the compiler knows that `curr.next` is `none` only after a failed
    │         `some(..)` test, after `none` was assigned to it or its value was moved out, or in a new object built
    │         with `none` there (each with no later write that may reach it), and none of these is the case here.
    │
    │ Note 4: How to remove it: clear the links into the object before it is destroyed (for example, set the `prev`
    │         fields that point to it to `none`), test that an optional is `none` before overwriting it, or keep the
    │         linked objects in one destruction group.
────╯

1 check (1 lifetime), 3 bookkeeping operations, 0 unsafe contexts, in 1 function; 14 of 18 runtime operations
  eliminated statically
```

Two options control the form:

| Option | Effect |
|---|---|
| `--diagnostics=pretty` | source excerpts, as above (the default) |
| `--diagnostics=plain` | one line per location, `file:line:col: error: message`, followed by indented notes; the report as the table shown under [Reasons](#reasons). Stable and easy to parse, for scripts |
| `--color=auto` | colours if the output is a terminal and the environment variable `NO_COLOR` is not set (the default) |
| `--color=always`, `--color=never` | colours always or never |

`--report=json` is not affected by either option. Editors receive the same diagnostics through the
[language server](../../../compiler-reference/book/editors.html), with one note per remaining check at its site; the bookkeeping it needs is attached as related information.
