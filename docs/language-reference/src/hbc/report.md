# The instrumentation report

For every function the compiler records each check and each bookkeeping operation it inserted. The collection of
these records is the **instrumentation report** of the program.

The report is **complete**: every runtime operation inserted for memory safety has exactly one entry, and a program
whose report contains no check performs no memory safety check at run time. The report is not required to be
minimal — a more precise analysis proves more and reports less. The sections of this chapter name cases the compiler
is required to prove (for example the ones listed under [Lifetime protection](lifetime.md#when-no-counting-is-needed));
whether code that relies only on these cases is accepted in [static mode](static-mode.md) therefore does not depend
on the compiler version.

## Entries

Each entry consists of

| Field | Content |
|---|---|
| identifier | category code and number, e.g. `L0003`; see below |
| kind | *check*, *check (assumed)* (the check of an [`assume`](assume.md), `S`, listed only with `--report=all`), *test* (a [memory predicate](assume.md#memory-predicates) outside of `assume`), *bookkeeping*, *unsafe* or *blocking* (an operation that may wait for another thread, `K`) |
| category | lifetime, relocation, access, ownership, bounds, isolation, deadlock, blocking, or condition (an assumed condition) |
| location | the source location of the operation that is instrumented |
| operation | what is being done, e.g. "destroying `head` at the end of the scope" |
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

- what it checks (`checks`), why it is needed here (`reasons`) and the concrete fact the compiler is missing
  (`unproven`, e.g. "the compiler cannot show that `curr.next` is `none` here"),
- how to remove it (`hints`), and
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
The counts are unchanged: the summary still counts every check and every bookkeeping operation once, written
`3 checks (with 4 bookkeeping operations)`.

Identifiers are numbered from 1 in source order *within the item* that contains the operation, separately for each
category code: `L0001` is the first lifetime-check site of the item, `l0001` its first link-count bookkeeping site. Together with the item's
path (`list::push_front`) they identify the entry; inserting code in other items does not change them.

## Generic code

Generic items are [monomorphized](../types/generics.md#monomorphization): every instantiation the program uses is
a separate item, analysed on its own, with its own report entries. The item path of an instantiation shows its type
arguments:

| Item | Path in the report |
|---|---|
| generic function | `max[i32]`, `cmp::max[Version]` (declared in module `std.cmp`) |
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

## Unsafe contexts

Besides checks and bookkeeping, the report lists every `unsafe` context (an `unsafe` block or call) as an entry of
kind *unsafe* with the code `U`: a place where memory safety is not checked but assumed, because the programmer is
responsible for it (see [Unsafe code and FFI](../unsafe.md)). These entries never cause runtime work. A program whose
report contains neither checks nor *unsafe* entries is memory safe by static proof alone.

Since 0.0.6 the kind is called *unsafe*; before, it was called *assumption*.

## Deliberate leaks

*Since 0.0.7.* `ignore(p)`, which gives up an [owning raw pointer](../types/indirection.md#owning-raw-pointers)
without freeing its memory, is written in the source like the [explicit operations](#explicit-operations) below,
so it is not an entry of the report.

## Explicit operations

*Since 0.0.7 (D141, D157).* Acquiring and releasing what a `lock` block takes — the reader-writer locks of shared-mutable
storage (`K`) and the views registered on ordinary storage (`a`) — is written by the program, as are the views of a
match arm with in-place bindings, and the check of an [`assume`](assume.md) statement (`S`) with the bookkeeping only
it reads. These operations are therefore not entries of the report and are not counted in its summary (also not in
"N of M runtime operations"); `--report=all` (or `report = "all"` in `poof.toml`) lists and counts them as well. An
`assume` the compiler proves still gets the warning that asks to remove it. The checks they cause elsewhere
stay reported at their own sites: an access check (`A`) where an access may conflict with a held view, a deadlock
check (`D`) at a `lock` that may wait while another lock is held.

Every diagnostic about a `lock` block — a deadlock error, a move out of a locked place, its deadlock check, the
counting of the link its binding holds — is located at the block's header `lock a as mut x`, never at the whole
block; the views of a match arm are located at its in-place binding.

## Reasons

A reason names a fact the analysis could not establish and why. The report states each in plain words (*since
0.0.7*: the reason under `reasons`, what it means for the proof under `unproven`); the kinds are:

| Reason | Meaning |
|---|---|
| *unknown callee* | a call through a function pointer, to an `extern` function, or to a function whose effects are not known |
| *stored link* | a link is loaded from or stored into a heap object, so its lifetime is not bounded by a scope |
| *path join* | the fact holds on some control-flow paths but not on others; for a check in a tracked region: the named link variables may still point into the checked storage (they are used afterwards: a lifetime check is then a compile error, see below) |
| *loop* | the fact holds in the first iteration of a loop but cannot be shown to hold in later ones |
| *dynamic index* | the accessed element depends on a value computed at run time |
| *parameter* | the fact depends on the arguments passed by the callers |
| *heap target* | links may point into a heap object that is not part of a tracked [region](lifetime.md#links-into-owned-storage) (it is reached through a parameter whose callers the analysis cannot vouch for, or its region was opened); such links are counted at run time |
| *threads* | the storage may be used by several threads: a context holds a view on it, or it is shared-mutable storage that another thread may lock |
| *metadata use* | another runtime operation (an access or ownership check or its bookkeeping) reads the metadata of the local variable, so it keeps its header and the links into it stay counted |
| *maybe some* | an optional is destroyed or overwritten where the compiler cannot show that it is `none` (when it is, nothing is destroyed and no check is needed, D132) |
| *assumed* | the program assumes the condition of an [`assume`](assume.md) statement, which the analysis does not prove |

The reason *unused link* of earlier versions is gone since 0.0.6: a link variable that is not used after a check has
ended at its last use (see [How long a link lives](lifetime.md#how-long-a-link-lives)).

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
full, which the compiler does not know, so a `push` while a link points into the elements need not fail.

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
         overwriting `curr.next` destroys its old value
         checks:  that no link still points into the value when it is destroyed
         reason:  links stored in `Node.prev` fields may point into a `Node`
         unproven: the compiler cannot show that `curr.next` is `none` here (it knows that only after a failed
                   `some(..)` test or an assignment of `none` that no later write undoes)
         hint:    clear the links into the object before destroying it (e.g. set `prev` fields to `none`), test that
                  an optional is `none` before overwriting it, or keep the linked objects in one destruction group
         needs:   l0001  append.oof:22:30 counts the link stored in `curr` so that the check in line 27 can see it
         needs:   l0004  append.oof:25:20 counts the link stored in `curr` so that the check in line 27 can see it
         needs:   l0005  append.oof:27:43 counts the link stored in the new `Node` in `curr.next` so that the check in
                         line 27 can see it

1 check (with 3 bookkeeping operations), 0 unsafe in 1 function
```

(Long lines are wrapped here.) A bookkeeping operation is listed under each check that needs it, with its own
identifier and location.

`oofc check file.oof --report` prints the report without producing an executable. `--hbc=full` keeps the full
instrumentation (nothing is eliminated; every operation is reported). Identifiers are those of the full
instrumentation, so they do not change when the analysis proves more.

`--report=json` produces the same information in a machine-readable format, suitable for comparing the reports of
two versions of a program. It keeps one entry per operation, with the fields `id`, `kind` (`"check"`, `"check
(assumed)"`, `"test"`, `"bookkeeping"`, `"unsafe"` or `"blocking"`), `category`, `location`, `operation`, `checks`,
`reasons`, `unproven`, `hints` and `observed_by` (*since 0.0.7*: for bookkeeping, the reported operations that read
it, as `{"item": "Node::append", "check": "L0001"}`, the assumption `S0001` for a test in an `assume`); the
`summary` counts `checks` (the assumed ones included), `assumed`, `bookkeeping`, `unsafe`, `blocking` and `tests`,
besides the numbers of functions and of instrumented, eliminated and disabled operations. *Since 0.0.6* the field
`unsafe` replaces `assumptions`.

The compiler also prints a one-line summary of the report after every build. The full report is not shown by
default, so that prototypes with many checks remain usable.

## Output on the terminal

*(since 0.0.4)* `oofc build` and `oofc check` print errors and warnings, and the report requested with `--report`,
as source excerpts: the message, the file, line and column, the source lines with the locations underlined and
labelled, then the notes, with hints marked as help. The report shows one such excerpt per check (*since 0.0.7*,
with the bookkeeping it needs as labelled locations) and per entry without a check (unsafe contexts, leaks, blocking
operations), followed by the totals. The excerpt of a check starts with the check itself; the bookkeeping sites
follow in excerpts below it, each headed by the location of its first site, also in other files:

```text
$ oofc check append.oof --report
Advice: runtime lifetime check L0001 remains in `Node::append`: overwriting `curr.next` destroys its old value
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
    │ Help: clear the links into the object before destroying it (e.g. set `prev` fields to `none`), test that an
    │       optional is `none` before overwriting it, or keep the linked objects in one destruction group
    │
    │ Note 1: checks: that no link still points into the value when it is destroyed
    │
    │ Note 2: needed because: links stored in `Node.prev` fields may point into a `Node`
    │
    │ Note 3: not proven: the compiler cannot show that `curr.next` is `none` here (it knows that only after a failed
    │         `some(..)` test or an assignment of `none` that no later write undoes)
────╯

1 check (with 3 bookkeeping operations), 0 unsafe in 1 function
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
