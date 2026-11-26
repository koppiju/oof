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
| kind | *check*, *check (assumed)* (the check of an [`assume`](assume.md), `S`), *test* (a [memory predicate](assume.md#memory-predicates) outside of `assume`), *bookkeeping*, *unsafe* or *blocking* (an operation that may wait for another thread, `K`) |
| category | lifetime, relocation, access, ownership, bounds, isolation, deadlock, blocking, or condition (an assumed condition) |
| location | the source location of the operation that is instrumented |
| operation | what is being done, e.g. "destroying owner 'head'" |
| reasons | the sources of uncertainty that prevented a proof |
| hints | suggested changes after which the entry may disappear |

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

*Since 0.0.7.* Every `ignore p`, which gives up an [owning raw pointer](../types/indirection.md#owning-raw-pointers)
without freeing its memory, is an entry of kind *leak* with the code `M` (category *memory*). Like unsafe contexts,
leaks cause no runtime work; they are listed so that every place where memory is deliberately not freed can be found.

## Reasons

A reason names a fact the analysis could not establish and why:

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
$ oofc build list.oof --report
list::remove (list.oof:40)
  L0001  check           lifetime        list.oof:52:5
         destroying owner 'node'
         reason:  stored link — 'Node.prev' links may point to this node (created at list.oof:14:20)
         hint:    clear the successor's 'prev' link before destroying the node
  l0002  bookkeeping     lifetime        list.oof:47:9
         stored link 'next.prev' is counted

2 entries (1 check, 1 bookkeeping, 0 unsafe) in 1 function
```

`oofc check file.oof --report` prints the report without producing an executable. `--hbc=full` keeps the full
instrumentation (nothing is eliminated; every operation is reported). Identifiers are those of the full
instrumentation, so they do not change when the analysis proves more.

`--report=json` produces the same information in a machine-readable format, suitable for comparing the reports of
two versions of a program. Each entry has the fields `id`, `kind` (`"check"`, `"check (assumed)"`, `"test"`,
`"bookkeeping"`, `"unsafe"` or `"blocking"`), `category`, `location`, `operation`, `reasons` and `hints`; the
`summary` counts `checks` (the assumed ones included), `assumed`, `bookkeeping`, `unsafe`, `blocking` and `tests`,
besides the numbers of functions and of instrumented, eliminated and disabled operations. *Since 0.0.6* the field
`unsafe` replaces `assumptions`.

The compiler also prints a one-line summary of the report after every build. The full report is not shown by
default, so that prototypes with many checks remain usable.

## Output on the terminal

*(since 0.0.4)* `oofc build` and `oofc check` print errors and warnings, and the report requested with `--report`,
as source excerpts: the message, the file, line and column, the source lines with the locations underlined and
labelled, then the notes, with hints marked as help. The report shows one such excerpt per entry, followed by the
totals:

```text
$ oofc check at.oof --report
Advice: runtime bounds check B0001 remains in `at`: index into `values`
    ╭─[ at.oof:17:33 ]
    │
 17 │ u32 at([]u32 values, usize i) { values[i] }
    │                                 ────┬────
    │                                     ╰────── bounds check
    │
    │ Help: iterate with `for x in a` or `for i in 0..a.len`, or index with constants
    │
    │ Note: reason: dynamic index — the index is computed at run time and not known to be smaller than the length
────╯

1 entry (1 check, 0 bookkeeping, 0 unsafe) in 1 function
```

Two options control the form:

| Option | Effect |
|---|---|
| `--diagnostics=pretty` | source excerpts, as above (the default) |
| `--diagnostics=plain` | one line per location, `file:line:col: error: message`, followed by indented notes; the report as the table shown under [Reasons](#reasons). Stable and easy to parse, for scripts |
| `--color=auto` | colours if the output is a terminal and the environment variable `NO_COLOR` is not set (the default) |
| `--color=always`, `--color=never` | colours always or never |

`--report=json` is not affected by either option. Editors receive the same diagnostics through the
[language server](../../../compiler-reference/book/editors.html), with the remaining runtime operations as notes at their sites.
