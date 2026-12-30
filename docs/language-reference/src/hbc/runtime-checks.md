# Runtime checks

Where the compiler cannot prove that an operation is safe, the program checks it when it runs. This page lists all
these checks, what they cost, and when the compiler removes them. To find out which checks *your* program has, read its
[instrumentation report](report.md); this page explains the letters used there.

The compiler inserts two kinds of operations:

- A **check** may fail. The program then [panics](#failure) before the unsafe operation happens.
- **Bookkeeping** cannot fail. It keeps the data that checks look at, for example the number of links to an object.

```oof,report
pub i64 pick([]i64 values, usize i) {
    values[i]                    // is `i` smaller than the length?
}
```

```text
B0001  check           bounds          main.oof:2:5
index into `values`, and the compiler cannot prove that the index is smaller than the length
```

Each check has a name: a letter for its kind and a number, here `B0001`. Capital letters stand for checks, small letters
for bookkeeping.

## Checks

| Code | Check | Inserted before | Fails if |
|---|---|---|---|
| `L` | lifetime | destruction of a storage root (scope exit, overwrite, group destruction); a move out of a place that links may reach through the root ([moves out of linked places](../ownership/copy-move.md#moves-out-of-linked-places)) | links into it remain |
| `R` | relocation | an operation that may reallocate a growable array buffer | links into the buffer exist |
| `A` | access | an access to a storage root while a [held view](links-views.md#held-views) of it may be active, or a task may hold a view on it; a `lock` block whose targets on shared-mutable storage may be [the same storage](../concurrency.md#targets-are-distinct) while it may write one of them | the access conflicts with an active held view or a task's view, or accesses shared-mutable storage without holding its lock; two targets of the block are the same storage |
| `O` | ownership | moving an owner into a place inside a heap object | the destination is owned by the moved object |
| `B` | bounds | indexing, except with a literal index below the length of an array | the index is out of range |
| `T` | isolation | the start of a [task](../concurrency.md#isolation) that is given a value by move or by link; a move of a value that owns heap storage [into `sync` storage](../concurrency.md#lock-blocks) | a link connects the value with storage the task cannot use; a link points into the storage the moved value owns |
| `S` | assumption | an [`assume`](assume.md) statement whose condition the compiler cannot prove | the condition is false |
| `N` | reachability | an [`unreachable`](../expr/control-flow.md#unreachable) expression that the compiler cannot prove never reached | the point is reached |
| `M` | termination | a [measure](../items/capabilities.md#measures-decreases) (`decreases e`) that the compiler cannot prove to decrease, at the end of every iteration of its loop or before every recursive call | the measure did not decrease |
| `D` | deadlock | a wait (`Future::join`, `Future::cancel`) that may happen while the thread holds a lock, or a `lock` on shared-mutable storage or [a part of it](../concurrency.md#inner-order) whose place in the [lock order](../concurrency.md#nested-locks) is not proven ([deadlock freedom](../concurrency.md#deadlock-freedom)) | the thread holds a lock on shared-mutable storage (before a join), or a lock that does not come before the new one (before a `lock`) |
| `C` | precondition | a call of a function with a [precondition](../conditions.md#checked-preconditions) that the compiler cannot prove | the condition is false |
| `F` | destruction | a write that changes who owns an object, in code that a destructor may run, where the compiler cannot prove that the written storage is not being destroyed ([frozen storage](destruction.md#frozen-storage)) | the destruction of the storage has begun |
| `P` | stack | entering a function through which a recursion without a proven depth is entered ([the stack](stack.md)) | less stack remains than the code up to the next stack check can need |

The report also lists the checks of integer operations that remain, which are
no operations of hybrid borrow checking but checks of the program's logic
([arithmetic checks](report.md#arithmetic-checks)):

| Code | Check | Inserted before | Fails if |
|---|---|---|---|
| `V` | arithmetic | `+`, `-`, `*` of integers, the negation of a signed integer, `<<`, `>>` | the result does not fit the type; the shift amount is not below the width of the type |
| `Z` | arithmetic | `/`, `%` of integers | the divisor is 0, or the division is `MIN / -1` of a signed type |

Besides checks and bookkeeping, the report lists every *blocking* operation, which may wait for another thread:

| Code | Operation |
|---|---|
| `K` | acquiring the locks of a `lock` block on [shared-mutable storage](../concurrency.md#lock-blocks) |

### Relocation checks

A relocation check runs before a `push` or a `pop` on a growable array. A `push` moves the elements only when the
array is full, so its check fails only then; a `pop` checks whenever it removes an element. A link that would make
such a check fail whenever the array grows is a compile error instead (with optimized instrumentation; `--hbc=full`
leaves it to run time): if a link variable

- definitely links into the elements of the array on every path to the `push` or `pop` (it was created by `&a[i]`
  or as a slice `a[lo..hi]` that cannot be empty, so the array has element storage), and
- is used again after the operation on **every** path,

the link would dangle whenever the array has to grow there, whatever the capacity of a particular run is:

```oof,error
# use std.io
struct Player([char] name, u32 score)

# u8 main() {
mut players := new [Player]
players.push(Player("ada", 12))
&Player leader = &players[0]        // a link into the array
// error: may move the elements while `leader` links into them
players.push(Player("bob", 7))
io::println(f"leader: {leader.name}")
#     0
# }
```

The error labels where the link was created, the `push` and the later use, and proposes the fixes: keep an index
(`players[0]` where it is needed), copy the value or the fields that are needed before the `push`, or move the
`push` before the link is taken.

The same holds for a call that may relocate the array it is lent: a function whose
parameter links to a growable array and that may `push` onto it or `pop` from it (on some path, or in a function it
passes the link on to) moves the elements like a `push` in the caller would:

```oof,error
# use std.io
struct Player([char] name, u32 score)

u0 add(&mut [Player] players, [char] name) {
    players.push(Player(name, 0))
}

# u8 main() {
mut players := new [Player]
add(&mut players, "ada")
if players.len > 0 {
    &Player leader = &players[0]
    // error: `add` may push onto `players` and relocate its buffer
    add(&mut players, "bob")
    io::println(f"leader: {leader.name}")
}
#     0
# }
```

The error labels the link, the call, the `push` inside the callee and the later use, with the same fixes (move the
call instead of the `push`). The compiler follows the array into the callee only while the callee works on it in
place: a callee that gives the array a new buffer first (`replace(players, new [Player])`, an assignment to
`*players`), stores the link or passes it to a function it cannot follow does not relocate the buffer the caller's
link points into, or not knowably so, and the check in the callee stays instead.

Where the compiler is not sure, the check stays and the report says why:

- the link is used afterwards on some paths only (`leader` links into the elements on every path to this point, but
  it is not used afterwards on every path);
- the link may point elsewhere on some path (a path join: `leader` may still link into the checked value here, and
  the compiler can rule this out on some of the paths to this point, but not on all of them);
- the slice may be empty (`a[..]`, `a[i..j]`): a slice of an empty array points into no element storage;
- the link reaches the array through a parameter, a field or a call the compiler cannot follow (the array is lent
  to such a call, or the link to it is kept in a variable instead of being passed directly).

A link that is not used after the operation at all has ended at its last use (see
[How long a link lives](lifetime.md#how-long-a-link-lives)) and needs no check. The compiler does not track the
capacity of arrays, so no `push` is known not to grow the array.

## Bookkeeping

| Code | Bookkeeping | Maintains | Needed by |
|---|---|---|---|
| `l` | increment / decrement of a link count; with `--metadata=header` also the exposure of the target of a link converted to a raw pointer (see [Unsafe code](../unsafe.md#obligations-towards-hybrid-borrow-checking)) | link count of the target root | `L`, `R`, `T` |
| `a` | registration of a held view (of a `lock` block, of a match arm with in-place bindings, of a [guard](../expr/match.md#guards) while it links to a part of the matched value, or of a task for as long as it runs). The view of a guard protects only the matched value: writes beside it pass | access state of the root | `A` |
| `o` | update of the ownership parent (or root, see [the ownership forest](ownership-forest.md#representations)) | ownership parent (root) of a heap object | `O` (not with `--ownership-repr=descent`) |

## Metadata

Per storage root, the remaining runtime operations use up to three pieces of metadata:

- a link count,
- an access state (number of held shared views, or a marker for a held exclusive view; for shared-mutable storage
  its lock),
- the ownership parent or, with `--ownership-repr=label`, the ownership root (heap objects only; not
  used by checks lowered as a [descent](ownership-forest.md#descent)).

A root has only the metadata that some check may inspect. If no check can inspect any of it, the root has none.

### Where the metadata lives

The metadata is **not part of the object**.
Every value has exactly the layout of its type, as a C compiler would lay out the corresponding struct:

- a heap object `*T` is an allocation of `sizeof(T)` bytes with nothing in front of it;
- a link `&T` / `&mut T` is one machine pointer, the address of its target; an optional link is the same pointer,
  null for `none`;
- a slice `[]T` is a pointer and a length;
- `struct Node(u32 value, ?*mut Node next, ?&mut Node prev)` is `struct Node { uint32_t value; Node *next, *prev; }`,
  whether or not its links are counted.

The runtime keeps the metadata in a table of its own, indexed by the address of the root:

- Addresses are divided into granules of 16 bytes. A root with metadata starts at a multiple of 16 and no other
  root shares its granules (heap storage is aligned that way by the allocator; a variable that needs metadata is
  aligned to 16 bytes).
- The table has two levels: a directory with one entry per megabyte of address space, and per megabyte in use a
  leaf with, for every granule, one byte (the link count of the root that starts there) and two bits (a root
  starts here; the granule belongs to a root). The access state and the ownership parent are words in columns that
  are only mapped for megabytes in which a root uses them, and so is a link count that outgrows its byte (above
  126; there is no upper limit).
- An operation on a link finds the root that contains the link's target from the target's address: in the common
  case — a link to the beginning of an object — the count byte of that address says so; otherwise the two bits lead
  to the beginning of the root. For an address deep inside a large root (an element of a long array), the leaf also
  records, for every 64 granules, the root their first granule belongs to if that root begins before them, so the
  lookup takes the same few steps wherever the address lies (registering a root that spans many granules
  writes one such entry per 64 of them, next to the bits it sets anyway). An address that lies in no root with
  metadata (a root without metadata, static data, memory of C) has no root, and operations on such a link do nothing.

The table costs one byte per 16 bytes of the memory areas that hold roots with metadata, plus the columns that are
used. It costs nothing for roots without metadata: they are not entered into it.

A root is entered into the table when its storage begins and leaves it when its storage ends: a heap object when it
is allocated and freed, the element storage of a growable array when it is allocated, moved and freed, a local
variable for the time its function runs, a shared-mutable global for the whole run, a mutable thread-local global
that is viewed or linked for the run of its thread.

Two consequences for programs:

- An **empty slice** is not counted: it refers to no storage (its address may be the end of its root). So is a link
  to a value without storage (`&u0`).
- A link created from a raw pointer ([Unsafe code](../unsafe.md#obligations-towards-hybrid-borrow-checking)) is
  counted against the root that contains the address, whatever the pointer was made from.

With `--metadata=header` the compiler keeps the metadata in a header in front of every heap root and next to every
variable that is a root: a counted link is then two words (the address and a reference
to its root), and a slice three. This exists for comparison; both choices run the same checks and bookkeeping
operations and decide every check the same way. Blocks of `sal.heap` need the table, so a program that
uses them is an error in this mode. A program in which a [frozen check](destruction.md#frozen-storage)
remains keeps its metadata in the table anyway: the check finds the root of an address there.

### Which roots have metadata

- A **local variable** has metadata only if a counted link may point into it or a remaining runtime operation
  inspects it ([Lifetime](lifetime.md), "When no counting is needed").
- For a **heap object** or the **element storage of a growable array** it is decided by its *type*, for the whole
  program. A type needs a piece of metadata if, anywhere in the program, a remaining operation may use it on a root
  of the type:
  - the **link count**: a lifetime or relocation check that inspects such a root, if a counted link may point into
    roots of the type (otherwise the count is known to be zero);
  - the **access state**: a view registration, access check or lock acquisition on a place in such a root;
  - the **ownership parent**: an ownership check (unless it is lowered as a [descent](ownership-forest.md#descent),
    which reads no metadata) or parent update on an object that can be in the same ownership tree as such a root
    (the ownership forest is walked across objects, so the types that can own one another keep or lose it
    together).

  Link counting alone does not give a root metadata: a count that no check reads is not maintained.

  Unsafe code may use the storage of a root as a type that the root does not hold (`&mut x as #mut A as #mut B`). If
  any check is left in the program, a root keeps all its metadata (*preview*) once a raw pointer to it, or to a part
  of it, may become a pointer to another type: when it is cast to one and used as such, converted to an integer, or
  passed to a foreign function that is not declared [`@noescape`](../items/extern.md#noescape). So the checks on a
  `&mut B` made of the pointer find the metadata.

If no link of a target type `T` can point into a root with metadata — anywhere in the program — no operation is
generated for links `&T` / `&mut T` at all, and destroying a value releases nothing for them, so values that store
only such links have no destruction-time walk over them. Links of a type are always treated as
counted if they cross into C (`extern` functions) or the program starts a task.

With the metadata in the table, a heap object that needs nothing but its link count is not registered there if every
counted link to objects of its type points to the object itself and never to a field or element inside it: the count
of a link's target is then the count byte of the link's own address, and the bitmaps that map inner addresses to roots
are not needed for it. Allocating and freeing such an object writes one byte of the table. This is decided per type
from the places the program takes links of (`&mut *owner` is the object, `&mut owner.field` is inside it) and the link
types whose counting remains; links from `extern` functions, from calls through function pointers and from casts may
point anywhere. `--no-start-roots` (compiler reference) registers these objects like every other root. If, in
addition, every link of the target type itself comes from `&*owner` or from another such link (no link to a variable,
to a field or element of that type, none from C), the update of such a link's count goes straight to the count byte of
its address, without the lookup in the table.

Shared-mutable objects always have metadata (their access state is the lock). In a program that starts a task
every heap root has all of it, and so does every root under `--hbc=full`.

```oof
struct Tree(?*Tree left, ?*Tree right)

*Tree build(u32 depth) {
    if depth == 0 { return new Tree(none, none) }
    new Tree(some(build(depth - 1)), some(build(depth - 1)))
}
```

No link is ever stored into a `Tree` and every node is fresh when it is installed, so all checks on trees are proven,
their bookkeeping is removed, and trees are never entered into the table.

## Elimination

The compiler removes runtime operations in three independent steps:

1. **Checks** are removed where the static analysis proves that they cannot fail.
2. **Bookkeeping** is removed where no remaining check can observe its effect.
3. **Metadata** is removed from a storage root when no remaining check or bookkeeping operation uses it.

Consequently, a program in which all checks are removed has no bookkeeping and no metadata either: its memory safety
costs nothing at run time.

### Subsumed checks

An access check (`A`) is also removed where an earlier access check of the same storage root has passed
on every path to it and nothing since could make the later one fail. The earlier check covers it if it checked a
write (no view conflicts with a write, so none conflicts with a read either) or if both check reads. If a guard in the
program holds a view of a matched value, both checks must also be of the same place. Between the two checks there must
be no

- view registration (a `lock` block, a match arm that binds in place) and no acquisition or release of the locks of
  shared-mutable storage,
- call (except printing and lengths) and no destruction that runs a destructor: the callee could register a view
  or start a task,
- assignment to, move out of or end of a variable the place is reached through (`p` in `p.x`, an index variable),
- store through a link or into a global of a value that contains links, owners, slices, growable arrays or raw
  pointers, if the place is reached through a link, owner or array: the store could redirect it (a store of a plain
  number cannot).

```oof
@copy struct Particle(i64 x, i64 vx)

u0 step(&mut Particle p) {
    p.vx += 1          // A0001 (read), A0002 (write): checked
    p.x += p.vx        // erased: subsumed by A0001 and A0002
}
```

A bounds check (`B`) is removed in the same way where an earlier bounds check of the same index and the same
length passed on every path to it: the index is the same value (the same variable, or a copy of it, not assigned
since) and so is the length (the length of the same array, which no `push`, `pop`, call or assignment of the array
variable may have changed since). So `a[i] = a[i] + 1` has one bounds check, not two:

```oof
u0 bump([]mut i64 a, usize i) {
    // B0002 (`a[i]` on the right): checked; B0001 (the left side): subsumed by B0002
    a[i] = a[i] + 1
    a[i] += a[i]       // both subsumed by B0002
}
```

What the compiler knows about a length survives the operations that cannot change it: a call does not
change the length of a growable array or a slice in a variable that no link points into (`&mut v` was never taken;
the length of a slice is part of the slice, so only a write of the slice changes it); `push` and `pop` change only
the length of their own array (and, through a link, possibly of another array of the same type reached through a
link). An unsigned remainder `x % n` is below `n`, so `v[i % v.len]` and `for i in 0..n { .. v[(i * 7 + 3) % n] .. }`
with `n := v.len` need no check. A slice of a fixed array stored in a variable (`a[..]`) points into the variable
like a link: once one is taken, writes through slices and calls may change the array's elements (and the lengths
of growable arrays stored in it).

A link that lives for one call does not count as a link that points into the variable. If every link or
slice into a variable is written as the argument of a call (`fill(&mut v)`, `zap(a[..])`, or the receiver of a
method, `v.sort()`) whose callee keeps nothing derived from it — it does not store the link, or a link into what it
points to, anywhere that outlives the call (a global, a task, behind another parameter) and does not return one —
then no link to the variable exists before or after each such call. Only these calls and the statements that name
the variable can change it. A call given such a link may change anything in the variable except the lengths of the
growable arrays and slices in it that the callee's length summary keeps (it resizes or overwrites none of their
type). That holds for a shared link too: unsafe code may write through one (`Atomic` does). So the length of `fds`
below stays known across the calls of `add`, which resize `[i32]` arrays behind their links but cannot reach `fds`:

```oof
u0 collect(&mut [i32] fds) { for i in 0..4 { fds.push(i as i32) } }
u0 add(&mut [i32] set, i32 fd) { set.push(fd) }

u0 watch() {
    mut [i32] fds = new [i32]
    collect(&mut fds)                       // the only link to `fds`, for this call
    mut [i32] set = new [i32]
    for fd in fds { add(&mut set, fd) }     // no bounds check
}
```

A link held in a variable (`l := &mut v`), stored in a value (`put(Holder(&mut v))`), turned into a raw pointer,
given to a task, or passed to a call through a function pointer keeps the variable reachable through links for the
whole function, and every call then ends what is known about it.

Where a bounds check is not proven only because the function does not state a fact about a parameter that its
callers know (`players.len > 0`, `i < a.len`), the report names that fact as a precondition and offers it as a quick
fix ([missing preconditions](report.md#missing-preconditions)).

An index that a loop moves keeps the bounds the loop preserves. Where an order between two values
(`j <= i`, `i < a.len`) holds when the loop is entered and every round of the body re-establishes it, the compiler
knows it at the start of every round: it is an invariant of the loop. Integer arithmetic panics instead of
wrapping, so `j -= 1` keeps every upper bound of `j`, `i += 1` every lower bound of `i`, and an index computed from a
smaller one (`p := (i - 1) / 2`) is below what the smaller one is below. No check is needed in

```oof
u0 insertion([]mut i64 a) {
    mut i := 1usize
    while i < a.len {
        x := a[i]
        mut j := i                      // j <= i holds here and after every `j -= 1`
        while j > 0 && a[j - 1] > x {
            a[j] = a[j - 1]
            j -= 1
        }
        a[j] = x
        i += 1
    }
}

usize search([]i64 a, i64 x) {
    mut lo := 0usize
    mut hi := a.len                        // hi <= a.len: hi only moves down
    while lo < hi {
        mid := lo + (hi - lo) / 2          // lo <= mid < hi
        if a[mid] < x { lo = mid + 1 } else { hi = mid }
    }
    lo
}
```

The same holds for reverse iteration (`mut j := a.len`, `while j > 0 { j -= 1 .. a[j] .. }`), two indices that move
towards each other, and the sift loops of a binary heap. A relation that only the stored data guarantees (a scan
that stops at a sentinel value) or that involves more than two variables (the output index of a merge) is not
found; such a check stays and the report lists it. Overwriting an element that holds links (`heap.items[i] = item`)
does not change what is known about the length of its array.

A check inside a loop is not subsumed by itself in the previous iteration, and a check after a loop is not
subsumed by a check in its body: the loop may run zero times. A check before the loop subsumes the checks in its
body and after it. The report lists every subsumed check with the check that subsumes it (see
[the report](report.md#subsumed-checks)). The other checks are not subsumed this way.

Bookkeeping is reported separately from checks because it can remain even where a check is proven. A held view that
is statically known not to conflict with anything inside its own block must still be registered if an access
elsewhere — one that is checked dynamically — may run while the view is held.

Conversely, a view registration is removed if nothing that remains could ever see it. A held view is
seen only by an operation that conflicts with it, at a time when it is held:

- a remaining access check that writes (or, for an exclusive view, any remaining access check), or the registration
  of another view of which at least one of the two is exclusive — two shared views never conflict, not even two
  executions of the same match arm in a recursive function — or, for the shared view of a task, a remaining isolation
  check of a task that reads the same variable (it does not count the links of running readers, see
  [Isolation](../concurrency.md#isolation));
- and only if the view may be held while that operation runs: the operation's function holds it at that point, or
  the function is called (directly or through other calls, also by destructors) from a point where the view may be
  held. A function called through a pointer runs under every view, and in a program that starts tasks every
  operation is assumed to run while every view is held.

So the shared views of match arms that only read — `match this { Node(kids) => kids.len, _ => 0 }` in a recursive
tree — cost nothing as long as no exclusive view and no checked write of the same type can run while they are held.

### Count fusion

A link count is read only by lifetime checks, relocation checks, tests of `unlinked` and isolation checks (of a task
start, or of a value that moves into `sync` storage). Between two of these, only the net change of the count matters.
The compiler therefore also removes link counting *per use*: a link that is counted and released again before any
check of its root can run is not counted at all.

```oof
struct Node(?*mut Node left, ?&mut Node parent)

u0 adopt(&mut Node n) {
    // not counted: `c` ends before a `Node` can be destroyed
    mut ?&mut Node c = n.left
    if some(cc) = &mut c { cc.parent = some(n) }
}
```

Links to `sync` objects are the exception: another task may destroy the object at any time, so they are always counted.

This covers links held in variables for a few statements, links passed to a function that releases its parameter
before anything can be destroyed, links a function returns to a caller that drops them again, and links moved from
one field to another. The two ends of such a pair may lie on different paths and in different functions; they are
removed only if every path through one end reaches the other end (or finds the link to be `none`) before a check
of the link's root. A store of a link over a link (`x.parent = p`) that keeps its counting compares the two links
first and counts nothing if they are the same.

A lifetime check and a relocation check do not read the count, they only test whether it is zero. So a copy of a
link needs no count either while the link it was copied from stays stored and counted, even across such a check:
the check fails if it concerns the link's target, with or without the count of the copy (a *covered* link).

```oof
struct Node(i64 value, ?*mut Node next, ?&mut Node prev)
struct List(?*mut Node head, ?&mut Node tail)

impl List {
    u0 mut.push_back(i64 value) {
        node := new Node(value, none, this.tail)
        new_tail := &mut *node
        if some(t) = &mut this.tail {
            // `t` is not counted: `this.tail` holds the same link, counted,
            t.next = some(node)
        } else {                   // while the old `t.next` is checked and destroyed
            this.head = some(node)
        }
        this.tail = some(new_tail)
    }
}
```

The same stored link covers every copy of it at once. In `push_back` the link in `prev` of the new node is a second
copy of `this.tail`: it is not counted when the node is built, and the store `this.tail = some(new_tail)` at the end
does not release the old tail link — the copy in `prev` has its count from then on. This needs one more fact: the
overwrite of `t.next` destroys nodes, but not the new one, because the local `node` still owns it, and an object has
one owner. A link stored in an object that a local of the function owns is therefore not lost when another value is
destroyed.

The stored link covers the copy only as long as nothing can change it: a write that may reach it, or a call of a
function that could, ends the cover, and the copy is counted as before. A test of `unlinked` reads the count
itself, so it is never passed with a count left out.

A local growable array of links that a function only pushes to, pops from, reads by index and destroys as a whole (a
worklist, `mut [&Node] queue`) holds links the way a variable does: the links pushed into it and popped from it need
no count while nothing destroys or relocates what they may point to, and destroying it releases nothing. Moving it,
passing it to another function, linking or slicing it, or writing an element counts its links as before; exchanging
two of its elements with `swap(&mut queue[i], &mut queue[j])` (sorting it) does not, as long as the two links to the
elements are used for nothing else.

Counting that is removed this way disappears from the instrumentation report. Links into storage that several
threads can reach at the same time (shared-mutable storage and the variables tasks use) are always counted.

Fusion can leave a lifetime or relocation check behind whose counts nothing adds to any more: every
link that could point into the checked storage is either never counted or counted and released again by a fused
pair. Such a check reads a count that is zero whenever it runs, so it is proven and removed as well, together with
the counting that only it read. `--no-untaken-counts` keeps these checks (for measuring what the step proves).

A link count that no check reads needs no update at all. Where the counting of the links to a type is
removed, the end of such a link's life updates nothing either: if no remaining check reads the count of any
storage a link to a `T` can point into (an object or variable of type `T`, or of a type that holds a `T` inline),
and no link to a `T` is counted any more when it is created or copied, then destroying a link to a `T` — the end
of a variable that holds one, an overwritten field, the destruction of an object with such a field — releases
nothing. Counts that a check reads keep all their updates. `--no-unread-counts` keeps the releases (for measuring
what the step removes).

### Mirrored links

Some links can be found from their target. A link stored in a field, `x.f = n`, is *mirrored* while an owner field
of `n` owns `x`: it is the back link of an owner field, like `prev` of `next` or `parent` of `left` and `right`.
Which fields can be mirrored is decided by the types of the fields alone; nothing is declared and nothing has to
hold. A link whose mirror is missing — a stale parent link, a half-built list — is an ordinary link.

With ownership parents and the metadata in the table, ownership checks use mirrors (`--mirror-tier=walk`, the
default; compiler reference): if an owner field of `n` owns `x`, then `n` is the ownership parent of `x`. An
ownership check follows mirrored back links from the destination and reads the stored ownership parent only where
a mirror is missing. The check decides the same; a step costs two loads in the objects themselves instead of three
in the table. An owner field that mirrors a back link reads `none` as soon as its owner has been moved out, so a
mirror never names an owner that is gone.

```oof
struct Node(i64 value, ?*mut Node next, ?&mut Node prev)

u0 append(&mut Node last, *mut Node chain) {
    chain.prev = some(last)
    // O: walks `last.prev`, `last.prev.prev`, ... while `p.next` owns the node below
    last.next = some(chain)
}
```

### Pinned windows

Count fusion pairs the retains and releases of a link that it can
follow. It cannot pair updates of links that are equal only because of an invariant of the program: moving an
entry to the front of a recency list,

```oof,item
u0 mut.touch(&mut Entry e) {
    // releases the old values of `o.newer` and `n.older`: both are `e`
    this.unlink(e)
    // retains `e` twice: `m.newer = some(e)`, `this.newest = some(e)`
    this.link_front(e)
}
```

changes the count of `e` four times by a net of zero, in two calls. A chain of calls that receive the same link,
with no check between them or inside them that reads the count of a root the link may point into, and none that
destroys or relocates such a root, is a *pinned window*. When it starts, the runtime pins the address the link
holds; every count update of a link to exactly that address adds to the pin's delta instead of changing the
count, also in the called functions, and the delta is applied when the last call returns. Nothing reads the count
in between, so every check decides as without the window; whether an update is deferred depends only on the
address of its link, so no count goes below the number of links that are counted. A window that starts while
another is pinned (a called function with a window of its own) first applies the other's delta. Counts of roots
shared between threads are never deferred.

Windows are only used with the metadata in the table (the runtime finds a count from the address) and only for
chains of at least two calls; they add no check and nothing to the instrumentation report. `--no-pins` turns them
off.

### Object invariants

Linked structures keep facts about their optional fields that no single function shows: a list whose
`head` is `none` has no `tail` either, the node a `tail` points to has no `next`, `prev` of a node points back to
the node whose `next` owns it, the node a list's `tail` points to is owned by that list. The compiler infers such
*object invariants* from the field types and the program's writes, without annotations, and uses them to prove
lifetime checks:

```oof,static
struct Node[T](T value, ?*mut Node[T] next, ?&mut Node[T] prev)
struct List[T](?*mut Node[T] head, ?&mut Node[T] tail)

impl List[T] {
    pub u0 mut.push(T value) {
        if some(t) = this.tail {
            // `t.next` is `none`: nothing is destroyed
            t.next = new Node(value, none, t)
            this.tail = t.next
        } else {
            this.head = new Node(value, none, none)  // no tail, so no head either
            this.tail = this.head
        }
    }
}

u8 main() {
    mut list := List[u32](none, none)
    list.push(1)
    list.push(2)
    0
}
```

Both stores overwrite an optional owner; without the invariants each needs a lifetime check of what it overwrites,
and the links stored in `prev` and `tail` stay counted for those checks. With them the overwritten slot is known
to be `none`. A destruction (`pre_last.next = none` in a `pop`) is proven where every field that could point into
the destroyed nodes is accounted for: a `prev` link into the chain comes from the chain itself, and the only `tail`
that may point into it is that of the list owning it, which the function has just moved away. A program whose
structures keep their invariants this way has no lifetime check and no link counting left for them.

An invariant only has to hold where a function hands control to code that may rely on it: at the entry and return
of a function, at calls, at the heads of loops and where a destructor runs. In between, a function may break it
(`push` above does, between its two stores). The compiler starts with every invariant the field types allow and
drops each one that some write of the program does not restore by the next such point, until the remaining ones
are restored everywhere. Loops that take a structure apart (an in-place `reverse`, a search with a trailing cursor)
are followed through facts about their variables at the loop head ("`done` holds the list's chain", "`before.next`
is `cur`"), and writes through a link to an owner slot (`*slot = y` with `slot: &mut ?*mut Node`, as in tree
rotations) through the fields and variables the link may point to. A `replace` on such a slot
(`replace(&mut this.head, none)`) is analysed as the moves it performs: the old value is moved out of the slot and
the new one into it. A lifetime check that stays because an invariant does not hold is reported with the invariant
that would have proven it and the write that breaks it ([the instrumentation report](report.md#object-invariants)).

The compiler follows a pointer only while it knows every place that holds it. If a function stores an owner or a link where
the compiler can't tell the place (an element reached through a link to an array, a struct inside an enum value, a value
of a type that may contain the field), it uses no object invariant in this whole function, and drops those that the
function could break. The program stays correct: its destructions are checked at run time. The report names the statement.

A link that only *observes* a structure — the task a scheduler ran last — gets a weaker invariant: its target is
owned by the object that holds the link, *or no object holds it* (it was just taken out of the structure and is in
a variable). An object that is destroyed can then be linked only by the observers of the structure it was taken
from, and a function that clears those needs no check:

```oof,item
u1 mut.kill(i64 id) {
    if some(l) = this.last { if l.id == id { this.last = none } }
    // `_t` is destroyed: no link points to it
    if some(_t) = this.ready.remove(id) { return true }
    false
}
```

The compiler follows the comparison of the keys: two names with different values of one field are two objects; a
function that leaves its search loop by `t.id == id` returns an object with that id, linked only from above the
structure it searched; and what a function knows about a field (`this.last` is `none`, or points to a task with
another id) stays known over a call that does not write that field. Ids need not be unique for this. Small
functions without loops are checked as a part of their callers; where every call of a function is followed that
way, the function may return with an invariant broken that its caller restores.

A structure may also find its objects through growable arrays: of links (the hash index of a cache, the out-edges
and back edges of the vertices of a graph) and of owners (the vertices of a graph). The invariants then speak about
the elements: the links of a cache's index point to entries of the same cache, lie in the bucket of their key, and
the keys of a bucket are distinct; the vertices of a graph have distinct ids, an edge leads to a vertex of the same
graph, and every out-edge has its back edge (as often as it occurs). A key is an integer field that only the
construction of an object writes; keys are distinct where an object is added only after a search for its key found
none:

```oof
struct Vertex(i64 id, [&mut Vertex] out, [&mut Vertex] inc)
struct Graph([*mut Vertex] verts)

u1 unlink(&mut [&mut Vertex] links, i64 id) {
    for i in 0..links.len {
        if links[i].id == id {
            discard links.swap_remove(i)
            return true
        }
    }
    false
}

impl Graph {
    ?usize .index_of(i64 id) {
        for i in 0..this.verts.len { if this.verts[i].id == id { return i } }
        none
    }

    u0 mut.add_vertex(i64 id) {
        // the search found no vertex with this id
        if some(_) = this.index_of(id) { return }
        this.verts.push(new Vertex(id, new [&mut Vertex], new [&mut Vertex]))
    }

    u1 mut.remove_vertex(i64 id) {
        i := this.index_of(id) else return false
        v := &mut *this.verts[i]
        // removes the edge to `v` itself
        while some(p) = v.inc.pop() { discard unlink(&mut p.out, id) }
        while some(s) = v.out.pop() { discard unlink(&mut s.inc, id) }
        discard this.verts.swap_remove(i)           // no edge points to `v` any more
        true
    }
}
```

`unlink(&mut p.out, id)` removes the first link to a vertex with that id; since `p` and its targets are vertices of
the same graph and ids are distinct there, that is the edge to `v`. A search loop that changes nothing but its own
variables (`index_of`, the loop of `unlink`) does not interrupt the check of its caller: what it finds is known where
its result is used. A loop is no such search if it writes to an object, calls a function, or destroys a value with a
destructor (a destructor is a call, and may reach the structure through a global); a loop inside a search is judged
as a loop of its own, and what follows it in the outer loop counts like the rest of the outer loop's body. What the
outer loop found so far is not known past the inner one, so a look-up with a loop inside its loop keeps the check of
the destruction even where it is right: keep such look-ups to one loop. With ids
that may repeat (an `add_vertex` without the search, or with a search that does not return what it finds), the
destruction keeps its check.

The inference is a whole-program analysis and rests on two assumptions:

- **Closed world.** An invariant is proven over the writes of the program being compiled, including the library
  code it uses. A library checked on its own (`oofc check` of a module without the program that uses it) is judged
  as if no other code wrote its fields, so its report is optimistic: a program using it may break an invariant
  the library's report relied on. Every program is analysed again as a whole together with the libraries it uses,
  so the code generated for it is sound; such a program only loses the proofs that rest on the broken invariant,
  and their checks stay.
- **Raw pointers stay within their value.** A raw pointer taken of a value is used only within that value. Fields
  of a type whose values are exposed as raw pointers lose their invariants, but pointer arithmetic from one value
  into another is not followed (see [Unsafe code](../unsafe.md#obligations-towards-hybrid-borrow-checking)).

The inference is off for generic code that is not instantiated. In a program that starts tasks, invariants are
inferred for the structs that only one thread can reach: a struct loses its invariants if it can hold or lead to a
value that another thread may reach — a value a task uses by link or copy (with what the variable was made of), the
result of a task, `sync` storage, a global — unless that value holds no pointer, struct or enum with fields. A value
that is moved into a task does not count: it is isolated (check `T`), so it changes threads as a whole. A list that
stays in one thread therefore keeps its invariants beside tasks that compute something else or get lists of their own
moved in, while a list a task reads by link keeps its checks; the rule goes by types, so it holds for every list once
one of them is shared. A function with a `lock` block is not followed. Struct copies, writes the analysis does not
follow (of a whole struct, or through a link to a field), objects in globals and calls of foreign or unresolved
functions drop the invariants of the types they may reach. Nothing is generated for an invariant: a proven check is
removed together with the counting only it read, and a program behaves the same with and without the inference
(`--no-object-invariants` turns it off, for measuring).

**Destroyed where they were built**. A structure that a function builds in variables of its own and destroys at its
end needs no invariant: its check is proven by the types alone if nothing outside the function's frame can hold a link
into what it destroys. Outside are the values the parameters and the result reach, globals, values other threads may
reach, raw pointers and calls of foreign code, together with every type they mention; if none of their link types may
point into a type of the destroyed values, and no destroyed object is of a type they mention (so it was made by the
function and not handed in, with links to it left behind), every link into them is held by the values destroyed with
them. A slice points into arrays only (a slice is always made of an array, a growable array, another slice or a text
literal), so a parameter `[]char text` does not reach objects that hold a `char` in a field of their own; it does
reach those that hold a `[char; N]` or a `[char]`. A program that may build a slice behind a raw pointer (`#[]char`,
or a raw pointer to an array `#[char; N]` or a growable array `#[char]`) or get one from foreign code loses this
precision for that element type; if it also casts between raw pointer types (`#u32 as #[u8; 4]`), such a slice is
taken to reach the storage of the cast-from type as well. The rooms of a text adventure, linked to each other and to
the player, kept in a growable array in `main` and destroyed at its end, are an example; a function that receives a
value that can link into the rooms, or that starts a task, keeps the check.

## Failure

A failed check panics. The panic message names the check's identifier from the instrumentation report, its source
location and the reason for the failure. No storage has been modified or released by the operation that was about
to be performed.
