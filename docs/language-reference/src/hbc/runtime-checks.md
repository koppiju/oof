# Runtime checks

This section lists every runtime operation that hybrid borrow checking may insert. Operations are either **checks**,
which may fail and then panic, or **bookkeeping**, which cannot fail but maintains the metadata that checks inspect.

## Checks

| Code | Check | Inserted before | Fails if |
|---|---|---|---|
| `L` | lifetime | destruction of a storage root (scope exit, overwrite, group destruction); a move out of a place that links may reach through the root ([moves out of linked places](../ownership/copy-move.md#moves-out-of-linked-places)) | links into it remain |
| `R` | relocation | an operation that may reallocate a growable array buffer | links into the buffer exist |
| `A` | access | an access to a storage root while a [held view](links-views.md#held-views) of it may be active, a context may hold a view on it, or it is shared-mutable storage | the access conflicts with an active held view or a context's view, or accesses shared-mutable storage without holding its lock |
| `O` | ownership | moving an owner into a place inside a heap object | the destination is owned by the moved object |
| `B` | bounds | indexing with a non-constant index | the index is out of range |
| `T` | isolation | the start of a [context](../concurrency.md#isolation) that is given a value by move or by link | a link connects the value with storage the context cannot use |
| `S` | assumption | an [`assume`](assume.md) statement whose condition the compiler cannot prove (*since 0.0.6*) | the condition is false |
| `D` | deadlock | a wait (`Promise::join`, `Promise::cancel`) that may happen while the thread holds a lock, or a `lock` on shared-mutable storage whose place in the [lock order](../concurrency.md#nested-locks) is not proven ([deadlock freedom](../concurrency.md#deadlock-freedom)) | the thread holds a lock on shared-mutable storage (before a join), or a lock that does not come before the new one (before a `lock`) |
| `P` | stack | entering a function through which a recursion without a proven depth is entered ([the stack](stack.md); *since 0.0.8*) | less stack remains than the code up to the next stack check can need |

Besides checks and bookkeeping, the report lists every *blocking* operation, which may wait for another thread:

| Code | Operation |
|---|---|
| `K` | acquiring the locks of a `lock` block on [shared-mutable storage](../concurrency.md#lock-blocks) |

### Removed checks

#### Initialization

Until 0.0.5, an access to a field that may have been moved out through a link, or in a destructor to a field of
`self` that may have been moved out of the destroyed object, was preceded by the initialization check `I`, and moves
through links were recorded by the bookkeeping `i`. Since 0.0.6 both situations are compile errors (Q35): only an
optional field can be moved out through a link (see
[Moves out of linked places](../ownership/copy-move.md#moves-out-of-linked-places)), and a field a destructor reads
is never moved out (see [Partially moved objects](destruction.md#partially-moved-objects)).

#### Emptiness

Until 0.0.5, the destruction of a growable array of linear elements was preceded by the check `E` that it is empty.
Since 0.0.6 its emptiness is a static obligation (D100): an array not proven empty is a compile error (see
[Arrays of linear elements](../ownership/lifecycle.md#arrays-of-linear-elements)).

## Bookkeeping

| Code | Bookkeeping | Maintains | Needed by |
|---|---|---|---|
| `l` | increment / decrement of a link count; exposure of the target of a link converted to a raw pointer (*since 0.0.7*, see [Unsafe code](../unsafe.md#obligations-towards-hybrid-borrow-checking)) | link count of the target root | `L`, `R`, `T` |
| `a` | registration of a held view (of a `lock` block, of a match arm with in-place bindings, or of a context for as long as it runs) | access state of the root | `A` |
| `o` | update of the ownership parent (or root, see [the ownership forest](ownership-forest.md#representations)) | ownership parent (root) of a heap object | `O` (not with `--ownership-repr=descent`, *since 0.0.6*) |

## Metadata

The metadata is stored in a header in front of the storage root:

- a link count (one machine word),
- an access state (one machine word; number of held shared views, or a marker for a held exclusive view),
- the ownership parent or, with `--ownership-repr=label`, the ownership root (one pointer, heap objects only; since
  0.0.6 not used by checks lowered as a [descent](ownership-forest.md#descent)).

Until 0.0.5 the header had a fourth field, an availability mask of the fields moved out through links, maintained by
the bookkeeping `i`. Since 0.0.6 no field can be moved out through a link unless it is optional, and the field and
its bookkeeping are gone.

A header contains only the fields that some check may inspect (and the fields stored before them, see below). If
no check can inspect any of them, the storage root has no header.

### Header elision

The fields are stored in the order above, and a header consists of the leading fields up to the last one that is
needed: nothing, the link count, the count and the access state, or all three. A field
has the same position in every header, so an operation that reaches a storage root through a link finds it without
knowing the type of the root.

- A **local variable** has a (full) header only if a counted link may point into it or a remaining runtime operation
  inspects it ([Lifetime](lifetime.md), "When no counting is needed").
- The header of a **heap object** or of the **element storage of a growable array** is decided by its *type*: it is
  found from the address of the root, so all roots of one type are treated alike. A type needs a field if, anywhere
  in the program, a remaining operation may use that field of a root of the type:
  - the **link count**: a lifetime or relocation check that inspects such a root, if a counted link may point into
    roots of the type (otherwise the count is known to be zero);
  - the **access state**: a view registration, access check or lock acquisition on a place in such a root;
  - the **ownership parent**: an ownership check (unless it is lowered as a [descent](ownership-forest.md#descent),
    which reads no header) or parent update on an object that can be in the same ownership tree as such a root (the
    ownership forest is walked across objects, so the types that can own one another keep or lose the field
    together).

  Link counting alone does not keep a header: a count that no check reads is not maintained.

Links into a root without header carry no root reference; runtime operations on such a link do nothing.

*Since 0.0.7.* A link is in general two words, the address of its target and a reference to the root containing it.
If no link of a target type `T` can point into a root with a header — anywhere in the program — every link `&T` /
`&mut T` is a single machine pointer (a *thin link*): structs storing it have the plain C layout (`struct Node(u32
value, ?*mut Node next, ?&mut Node prev)` is three words, like `struct Node { uint32_t value; Node *next, *prev; }`),
and destroying a value releases nothing for its thin links, so values that store only thin links have no
destruction-time walk over them. Thin links are not used if links of the type cross into C (`extern` functions) or
the program starts a context.

Shared-mutable objects always keep the full header (its access state is the lock). In a program that starts a context
every heap root keeps the full header, and so does every root under `--hbc=full`.

```oof
struct Tree(?*Tree left, ?*Tree right)

*Tree build(u32 depth) {
    if depth == 0 { return new Tree(none, none) }
    new Tree(some(build(depth - 1)), some(build(depth - 1)))
}
```

No link is ever stored into a `Tree` and every node is fresh when it is installed, so all checks on trees are proven,
their bookkeeping is removed, and a `Tree` object occupies exactly its two pointers.

## Elimination

The compiler removes runtime operations in three independent steps:

1. **Checks** are removed where the static analysis proves that they cannot fail.
2. **Bookkeeping** is removed where no remaining check can observe its effect.
3. **Metadata** is removed from a storage root when no remaining check or bookkeeping operation uses it.

Consequently, a program in which all checks are removed has no bookkeeping and no metadata either: its memory safety
costs nothing at run time.

### Subsumed checks

*Preview.* An access check (`A`) is also removed where an earlier access check of the same storage root has passed
on every path to it and nothing since could make the later one fail. The earlier check covers it if it checked a
write (no view conflicts with a write, so none conflicts with a read either) or if both check reads. Between the
two checks there must be no

- view registration (a `lock` block, a match arm that binds in place) and no acquisition or release of the locks of
  shared-mutable storage,
- call (except printing and lengths) and no destruction that runs a destructor: the callee could register a view
  or start a context,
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
    a[i] = a[i] + 1    // B0002 (`a[i]` on the right): checked; B0001 (the left side): subsumed by B0002
    a[i] += a[i]       // both subsumed by B0002
}
```

What the compiler knows about a length survives the operations that cannot change it (*preview*): a call does not
change the length of a growable array or a slice in a variable that no link points into (`&mut v` was never taken;
the length of a slice is part of the slice, so only a write of the slice changes it); `push` and `pop` change only
the length of their own array (and, through a link, possibly of another array of the same type reached through a
link). An unsigned remainder `x % n` is below `n`, so `v[i % v.len]` and `for i in 0..n { .. v[(i * 7 + 3) % n] .. }`
with `n := v.len` need no check. A slice of a fixed array stored in a variable (`a[..]`) points into the variable
like a link: once one is taken, writes through slices and calls may change the array's elements (and the lengths
of growable arrays stored in it).

An index that a loop moves keeps the bounds the loop preserves (*preview*). Where an order between two values
(`j <= i`, `i < a.len`) holds when the loop is entered and every round of the body re-establishes it, the compiler
knows it at the start of every round: it is an invariant of the loop. Integer arithmetic panics instead of
wrapping, so `j -= 1` keeps every upper bound of `j`, `i += 1` every lower bound of `i`, and an index computed from a
smaller one (`p := (i - 1) / 2`) is below what the smaller one is below. No check is needed in

```oof
u0 insertion([]mut i64 a) {
    mut i := 1usize
    while i < a.len {
        x := a[i]
        mut j := i                         // j <= i holds here and after every `j -= 1`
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

## Failure

A failed check panics. The panic message names the check's identifier from the instrumentation report, its source
location and the reason for the failure. No storage has been modified or released by the operation that was about
to be performed.
