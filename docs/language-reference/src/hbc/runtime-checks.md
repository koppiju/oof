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
| `I` | initialization | an access to a field that may have been moved out through a link: through a link, or directly to a field of a local that a mutable link reaches; in a destructor, an access to a field of `self` that may have been moved out of the destroyed object ([partially moved objects](destruction.md#partially-moved-objects)) | the field is moved-out |
| `B` | bounds | indexing with a non-constant index | the index is out of range |
| `E` | emptiness | the destruction of a growable array whose elements are [linear](../ownership/lifecycle.md#destructors) (e.g. `[Promise[T]]`) | the array still holds an element ([emptiness](#emptiness)) |
| `T` | isolation | the start of a [context](../concurrency.md#isolation) that is given a value by move or by link | a link connects the value with storage the context cannot use |
| `D` | deadlock | a wait (a `lock` on shared-mutable storage, `Promise::join`, `Promise::cancel`) that may happen while the thread holds a lock ([deadlock freedom](../concurrency.md#deadlock-freedom)) | the thread holds a lock on shared-mutable storage |

Besides checks and bookkeeping, the report lists every *blocking* operation, which may wait for another thread:

| Code | Operation |
|---|---|
| `K` | acquiring the locks of a `lock` block on [shared-mutable storage](../concurrency.md#lock-blocks) |

### Emptiness

The elements of a growable array of a linear type `T` (a promise, or a type whose destructor is explicit or not
accessible where the array is destroyed) cannot be destroyed implicitly. The array itself can: destroying an *empty*
array destroys no element. Since how many elements an array holds is in general known only at run time — a program
spawns `n` contexts into an array and joins them one by one — the destruction of such an array is allowed and
preceded by the check `E`, which panics if an element is left:

```oof
mut ps := new [Promise[i64]]
for i in 0..n { ps.push(context { work(i) }) }
mut total := 0i64
while some(p) = ps.pop() { total += Promise::join(p) }
// E: `ps` is empty here — proven statically, the check is removed
```

The check is *proven* where the array is known to be empty on every path to its destruction: it was created empty
(`new [T]`) or `pop` returned `none` on it, and it has not been changed since (no `push`, no call that is given
the array, no link to the variable holding it anywhere in the function). It is *refuted* — a compile error — where
the array definitely holds an element (an element was pushed and none popped since). Otherwise it stays, with the
reason why the array may still hold elements.

Only a growable array destroyed on its own gets an emptiness check. A struct with a field `[Promise[T]]` cannot be
destroyed field-wise implicitly: an `@affine` struct declares such a field optional and takes it out in its
`@implicit` destructor, where the array is emptied (or checked) on its own
([Affine structs](../items/structs.md#affine-structs)).

## Bookkeeping

| Code | Bookkeeping | Maintains | Needed by |
|---|---|---|---|
| `l` | increment / decrement of a link count | link count of the target root | `L`, `R` |
| `a` | registration of a held view (of a `lock` block, or of a context for as long as it runs) | access state of the root | `A` |
| `o` | update of the ownership parent (or root, see [the ownership forest](ownership-forest.md#representations)) | ownership parent (root) of a heap object | `O` |
| `i` | update of a field's availability bit | availability mask of an object | `I` |

## Metadata

The metadata is stored in a header in front of the storage root:

- a link count (one machine word),
- an access state (one machine word; number of held shared views, or a marker for a held exclusive view),
- the ownership parent or, with `--ownership-repr=label`, the ownership root (one pointer, heap objects only),
- an availability mask (one bit per field that may be moved out through a link).

A header contains only the fields that some check may inspect (and the fields stored before them, see below). If
no check can inspect any of them, the storage root has no header.

### Header elision

The fields are stored in the order above, and a header consists of the leading fields up to the last one that is
needed: nothing, the link count, the count and the access state, these and the ownership parent, or all four. A field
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
  - the **ownership parent**: an ownership check or parent update on an object that can be in the same ownership tree
    as such a root (the ownership forest is walked across objects, so the types that can own one another keep or lose
    the field together);
  - the **availability mask**: an availability update or check on a field of such a root.

  Link counting alone does not keep a header: a count that no check reads is not maintained.

Links into a root without header carry no root reference; runtime operations on such a link do nothing.

Shared-mutable objects always keep the full header (its access state is the lock). In a program that starts a context
every heap root keeps the full header, and so does every root under `--hbc=full`.

```oof
@affine struct Tree(?*Tree left, ?*Tree right)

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

Bookkeeping is reported separately from checks because it can remain even where a check is proven. A held view that
is statically known not to conflict with anything inside its own block must still be registered if an access
elsewhere — one that is checked dynamically — may run while the view is held.

## Failure

A failed check panics. The panic message names the check's identifier from the instrumentation report, its source
location and the reason for the failure. No storage has been modified or released by the operation that was about
to be performed.
