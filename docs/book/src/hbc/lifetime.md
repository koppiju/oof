# Lifetime protection

## The rule

> A storage root must not be destroyed while a link into it exists.

Destroying a storage root means: a local variable going out of scope, a heap allocation being destroyed because its
owner is destroyed or overwritten, or the buffer of a growable array being freed or replaced.

A program that definitely violates the rule is rejected:

```oof
mut ?*Point p = some(new Point(1, 2))
&Point r = &*p?!
p = none                // error: the point is destroyed while 'r' still links to it
io::println("%", r.x)
```

Where the compiler cannot decide whether links into a storage root may still exist when it is destroyed, it inserts a
*lifetime check* before the destruction. If the check fails, the program panics before the storage is invalidated:

```text
panic: lifetime check L0007 failed at list.oof:58:5
       destroying a 'Node' that is still linked to by 1 link
```

## Link counts

Lifetime checks are implemented with **link counts**. Every storage root for which a lifetime check may be needed
carries a counter of the links that point into it and that are not covered by a static proof:

| Operation | Effect on the target's count |
|---|---|
| create a link (`&x`, `&mut x`, implicit conversion) | `+1` |
| copy a link | `+1` |
| move a link | none (the contribution is transferred) |
| overwrite a link, or a link goes out of scope / is destroyed | `-1` on its old target |
| destroy the storage root | check: count must be `0` |

The counter never keeps an object alive. It is only inspected when the object is about to be destroyed, and a
non-zero count at that point is a failure.

A count overflow panics.

## When no counting is needed

The compiler omits the counting for a link if it proves that the link's target is not destroyed while the link
exists. This is the case, for example, when

- the link is a local variable pointing into a local variable of the same or an enclosing scope that is neither
  moved, overwritten nor destroyed while the link is in scope;
- the link is a local variable or parameter, and neither the function nor any function it calls (including the
  destructors run when values are destroyed) destroys, overwrites or relocates an object of the link's target type
  while the link exists — for example the cursor of a traversal that only reads a list;
- the link points into a global variable;
- the link points into an object that is only destroyed at the end of a scope enclosing the whole lifetime of the link.

If no link into a storage root needs counting, the storage root carries no counter at all.
Likewise, destroying (or relocating) an object needs no check if no counted link can point into it: when every link
the program may create into objects of a type is uncounted, the counts of those objects stay zero, and their
destructions are not checked — even though links into them exist.

Whether a link parameter is counted is decided by the called function, not by its callers: a caller cannot keep the
target alive if the callee destroys it through another link. In

```oof
u0 f(&mut Node x, &Node y) {
    x.next = none           // may destroy the target of `y`
    io::println("%", y.value)
}
...
f(&mut *a, &*a.next?!)
```

`f` destroys `Node`s while `y` exists, so `y` is counted on entry to `f` and the overwrite of `x.next` checks the
count — and fails, as it must.

Links stored in heap objects — such as `prev` links of a doubly linked list or edges of a graph — usually cannot be
bounded statically and are counted. Each counted link is listed as *bookkeeping* in the
[instrumentation report](report.md); each destruction that must check a count is listed as a *check*.

## Links to links

A link to a local link variable (`&&T`) protects the variable, not the target of the inner link. Destroying the
inner link variable while the outer link exists is subject to the rule like any other destruction.
