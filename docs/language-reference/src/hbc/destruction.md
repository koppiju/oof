# Destruction

Objects that link to each other are often destroyed together: a doubly linked list, a tree with parent links, two
local objects that link to each other. Destroying them one at a time would fail the [lifetime rule](lifetime.md)
for whichever is destroyed first. oof therefore destroys related objects as a **group**.

## Destruction groups

A destruction group is formed

- at the end of a scope: all local variables leaving the scope that still hold a value, together with everything they
  own (recursively);
- when an owning place is overwritten or destroyed on its own: the allocation it owns and its subtree.

Moved-out and uninitialized places do not contribute. Objects that are reachable only through links are never added
to a group.

## The protocol

1. **Destructors.** The [destructors](../ownership/lifecycle.md#destructors) of all group members run, in the
   specified order (variables in reverse declaration order; each object before the objects it owns; owned fields in
   declaration order; elements in index order). All storage of the group remains valid during this phase, so
   destructors may follow links to other members. Destructors may update links, but the ownership structure of the
   group is frozen: moving an owner into, out of or within the group panics (or is rejected statically).
2. **Release.** All links stored inside the group (in fields of members, and local link variables leaving the scope) are
   released.
3. **Check.** Every storage root of the group must now have a link count of zero — any remaining link comes from
   outside the group. If one does not, the program panics. Nothing has been freed at this point.
4. **Free.** All storage of the group is released.

Because links internal to the group are released before the counts are checked, cycles of links inside the group —
back links, sibling links, a node linking to itself — never prevent destruction.

```oof
{
    mut a := new Node(1, none, none)
    mut b := new Node(2, none, none)
    a.prev = some(&mut *b)
    b.prev = some(&mut *a)
}   // a and b are destroyed together; their links to each other do not matter
```

## Partially moved objects

If a field of an object was moved out and not reassigned, the object's destructor still runs; accessing the
moved-out field in the destructor is subject to the usual [initialization](../ownership/init-states.md) rules.
The moved-out field is skipped in step 2 and 4.

```oof
@affine struct Leaf(i32 id)
@affine struct Pair(i32 id, Leaf a, *Leaf b)

impl Pair {
    @implicit pub u0 drop(Self self) {
        io::println("drop pair % (b = %)", self.id, self.b.id)   // `a` is not accessed
    }
}

{
    p := Pair(1, Leaf(10), new Leaf(11))
    x := p.a        // partially moves `p`
}   // `x` is destroyed, then `Pair::drop` runs on `p`, then `p.b`; `p.a` is skipped
```

This applies to every way a value can be destroyed: at the end of a scope (also when a function fails), when it is
overwritten, as the target of an owner (the owner is then a shell, see below), and when an object is destroyed after
one of its fields was moved out through a link. A value that was moved out as a whole is not destroyed at all, and a
partially moved value of a [linear type](../ownership/lifecycle.md#destructors) with a written destructor must still
be consumed explicitly: destroying what remains of it would run its destructor (the provided field-wise destructor of
a linear type does not run: its remaining fields are destroyed one by one).

A destructor is compiled once, but it runs on complete objects as well as on partially moved ones. The destroying
code therefore tells the destructor which fields of its receiver are available: a hidden argument with one bit per
field, computed from what the destroying code knows — statically, from the flags the compiler keeps for fields
moved out on some paths only (see [Initialization states](../ownership/init-states.md)), or from the null value left
behind by a move through a link. In the destructor, every access to a field of `self` that is moved out of values of the type
*somewhere in the program* first checks its bit. This is an initialization check `I` and appears in the
[instrumentation report](report.md) with the reason *partially moved*; accesses to fields that are never moved out
are not checked. Accessing the receiver as a whole (for example linking to `self`, as a method call does) checks all
such fields. The bookkeeping the destructor itself performs on its receiver uses the bits too: on entry, the owners
in the receiver become [ownership roots](ownership-forest.md) (`o`), but only those in available fields — a moved-out
field still holds the owner of an object that lives on elsewhere, or has been destroyed already. Passing the
availability as an argument, rather than storing it with the object, keeps objects free of
an extra header word and makes the check independent of where the object lives (on the stack, inline in another
object or on the heap), and it costs nothing for values that are destroyed completely. To make the check
disappear, do not access the field in the destructor, or make it optional: moving out of an optional field leaves `none`, an available value.

The receiver of an `@implicit` destructor is a copy of the destroyed value, whose fields are destroyed after the
destructor returns. The destructor may therefore take only optional fields out of `self` (*since 0.0.5*): a second
hidden argument, the address of the destroyed value, lets the taken field be set to `none` there too, so that it is
not destroyed a second time. Moving a non-optional field out of `self`, or declaring the receiver `mut`, is a
compile error (an explicit destructor consumes its receiver and has neither restriction).

An owner whose target has been moved out (completely or in part) still owns the allocation. It joins the group as
a *shell*: the remaining initialized parts of the target are members as usual, and the shell contributes only the
storage of the target — nothing in step 1 and 2, the target's storage root in step 3, freeing it in step 4. The
lifetime check of step 3 is needed although the contents are gone: a link into a part that was not moved out (or
into the storage of a moved-out part) may still exist, and it would dangle once the allocation is freed.

```oof
mut ?&i32 r = none
{
    p := new Pair(new Leaf(1), 2)
    r = some(&p.b)
    a := p.a        // moves out of the target of `p`
}   // `a` is destroyed, then the storage of `*p` is checked and freed: `r` still links into it, check L fails
```

The same holds for the storage of a local variable in its function's frame: when the variable's scope ends, its
storage ends too, whatever remains of its value. If links into the variable may exist (it carries a header), its
storage takes part in step 3 even if the variable was moved out completely or in part, or was never fully
initialized, and even if the remaining parts need no destruction at all:

```oof
@affine struct S(i32 a, *Leaf b)
copy struct Holder(?&i32 r)

u0 escape(&mut Holder h) {
    s := S(1, new Leaf(2))
    h.r = some(&s.a)
    x := s.b        // partially moves `s`; `s.a` needs no destruction
}   // `x` is destroyed, then the storage of `s` is checked: `h.r` still links into it, check L fails
```

## Cost

When the compiler can prove that no link from outside a group can exist at the time of destruction, steps 2 and 3
require no runtime work for the corresponding storage. Otherwise step 3 is a lifetime check listed in the
[instrumentation report](report.md).
