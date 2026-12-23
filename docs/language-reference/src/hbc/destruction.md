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
   group is frozen: moving an owner into, out of or within the group panics (or is rejected statically). The one
   exception is a destructor that [unpacks its receiver](#partially-moved-objects): it takes its own value out of
   the group, under the rule given there.
2. **Release.** All links stored inside the group (in fields of members, and local link variables leaving the scope) are
   released.
3. **Check.** Every storage root of the group must now have a link count of zero — any remaining link comes from
   outside the group. If one does not, the program panics. Nothing has been freed at this point.
4. **Free.** All storage of the group is released.

Because links internal to the group are released before the counts are checked, cycles of links inside the group —
back links, sibling links, a node linking to itself — never prevent destruction.

**`sync` objects** (*preview*). Before step 1, every `sync` object of the group whose parts have destructors is
checked like in step 3, except for the links the group stores itself: its count must equal the number of those.
Other threads reach a `sync` object only through counted links, inside `lock` blocks the destroying thread does not
take; once no link from outside the group is left, no other thread can be in such a block while the destructors
change the object's parts. Run after the destructors only, the check came too late: a destructor and a `lock` block
of another thread could free the same storage. The group's own links (a guard holding `&mut sync T` destroyed
together with the `*mut sync T`) are not released yet at this point; when a member may store one, the links to
`sync` objects the group holds are first collected at run time, and the check allows exactly those. Links stored
*inside* `sync` objects are not collected (their parts may only be read once their own check has passed), so a
`sync` object of the group that another `sync` object of the group links to fails the check.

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
struct Leaf(i32 id)
struct Pair(i32 id, Leaf a, *Leaf b)

impl Pair {
    @implicit pub u0 drop(Self self) {
        io::println(f"drop pair {self.id} (b = {self.b.id})")   // `a` is not accessed
    }
}

{
    p := Pair(1, Leaf(10), new Leaf(11))
    x := p.a        // partially moves `p`
}   // `x` is destroyed, then `Pair::drop` runs on `p`, then `p.b`; `p.a` is skipped
```

This applies to every way a value can be destroyed: at the end of a scope (also when a function fails), when it is
overwritten, and as the target of an owner (the owner is then a shell, see below). A value that was moved out as a
whole is not destroyed at all, and a partially moved value of a [linear type](../ownership/lifecycle.md#destructors) with a written destructor must still
be consumed explicitly: destroying what remains of it would run its destructor (the provided field-wise destructor of
a linear type does not run: its remaining fields are destroyed one by one).

A destructor is compiled once, but it runs on complete objects as well as on partially moved ones. A field the
destructor reads must therefore be there whenever it runs: **moving a field out of a value whose type's destructor
reads that field is a compile error** (*since 0.0.6*; until 0.0.5 the destructor checked such reads at run time, the
initialization check `I`). Using the receiver as a whole (for example linking to `self`, as a method call does)
counts as reading every field. Optional fields are exempt: taking one leaves `none`, an available value.

A value can always be taken apart **entirely** instead: an [unpacking](../expr/blocks.md#unpacking)
(`id, a := g`) or a `match` arm binding the payload of an enum by value moves every field out at once. The value is
consumed without its destructor, and the code that unpacks it is responsible for every field (*since 0.0.6*).

```oof
struct Guarded(i32 id, Leaf a)

impl Guarded {
    @implicit pub u0 drop(Self self) { io::println(f"{self.id} {self.a.id}") }
}

g := Guarded(1, Leaf(10))
x := g.a        // error: cannot move the field `a` out of a `Guarded`: the destructor of `Guarded` reads it
id, a := g      // fine: unpacks `g` entirely (hint of the error above); the destructor of `g` does not run
```

The destroying code still tells the destructor which fields of its receiver are available: a hidden argument with one
bit per field, computed from what the destroying code knows — statically, from the flags the compiler keeps for
fields moved out on some paths only (see [Initialization states](../ownership/init-states.md)). The bookkeeping the
destructor itself performs on its receiver uses the bits: on entry, the owners in the receiver become
[ownership roots](ownership-forest.md) (`o`), but only those in available fields — a moved-out field still holds the
owner of an object that lives on elsewhere, or has been destroyed already. Passing the availability as an argument,
rather than storing it with the object or in its metadata, costs nothing for values
that are destroyed completely.

The receiver of an `@implicit` destructor is a copy of the destroyed value, whose fields are destroyed after the
destructor returns. The destructor may therefore take only optional fields out of `self` (*since 0.0.5*): a second
hidden argument, the address of the destroyed value, lets the taken field be set to `none` there too, so that it is
not destroyed a second time. Moving a non-optional field out of `self`, moving `self` as a whole (*since 0.0.6*:
its parts would be destroyed twice, or the destructor would run again on the moved value), or declaring the receiver
`mut`, is a compile error (an explicit destructor consumes its receiver and has none of these restrictions). The
destructor uses `self` in place — it reads its fields and links to it (`match &self { .. }`) — or takes it apart
entirely by [unpacking](../expr/blocks.md#unpacking) it (`l, t := self`, or `match self { E::A(l) => .. }`): it then
owns every field and disposes of each itself (also a non-optional linear field), and the destruction finds the
destroyed value consumed, so nothing is destroyed twice and the destructor does not run again (*since 0.0.6*).

The copy ends when the destructor returns. A link into it (`&self.room`, to a field stored in the value itself) that
the destructor stores where it outlives the destructor would dangle, so the end of a destructor that links into
`self` is a lifetime check on the copy, like the end of any variable that links point into (`L`; usually proven).

Unpacking takes the value out of the destruction group while the other destructors of the group still run and may
follow links into the group. Two rules keep that safe, both without a new runtime check:

- **The value's storage is unreachable.** A destructor may unpack `self` only if no link that the other
  destructors could follow can point into the storage of a value of its type. A link creation counts if its target
  lies in a storage root that can hold such a value and overlaps it (a link to the value, to a part of it, or to
  something containing it), and if the link may be *stored* — in a field or element reached through a dereference
  (a heap object, the target of a link), in a global, in a local whose type has a destructor, or in an argument of a
  function that may keep it — or if it is created in code that may run during a destruction (destructors, `context`
  blocks, and the functions they call). Links that ordinary code keeps in link variables or temporaries, passes to
  functions that do not keep them, or uses as method receivers do not count (*since 0.0.9*; until then every link
  creation counted): no destructor can read them, and one still alive when the value is destroyed fails its
  lifetime check as usual. Otherwise the unpacking is a compile error (``the destructor of `Holder` cannot unpack
  `self`: values of `Holder` may be linked``), labelling a link that could reach it and why it counts; the hint
  proposes keeping such links out of those places, taking optional fields instead, or an explicit destructor. So the
  emptied value is never observed.

  ```oof
  struct Vector[T](#own T buf, usize len, usize cap)
  impl Vector[T] {
      // ..
      @implicit pub u0 drop(Self self) {
          buf, .. := self
          unsafe heap::dealloc(buf)
      }
  }

  mut v := Vector[u32]::empty()
  v.push(1)                     // fine: the receiver link `&mut v` is not stored
  r := &v                       // fine: a link variable
  h := new Watcher(some(&v))    // error: stored in a heap object (`Watcher` has a destructor that reads the link)
  ```

- **The objects it owns keep their checks.** The objects the value owns (through owners) live on in the
  destructor's bindings, which destroy them, each with its lifetime check, when they end. A link into such an object
  from another member of the group makes that check fail (a reported runtime check, or a compile error where the
  analysis proves it), exactly as for any other destruction of a linked object.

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
storage ends too, whatever remains of its value. If links into the variable may exist (it has metadata), its
storage takes part in step 3 even if the variable was moved out completely or in part, or was never fully
initialized, and even if the remaining parts need no destruction at all:

```oof
struct S(i32 a, *Leaf b)
@copy
struct Holder(?&i32 r)

u0 escape(&mut Holder h) {
    s := S(1, new Leaf(2))
    h.r = some(&s.a)
    x := s.b        // partially moves `s`; `s.a` needs no destruction
}   // `x` is destroyed, then the storage of `s` is checked: `h.r` still links into it, check L fails
```

## Stack usage

Destroying a value takes stack space bounded by its type, never proportional to the data (*since 0.0.6*): a list of
millions of nodes, a degenerate tree or a deep chain of growable arrays is destroyed without a stack overflow. For a
recursive type (one that can contain a value of itself through owners or growable arrays), the destruction does not
descend into the objects such a value owns with nested calls; it keeps them on a work list of the running thread
and processes them one after the other. The protocol above is unchanged: destructors still run each object before
the objects it owns, fields in declaration order and elements in index order, and every lifetime check is performed
as before. The work list needs no memory of its own while at most a few dozen objects are pending (always for lists,
and for trees with up to a few dozen pending subtrees); beyond that it grows on the heap, and the memory is released
when the destruction ends. The runtime checks that visit everything a value owns (the ownership checks and their
bookkeeping, the isolation check of a context, the test `owns`) work the same way.

Chains, objects whose only recursive part is a single owner of an object of their own type (the nodes of a list),
need no work list at all: releasing their links, their lifetime checks, freeing them and the descents of the
ownership checks follow the chain in a loop, one object after the other in the same order as before (*since
0.0.9*). Running their destructors still uses the work list, which keeps the order of the protocol for fields
declared after the owner.

Only the destruction itself is bounded: a destructor that destroys values of its own (for example one that unpacks
its receiver and destroys the parts it takes) runs a complete destruction nested inside the current one, like any
other function call.

## Cost

When the compiler can prove that no link from outside a group can exist at the time of destruction, steps 2 and 3
require no runtime work for the corresponding storage. Otherwise step 3 is a lifetime check listed in the
[instrumentation report](report.md).
