# Copy, move and clone

## Transfers

A *transfer* of a value happens when it is used to initialize or assign a place, passed as an argument, returned,
or stored into an aggregate:

```oof
T b = a         // transfer from a to b
f(a)            // transfer from a to f's parameter
return a        // transfer to the caller
```

Which types are copy types is fixed by their declarations: primitive types, links, and the
[structs](../items/structs.md) and [enums](../items/enums.md) declared `@copy` are copied; owners, buffers, futures and
all other structs and enums are moved.

- If the value's type is a **copy type**, the transfer copies the bits; `a` remains usable.
- If the type is a **move type**, the transfer moves the value; afterwards `a` is *moved-out*. Using a moved-out place
  is a compile error. A moved-out variable declared `mut` can be assigned a new value, which makes it usable again; an immutable
  variable is initialized at most once and stays unusable after it has been moved out.
  The operands of one expression are transferred one after the other, left to right, so a move type cannot be
  used twice in it either: `[x, x]`, `new [x, x]`, `Pair(x, x)` and `f(x, x)` are errors (the second `x` is a use
  after the move).
- If `a` is a place of an **optional** move type, the transfer leaves `a` holding `none` instead of moved-out.

Moving out of a part of an aggregate (`T x = s.f`) is allowed for places whose state the compiler tracks: fields
reached from a local variable through fields and owners. The aggregate is then *partially moved*: the field may not
be used until it is assigned again, and the aggregate as a whole cannot be used, but its other fields can.

Moving out of the target of an owner (`T x = *o`, `T x = o.f`, or a `match *o` whose bindings move payload fields)
works the same way, also for a read-only owner `*T`, whose parts stay frozen when they are moved out (see
[Frozen values](../types/indirection.md#frozen-values)): the target is (partially) moved-out, and so is the owner as a
whole. When the owner is destroyed — at the end of its scope or when it is overwritten — the parts of the target that
are still initialized are destroyed, and the allocation itself is freed. Freeing it is subject to the
[lifetime check](../hbc/lifetime.md) like any destruction: a link into the allocation that is still alive at that
point is an error (see [Destruction](../hbc/destruction.md#partially-moved-objects)).

A part of the payload of an **optional** cannot move out on its own either: `x := (o?!).f` takes the whole payload out
first and leaves `o` as `none`. The parts that do not move are destroyed at the end of the statement.

Moving out of the target of an **optional owner** (`T x = *o?!`, `a, b := *o?!`, `x := (*o?!).f`) takes the owner out
of the optional first, which leaves `o` holding `none` (wherever `o` is: a variable, a field, the target of another
owner, or a place reached through a mutable link, where taking an optional is allowed). The move then works as for a
plain owner: the rest of the target is destroyed and the allocation freed when the moved-out owner ends, at the end of
the statement.

The same holds for a part of an inline payload (*since 0.0.9*): if a part of the payload of an optional moves out, as
in `x := o?!.a`, the payload itself is taken first: `o` is `none` afterwards, and the other parts of the payload are
destroyed when the statement that moves the part ends. Without this, the optional would still hold its payload, with
a hole where the part was. Copying a field (`n := o?!.n`) takes nothing. A pattern that moves a payload field out of
an enum inside an optional takes the optional the same way: after `if some(W(inner)) = o { .. }`, `o` is `none`, and
the other fields of the variant are destroyed where the pattern binds. A payload whose type has a destructor is
judged like a variable of that type: the destructor runs on the rest, and a field it reads cannot be moved out (see
[Destruction](../hbc/destruction.md#partially-moved-objects)). Parts of an element of a growable array cannot move
out (the array would hold an element without a value), unless the element is itself an optional, which is taken.

### Moves out of linked places

The compiler tracks the moved-out state of a place, but not of the links that may point to it. A link to a moved-out
place — or to a place containing it, from which the moved-out part is reached through fields and owners — would see
moved-out memory, and overwriting or destroying the value through the link would destroy the moved value a second
time. Moving a value out of a tracked place (a *move*, not a copy, and not a move out of an optional, which leaves `none`)
therefore requires that no link can reach the place:

- **links into the local's frame**: if a link is created anywhere in the function to the moved-out place, a part of
  it or a place containing it (`&mut s` or `&s.f` before `x := s.f`; not `&s.g`), the frame storage of the local is
  [lifetime checked](../hbc/lifetime.md) before the move;
- **links into heap objects**: the target of every owner on the place's path (`*o` for `T x = *o` and `x := o.f`;
  `*o` and `*o.p` for `x := o.p.f`) is lifetime checked before the move. This check is per object: a link to
  another field of the same object fails it as well.

The check is the lifetime check `L` of a destruction (the storage is not destroyed, but it must not be linked to): it
is a compile error where the compiler can show that a link definitely still points into the storage, or where a
link variable that may point into it is used after the move (*since 0.0.6*, see
[How long a link lives](../hbc/lifetime.md#how-long-a-link-lives)); it is eliminated where hybrid borrow checking
proves that no link can, and a reported runtime check otherwise. A link variable that is not used after the move
has ended at its last use and does not count.

```oof
mut s := S(1, new Leaf(2))
&mut S r = &mut s
x := s.leaf             // error: lifetime check always fails, 'r' still links into 's'
io::println(f"{r.leaf.v}")
```

A `lock` block links its binding to the locked place, so moving the locked place (or a part of it) inside the block
is a compile error.

Places reached through a link are not tracked statically, so moving out of them is restricted:

- Nothing can be moved out of a place reached through an **immutable** link (`&T`, `[]T`), not even an optional:
  `?*Node t = *s` with `s: &?*Node` and `x := r.f` with `r: &T` and a move-type field `f` are compile errors. Link
  to the value instead. Everything reached through an immutable link is frozen, so this also applies to places
  reached through owners behind an immutable link (`r.child.f`), to places reached through a read-only owner `*U`
  behind any link (`m.child.f` with `m: &mut T` and `child: *U`), and to places behind a `&mut` link stored in a
  frozen value (`r.cursor.f` with `r: &T` and `cursor: &mut U`; *since 0.0.6*).
- An **optional** place reached through a mutable link can be moved out of; it is left holding `none`.
- A **whole non-optional value** cannot be moved out through a link at all (`T x = *r` with `r: &mut T`): the place
  would be left moved-out where the compiler cannot see it. Use `replace` or `swap` (below) to exchange it for a
  new value.
- Neither can a **non-optional field** of an object reached through a link (`*Leaf l = r.leaf` with
  `r: &mut Box`): the object would be left without a value in the field while its owner and other links still reach
  it. Declare the field optional (`?*Leaf`) and take its value, which leaves `none`, or exchange it with `replace`
  or `swap`. *Since 0.0.6*; until 0.0.5 such a move was allowed, and the field's availability was tracked at run
  time by the initialization checks `I`.

Elements of arrays and buffers cannot be moved out by indexing (`a[i]` is a place that can only be copied, linked to
or assigned), except that optional elements can be moved out (leaving `none`). Use `swap`, `replace` or a consuming loop
instead.

## Copy

Every struct and enum declared `@copy` implements the `Copy` trait: its fields must be copy types, and it cannot have
a destructor. A struct or enum without `@copy` never implements `Copy`, even if all its fields are copy types; leaving
out `@copy` is how values are made unique (a handle, a ticket). `Copy` cannot be implemented by hand (see
[Traits](../items/traits.md#copy)).

```oof
@copy
struct Point(i32 x, i32 y)
struct Ticket(u32 id)

p := Point(1, 2)
q := p                  // copy: `p` stays usable
t := Ticket(7)
u := t                  // move: `t` is moved-out
v := t                  // error: use of moved value `t`
```

## Clone

`Clone` represents explicit, possibly expensive duplication (`x.clone()`), for example of an owner together with its
target. Copy types are always `Clone`. A struct without `@copy` gets a field-wise implementation with
[`@impl(Clone)`](../items/traits.md#compiler-implemented-traits), or implements `Clone` with an `impl` block.

## Explicit moves and swaps

```oof
T old = replace(&mut place, new_value)    // returns the previous value
swap(&mut a, &mut b)
discard f()                               // evaluates and destroys the result
```
