# Owners, links and raw pointers

oof has three kinds of pointers. They differ in what they promise and in who is responsible for the storage they
point to.

| Type | Name | Owns its target | Copyable | May dangle | Usable in safe code |
|---|---|---|---|---|---|
| `*T`, `*mut T` | owner (read-only / mutable target) | yes | no | never | yes |
| `&T`, `&mut T` | link | no | yes | never | yes |
| `#T`, `#mut T` | raw pointer | no | yes | yes | only dereferenced in `unsafe` |

`[]T`, `[]mut T` (slices) and `[T]` (growable arrays) are the corresponding types for sequences of elements;
they are described in [Arrays and slices](arrays.md).

## Owners

An owner is the unique handle to a heap allocation. It is created with `new`. The owner type says whether the
target can be changed through it (*since 0.0.6*; until 0.0.5 the target was mutable exactly when the place holding
the owner was):

- `*mut T` owns a **mutable** target: its fields can be assigned, `&mut` links to it can be created, `mut.` methods
  can be called on it.
- `*T` owns a **read-only** target: the target and everything reached through it is *frozen* (see below).

```oof
p := new Point(1, 2)       // p: *mut Point (`new` creates a mutable object)
p.x = 3                    // ok: the target of a `*mut Point` is mutable
*Point q = new Point(1, 2) // the new owner freezes to `*Point`
q.x = 3                    // error: `q` is the read-only owner `*Point`
```

The mutability of the place holding an owner is independent of the owner type: `mut` on the variable (or field) only
decides whether the owner itself can be replaced.

| Declaration | Reassign `v = new ..` | Change the target `v.x = ..` |
|---|---|---|
| `*T v` | no | no |
| `mut *T v` | yes | no |
| `*mut T v` | no | yes |
| `mut *mut T v` | yes | yes |

- The allocation is destroyed when its owner is destroyed: when the owner goes out of scope, is overwritten,
  or is part of an object that is destroyed.
- Owners are move types. Moving an owner transfers the responsibility for the allocation; the allocation itself stays
  at the same address.
- Every allocation has exactly one owner, and the graph of owners is a forest: an object can never (directly or
  indirectly) own itself. See [The ownership forest](../hbc/ownership-forest.md).
- Owners of shared-mutable storage are written `*smu T` (not `*mut smu T`): such storage is written in `lock` blocks,
  whatever the owner type (see [Concurrency](../concurrency.md)).

Field access and method calls dereference owners automatically: `p.x` is `(*p).x`.

### Frozen values

Freezing is one-way. A `*mut T` converts implicitly to `*T` (and `?*mut T` to `?*T`, see
[Conversions](conversions.md)), but nothing converts a `*T` back to `*mut T`: once frozen, an object stays read-only
until it is destroyed. Freezing is *deep*: a place is frozen if it is reached through a read-only owner `*T`, and
everything stored in a frozen place is read-only too:

- the target of an owner stored in a frozen place is frozen as well, even if the owner has the type `*mut U`: only
  `&U` links can be taken to it. Read through a read-only owner, such a field even has the type `*U`;
- a mutable link or slice stored in a frozen place only reads (*since 0.0.6*, like `& &mut T` in Rust): a `&mut U`
  field read from a frozen place has the type `&U` (`[]mut U` the type `[]U`), and its target is frozen too, so
  nothing reached from a frozen value can be changed;
- the same holds for places reached through an immutable link `&T` or slice `[]T`.

Only two things end a freeze: shared-mutable storage (`*smu T`, `&smu T`), which is written in `lock` blocks
whoever reaches it, and mutable raw pointers (`#mut T`), whose use is `unsafe`.

```oof
copy struct Cursor(&mut i32 pos)

u0 peek(&Cursor c) {
    i32 p = *c.pos         // ok: reading
    *c.pos = 0             // error: it is reached through the link field `pos`, which only reads in a frozen value
}
```

```oof
@affine struct Node(i32 v, ?*mut Node next)

*Node list = new Node(1, some(new Node(2, none)))
list.next?!.v = 3          // error: the second node is owned by a value reached through the read-only owner `*Node`
```

Parts moved out of a frozen value stay frozen: the unique owner of a frozen object may still take it apart (move
fields out, unpack it, match it by value), and every owner that comes out of it has the read-only type. Moving out
of a frozen place follows these rules:

- An owner `*mut U` (or `?*mut U`) moved out of a frozen place is a `*U` (`?*U`):
  `x := list.next` gives `x: ?*Node`. Pattern bindings and unpacked fields work the same way.
- A value that stores mutable owners in another way (a struct with a `*mut U` field, `[*mut U]`, ...) cannot be moved
  out of a frozen place as a whole, since its type cannot say that it is frozen. Move its parts out instead
  (`a, b := *o` or one field at a time), or link to it. In generic code this is checked for each instance.
- Values without owners and mutable links carry no frozenness: a struct of numbers moved out of a frozen place is an
  ordinary value.
- A value that stores mutable links (a copy struct with a `&mut U` field) cannot be copied out of a frozen place as a
  whole either; read its fields (a `&mut U` field reads as `&U`) or unpack it.
- A frozen place reached through a link cannot be moved out of (not even an optional, which would be left `none`),
  also if the last link is a `&mut` link stored in the frozen value: that would change the frozen value.

Frozen values are a step towards sharing read-only data between threads without `smu` storage and locks
(*planned*: a frozen value cannot change, so other contexts may read it without synchronization).

## Links

A link `&T` or `&mut T` refers to a place of type `T` without owning it. Links are created with the address-of
operators:

```oof
mut a := Point(1, 2)
&Point     r = &a          // read authority
&mut Point w = &mut a      // read and write authority (requires a mutable place)
w.x = 10
io::println("%", r.x)      // 10
```

Links are oof's general-purpose references. They can be stored in variables, struct fields, arrays and heap objects,
passed to and returned from functions, and they may form cycles. Any number of links — including any number of
`&mut` links — may point to the same place at the same time.

Links are always valid: the language guarantees that the storage a link points into is neither destroyed nor
relocated while the link exists. A link does not keep its target alive, however. If a program attempts to destroy an
object while links to it still exist, the compiler rejects the program, or — if it cannot decide this statically —
the program panics at run time *before* the object is destroyed. The rules, and the way the compiler reports every
such runtime check, are described in [Memory safety: hybrid borrow checking](../hbc/index.md).

Mutability of the link and of the link variable are independent: `mut &Point r` can be redirected to another point
but cannot modify the point; `&mut Point r` can modify the point but cannot be redirected.

Implicit conversions: `&mut T` converts to `&T`; an owner converts to a link to its target where a link is expected:
any owner to `&T`, and a `*mut T` that is not frozen also to `&mut T`.

## Raw pointers

A raw pointer `#T` is an address without any guarantee. Raw pointers can be created from links in safe code
(`&a as #Point`), but dereferencing them requires an `unsafe` context. They exist for interfacing with C and for
implementing low-level data structures. See [Unsafe code and FFI](../unsafe.md).
