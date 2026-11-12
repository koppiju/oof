# Owners, links and raw pointers

oof has three kinds of pointers. They differ in what they promise and in who is responsible for the storage they
point to.

| Type | Name | Owns its target | Copyable | May dangle | Usable in safe code |
|---|---|---|---|---|---|
| `*T` | owner | yes | no | never | yes |
| `&T`, `&mut T` | link | no | yes | never | yes |
| `#T`, `#mut T` | raw pointer | no | yes | yes | only dereferenced in `unsafe` |

`&[T]`, `&mut [T]` (slice links) and `*[T]` (growable arrays) are the corresponding types for sequences of elements;
they are described in [Arrays and slices](arrays.md).

## Owners

An owner `*T` is the unique handle to a heap allocation holding a `T`. It is created with `new`:

```oof
p := new Point(1, 2)       // p: *Point
```

- The allocation is destroyed when its owner is destroyed: when the owner goes out of scope, is overwritten,
  or is part of an object that is destroyed.
- Owners are move types. Moving an owner transfers the responsibility for the allocation; the allocation itself stays
  at the same address.
- The target of an owner is part of the owner's value: it is mutable exactly when the owning place is mutable
  (inherited mutability). `mut *Point p` can modify its point and be assigned another owner; through an immutable
  `*Point p` neither is possible. Since an owner is unique, no other owner can observe the difference.
- Every allocation has exactly one owner, and the graph of owners is a forest: an object can never (directly or
  indirectly) own itself. See [The ownership forest](../hbc/ownership-forest.md).

Field access and method calls dereference owners automatically: `p.x` is `(*p).x`.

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

Implicit conversions: `&mut T` converts to `&T`; an owner place of type `*T` converts to a link to its target
(`&T`, or `&mut T` if the owner place is mutable) where a link is expected.

## Raw pointers

A raw pointer `#T` is an address without any guarantee. Raw pointers can be created from links in safe code
(`&a as #Point`), but dereferencing them requires an `unsafe` context. They exist for interfacing with C and for
implementing low-level data structures. See [Unsafe code and FFI](../unsafe.md).
