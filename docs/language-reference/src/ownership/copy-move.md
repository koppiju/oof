# Copy, move and clone

What happens to `a` when you write `b = a`? For a number, both variables have the value afterwards. For a file or a
large array, that would be a problem: who closes the file, who frees the memory? So a type is either a *copy type*,
whose values are copied, or a *move type*, whose values have one owner and move from one to the next:

```oof,error
use std.io

@copy
struct Point(i32 x, i32 y)
@affine
struct Ticket(u32 id)

u8 main() {
    p := Point(1, 2)
    q := p                                  // copies: both can be used
    t := Ticket(7)
    u := t                                  // moves: `u` has the ticket now
    io::println(f"{p.x + q.x} {u.id}")
    io::println(f"{t.id}")                  // error: `t` has moved away
    0
}
```

## Transfers

A value is *transferred* when it initializes or is assigned to a variable or field, when it is passed to a function,
and when it is returned. This is the same everywhere:

- A **copy type** is copied. Copy types are numbers, `char`, `u1`, links, and the [structs](../items/structs.md) and
  [enums](../items/enums.md) that hold nothing else ([Copy](#copy)).
- A **move type** moves: owners (`*T`), growable arrays, futures and all other structs and enums. The old place is then
  *moved-out* and cannot be read. If it is `mut`, it can be given a new value.
- An **[optional](../types/optionals.md) place** of a move type is `none` after its value has moved out. It can be used
  further.

An expression is evaluated from left to right, so a value cannot be moved twice in it either: `f(x, x)` and `[x, x]`
are errors for a move type.

### Moving parts

A field can move out of a struct on its own. The other fields can still be used, but not the struct as a whole, until
the field has a new value. This works through owners, too:

```oof
use std.io

struct Person([char] name, [char] city)

u8 main() {
    p := new Person("Ada", "London")
    name := p.name                       // only the name moves
    io::println(f"{name}, {p.city}")     // the city is still there
    0
}                                        // destroys `p.city` and frees the object
```

```text
Ada, London
```

A part of the value inside an *optional* cannot move out on its own, since an optional holds a whole value or none. The
value is taken out first, and then the part moves: after `x := (o?!).name` or `x := (*o?!).name`, `o` is `none`, and the
rest of the value is destroyed. [Moving out of optionals](../types/optionals.md#moving-out-of-optionals) has an example.

### Refilling a moved-out value

A struct whose value has moved out can be filled again field by field. It holds a value as soon as *every* field is
assigned:

```oof
use std.io

struct Node([char] name, u32 id)

u8 main() {
    mut n := Node("a", 1)
    old := n                             // `n` is empty
    n.name = "b"
    n.id = 2                        // every field is assigned: `n` holds a new value
    io::println(f"{old.name} {n.name}")
    0
}
```

```text
a b
```

Until then it cannot be used in any way, and it must be complete at the end of its scope. The error names the fields
that are missing.

### Moves out of linked places

A link to a value that moves away would lead to nothing. So a value cannot move as long as a link to it, to a part of it
or to the value around it is still in use:

```oof,error
use std.io

struct Leaf(u32 v)
struct Tree(u32 id, *Leaf leaf)

u8 main() {
    mut t := Tree(1, new Leaf(2))
    r := &mut t
    leaf := t.leaf                 // error: `r` still links to `t` and is used below
    io::println(f"{r.leaf.v} {leaf.v}")
    0
}
```

A link variable counts only until its last use. Where the compiler cannot tell whether a link exists, it adds a
[lifetime check](../hbc/lifetime.md) `L` before the move.

In a [`lock` block](../concurrency.md#lock-blocks), the locked value cannot move at all.

### Moving through a link

Who holds a link to a value does not own it, so it cannot take the value away and leave a hole:

| Through | Possible |
|---|---|
| `&mut T` | take the value of an optional place (it becomes `none`), or exchange a value with [`replace` or `swap`](#explicit-moves-and-swaps) |
| `&T` | copy only |
| a read-only owner `*T` behind a link | copy only, because it freezes its target (see [Frozen values](../types/indirection.md#frozen-values)) |

```oof,error
struct Leaf(u32 v)
struct Tree(*Leaf leaf, ?*Leaf spare)

*Leaf take(&mut Tree t) {
    if some(l) = t.spare { return l }    // fine: `t.spare` is `none` afterwards
    t.leaf                          // error: the tree would be left without its leaf
}
```

The same holds for elements of arrays. `a[i]` can be copied, linked to and assigned, but not moved out, except for
optional elements. To get elements out of a growable array, use `pop`, `replace`, `swap` or a loop that
[consumes the array](../expr/control-flow.md#for).

## Copy

A struct or enum is a copy type if it can be one: all its fields (or payloads) are copied, it has no
[destructor](lifecycle.md#destructors), and it is not declared `@affine` or `@linear`. Two attributes say what you want:

- **`@copy`** makes sure that it is a copy type. If a field cannot be copied, the declaration is an error that names the
  field. Without the attribute, adding such a field later turns the type into a move type, and the errors appear where
  its values are used. So write `@copy` on the types that other modules use.
- **`@affine`** makes its values move although they could be copied. Use it if a value stands for something that exists
  once, such as the ticket above, or if a copy would be a trap: a copied iterator hands out the same elements again, and
  a copied counter counts on its own. A struct with an `@affine` field moves, too. The attribute also helps a struct with links
  (`&T`) that unsafe code keeps in raw memory: `x := unsafe *slot` copies it, so its links in the slot still count, and
  the program panics when the object they lead to is destroyed. The value of an `@affine` struct is moved out of the slot.

```oof,error
use std.io

struct Color(u8 r, u8 g, u8 b)                  // copied: all fields are numbers
struct Pen(Color color, [char] name)            // moved: `[char]` owns memory

@copy
struct Label(
    Color color,
    [char] text,                                // error: `text` cannot be copied
)

@affine
struct Counter(u32 n)                           // moved, although `u32` could be copied

u8 main() {
    red := Color(255, 0, 0)
    also_red := red
    pen := Pen(red, "marker")
    other := pen
    io::println(f"{also_red.r} {other.name}")
    io::println(f"{pen.color.r} {pen.name}")    // error: `pen` has moved because of its field `name`
    0
}
```

A field that gives write access (`&mut T`, `[]mut T`) or is a raw pointer (`#T`, `#mut T`) can be copied on its own, but its
struct is then only copied if it is declared `@copy`: two values that write to the same place, or free the same memory, should
not come about by accident. This also holds if a type argument brings the pointer in: after `struct Buf(Pair[#mut u8] ends)`, a
`Buf` is moved, although `Pair` itself is declared `@copy`.

For a generic type, the answer depends on the type arguments: after `struct Box[T](T value)`, a `Box[u32]` is copied. A
`Box[[char]]` is moved, and so is a `Box[&mut u32]` or a `Box[#u8]`. `@copy struct Box[T](T value)` allows only copy types for
`T` ([Generic structs](../types/generics.md#generic-structs)).

Whether a type is copied also decides whether an optional is [emptied](#moving-through-a-link): `x := this.slot` leaves `none`
in the slot if the value is moved, but the value stays there if it is copied. If the slot must be empty afterwards, use
[`replace`](#explicit-moves-and-swaps), which empties it for every type: `x := replace(&mut this.slot, none)`. The compiler
[warns](../../compiler-reference/book/warnings.html#type_dependent_move) if this depends on a type parameter, and
[also](../../compiler-reference/book/warnings.html#inferred_copy) if the type is copied without being declared `@copy` and a
function named like `take` returns the value without emptying the slot.

The size makes no difference: a struct with a field `[u8; 4096]` is copied, too, and each copy costs time. Pass a link to it.

`Copy` is also a [trait](../items/traits.md#copy), which generic code can ask for. It cannot be implemented by hand.

## Clone

`x.clone()` creates a second value on purpose, for example a copy of an owner together with its object. This may cost
memory and time, so it is always visible in the program.

Copy types can be cloned as they are. For other structs and enums, [`@impl(Clone)`](../items/traits.md#compiler-implemented-traits)
makes the compiler write a `clone` that clones every field, or the type implements the trait `Clone` itself:

```oof
use std.io

@impl(Clone)
struct Note([char] text)

u8 main() {
    a := Note("milk")
    mut b := a.clone()
    b.text.push('!')
    io::println(f"{a.text} {b.text}")
    0
}
```

```text
milk milk!
```

## Explicit moves and swaps

Two functions that are known in every module exchange values behind links, and `discard` destroys a value early:

```oof
use std.io

struct Box([char] text)

u8 main() {
    mut a := Box("a")
    mut b := Box("b")
    // puts the new value in and gives the old one back
    old := replace(&mut a.text, "new")
    swap(&mut a, &mut b)
    io::println(f"{old} {a.text} {b.text}")
    discard a                              // destroys the value now
    0
}
```

```text
a b new
```
