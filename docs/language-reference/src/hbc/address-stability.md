# Address stability

A link is an address. So the storage it points to must not move, and must not be used for something else, as long as
the link exists. Most storage never moves:

- **Heap objects** stay where they are. Moving an owner moves the pointer, not the object.
- **Local variables** stay where they are until they end.

Two kinds of storage need rules: the elements of growable arrays, and the payloads of optionals and enums.

Assigning a new value to a place does not move the place. A link to it stays valid and sees the new value.

## Growable arrays

A growable array keeps its elements in a buffer. When the buffer is full, `push` and `insert` move the elements to a
larger one. So these operations need that no link points into the buffer. The compiler proves this, reports an error,
or keeps a *relocation check*, which panics before the elements move:

```oof,error
# use std.io
# u8 main() {
mut v := new [u32]
v.push(1)
first := &v[0]
v.push(2)          // error: may move the elements while `first` links to one of them
io::println(f"{*first}")
#     0
# }
```

It is an error if the link is certainly used after the operation. The details are described under
[Relocation checks](runtime-checks.md#relocation-checks).

Operations that remove elements (`pop`, `remove`, `truncate`, `clear`) follow the same rule, since the storage of the
removed elements is given up and the ones behind may be shifted. The check does not look at which element a link points
to: any link into the buffer makes it fail. Code that wants to remember an element while the array changes keeps its
index instead of a link.

A loop that uses up the array (`for x in a` with elements of a move type) removes all elements. It is checked once, before
the first element, also if the array is empty. A link to an object that an element *owns* is no link into the buffer: the
object stays where it is when the element moves.

## Payloads of optionals and enums

The payload of an optional `?T` lies inside the optional. When the optional becomes `none`, or gets another value, the
payload is gone. The same holds for the payload of an enum. So a link to such a payload is not allowed at all:

```oof,error
# use std.io
struct Point(i32 x, i32 y)

# u8 main() {
mut ?Point p = some(Point(1, 2))
r := &p?!               // error: links to the payload inside an optional
#     io::println(f"{r.x}")
#     0
# }
```

There are two ways out. Link to the optional itself (`&p`, of type `&?Point`), or put the payload on the heap: the
target of a `?*Point` is an object of its own, and a link to it is fine.

The rule covers everything inside the payload: its fields, the elements of a fixed-size array in it, and the link that
a method call creates for its receiver. The elements of a growable array in the payload lie in the array's buffer and
may be linked. Patterns follow the same rule: for a payload that owns a heap object, a pattern on a link gives a link
to that object.
