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
payload is gone. The same holds for the payload of an enum. So a link into such a payload is allowed only as long as
the value keeps its variant: while the link may still be used, no write of a value of the optional's type (or of a
type holding it inline) may happen that could reach the linked value, not even in a function called meanwhile. The
compiler judges this by types; a write is known to miss the linked value only if it writes a local variable that no
link was taken of yet, or if it starts a task that is given nothing holding such a value (see
[Matching a link](../expr/match.md#matching-a-link) for the details).

```oof,error
# use std.io
struct Point(i32 x, i32 y)

# u8 main() {
mut ?Point p = some(Point(1, 2))
r := &p?!
p = none                // error: `r` links into the payload of `p` and is used below
#     io::println(f"{r.x}")
#     0
# }
```

Moving an owner does not move what it owns: after `t := change(s)`, a link into an element of the array in `s` leads
into `t`, so an assignment to that element inside `change` counts as well. A link that a function returns is in use until
the function has ended, which includes the destructors of its local variables and parameters.

A link ends at its last use, so the program is accepted once `r` is used before the assignment. If the link must
outlive such a write, there are two ways out: link to the optional itself (`&p`, of type `&?Point`) and look into it
when needed, or put the payload on the heap: the target of a `?*Point` is an object of its own, and a link to it is
judged like any link into an owned object.

The rule covers every link into the payload, however it is made: `&p?!.x`, the elements a `for` loop links to or
copies in place (`for x in &p?!.items`, `for x in p?!.items`), an array in the payload passed where a slice is
expected, and the links the compiler makes on its own, for the receiver of a method call, an operand of an operator or
a value in a format string. `io::println(f"{p?!}")` is fine: the derived `Fmt` cannot write `p`. A user `Fmt` that
writes `p` (through a global, say) is rejected at the call. The elements of a growable array in the payload lie in the
array's buffer; a link to them is judged like any link into owned storage. Moving a value of a move type out of a part of
the payload (`x := p?!.name`) takes the whole payload first and leaves `p` as `none` (see
[Transfers](../ownership/copy-move.md)).
