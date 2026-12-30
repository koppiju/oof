# Address stability

A link points to a fixed address. Storage that a link points into must therefore not be *moved* or *re-purposed*
while the link exists.

- **Heap objects never move.** Moving an owner moves the handle, not the object.
- **Local variables never move** during their lifetime.
- **Growable array buffers** move when they grow beyond their capacity. An operation that may reallocate a buffer
  (`push`, `reserve`, `insert`, ...) requires that no link points into the buffer. The compiler proves this or inserts a
  **relocation check** (the buffer's link count must be zero); otherwise the program panics before reallocating.

  ```oof
  mut v := new [u32]
  v.push(1)
  &u32 first = &v[0]
  v.push(2)               // error: may reallocate while 'first' links into the buffer
  io::println(f"{*first}")
  ```

  A link that is used after the operation (or after a call that may perform it on the array) on every path is a
  compile error (D236, *preview*); where
  the compiler cannot tell, the relocation check stays (see
  [Relocation checks](runtime-checks.md#relocation-checks)).

- **Removing elements** from a growable array (`pop`, `remove`, `truncate`, `clear`) de-initializes the storage of the
  removed elements, and `remove` shifts the following ones. These operations are subject to the same rule and the same
  check as reallocation. The check is coarse — any link into the buffer makes it fail, even a link to an element that
  is not removed — so code that keeps links into a buffer while shrinking it should keep indices instead.

- **Inline optional and enum payloads are re-purposed** when the optional is set to `none` or the enum to another
  variant. A link into such a payload is therefore allowed only as long as the value keeps its variant (*since
  0.0.9*): while the link may still be used, no write of a value of the optional's type (or of a type holding it
  inline) may happen that could reach the linked value, not even in a function called meanwhile. The compiler judges
  this by types; a write is known to miss the linked value only if it writes a local variable that no link was ever
  taken of, or if it starts a task that is given nothing holding such a value (see
  [Links into a payload beyond the arm](../expr/match.md#links-into-a-payload-beyond-the-arm) for the details):

  ```oof
  mut ?Point p = some(Point(1, 2))
  r := &p?!
  p = none                // error: `r` links into the payload of `p` and is used below
  io::println(f"{r.x}")
  ```

  A link ends at its last use, so the program is accepted once `r` is used before the assignment. If the link must
  outlive such a write, link to the optional itself (`&p`, type `&?Point`) and look into it when needed, or store
  the payload behind an owner (`?*Point`), whose target is a separate, stable heap object. The rule covers every link
  into an inline payload: to fields of it, elements of an array in it, and slices of such an array (`&p?!.x`,
  `&a?![0..2]`), also when the link is created implicitly: for a method receiver, an operand of an operator, a value
  in a format string, or the elements a `for` loop links to or copies in place (`for x in &p?!.items`,
  `for x in p?!.items`). Elements of a growable array or a slice held in the payload lie in other storage; a link to
  them is judged like any link into owned storage. Moving a value of a move type out of a part of the payload
  (`x := p?!.name`) takes the whole payload first and leaves `p` as `none` (see
  [Transfers](../ownership/copy-move.md)). Payloads of enums are not places at all: they are reached only by patterns, which never bind links to
  them (an owner in a payload matched through a link is bound as a link to the owner's *target*).

Replacing the *value* of a place does not move it: assigning a new `Point` to a field that a link points to is
allowed, and the link observes the new value. If the old value owned heap objects, their destruction is subject to the
lifetime rule as usual.
