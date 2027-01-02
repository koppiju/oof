# Object lifecycle

A value is created by a constructor and destroyed when its owner goes away. A type can run code of its own at that
moment: its *destructor* closes a file, gives back a lock or writes a last line. This program shows when that happens:

```oof
use std.io

struct Guest([char] name)

impl Guest {
    @implicit pub u0 drop(Self self) { io::println(f"{self.name} leaves") }
}

u8 main() {
    ada := Guest("Ada")
    {
        alan := Guest("Alan")
        io::println(f"{ada.name} meets {alan.name}")
    }                                                    // `alan` ends here
    io::println("the party goes on")
    0
}                                                        // `ada` ends here
```

```text
Ada meets Alan
Alan leaves
the party goes on
Ada leaves
```

## Construction

Every struct has a constructor that takes its fields in order, `T(a, b)`, or by name, `T(x: a, y: b)`. Outside of its
module, it can be called only if all fields are `pub` (see [Visibility](../items/visibility.md#construction)). A type
can have further constructors, functions named `init` (see
[Structs](../items/structs.md#user-defined-constructors)).

A constructor gives a complete value or, if it can fail, none. There are no half-created objects.

`new T(..)` creates the value on the heap and gives an owner `*T`.

## Destruction

A value is destroyed

- when the variable that holds it goes out of scope: at the end of its block, or when the block is left by `return`,
  `break`, `continue` or an error,
- when its place gets a new value,
- together with the value it is a part of,
- when it is the operand of `discard`.

First its destructor runs, if it has one, and then its fields are destroyed in the order of their declaration. When an
owner is destroyed, so is its object, and the memory is freed. What has moved away is skipped.

Copy types have no destruction.

**Order.** Variables are destroyed in the reverse order of their declaration, fields in the order of their declaration
and elements from first to last. If several objects are destroyed together, first all their destructors run, each one
before those of the objects it owns. Only then is their memory freed. So a destructor can still follow links between
these objects. The details are described in [Destruction](../hbc/destruction.md).

**Overwriting.** `p = e` happens in three steps (since 0.0.10):

1. `e` is evaluated,
2. the new value is stored in `p`,
3. the old value is destroyed.

So the destructor of the old value already sees the new value in `p`, never a half-destroyed one. The
[condition](../conditions.md) of `p` is checked before step 3, so it holds when the destructor runs:

```oof
use std.io

struct Lamp(i32 id, ?&Room room)
struct Room(Lamp lamp)

impl Lamp {
    @implicit pub u0 drop(Self self) {
        if some(r) = self.room { io::println(f"lamp {self.id} goes, room has lamp {r.lamp.id}") }
    }
}

u8 main() {
    room := new Room(Lamp(1, none))
    room.lamp.room = some(&*room)
    room.lamp = Lamp(2, none)                            // prints when lamp 1 goes
    io::println("done")
    0
}
```

```text
lamp 1 goes, room has lamp 2
done
```

A [joint assignment](../expr/operators.md#joint-assignment) `p, q = e, f` stores all new values first, and then
destroys the old values that run a destructor, in the order of the places. No destructor runs while only some of the
places hold their new values. An old value without a destructor gives its memory back when its place is written, or
after the old values before it if one of them waits for the end: in `d, c = D(2, none), new K(7)`, the old `d`, whose
destructor uses a link into the old `c`, is destroyed first. If the same place is written twice (`a[i], a[i] = x, y`), the first new value is an old value too:
it is destroyed after the last write, and `a[i]` holds `y`.

## Destructors

A destructor is a function `u0 drop(Self self)` in an `impl` block of the type. If a type has none, its fields are
simply destroyed.

There are two kinds of move types:

- Values of an **affine** type are destroyed by the language when they are no longer needed. This is the normal case.
- Values of a **linear** type are *never* destroyed by the language. The program must use them up, by passing them to a
  function that takes them by value. Forgetting one is a compile error. This is for things that need a decision at the
  end, such as a transaction that must be committed or cancelled.

What a type is depends on its declaration:

| Declaration | Type | Its values end |
|---|---|---|
| `struct T(..)` whose fields can all be copied | copied | without destruction ([Copy](copy-move.md#copy)) |
| `struct T(..)` with other fields, `@affine struct T(..)` | affine | anywhere |
| ... with `@implicit pub u0 drop(Self self) { .. }` | affine | anywhere; the destructor runs |
| `@linear struct T(..)`, with or without `u0 drop(Self self) { .. }` | linear | when `x->drop()` or another consuming function is called |
| `@linear(R) struct T[R](..)` | linear if `R` is | see [Structs](../items/structs.md#linear-through-a-type-parameter) |

Enums work in the same way. A linear type can also name a method that runs when an error leaves a function (see
[Error-path destructors](../errors.md#error-path-destructors)).

```oof,error
use std.io

@linear
struct Ticket(u32 seat)

impl Ticket {
    pub u0 redeem(Self t) {
        io::println(f"seat {t.seat}")
        t->drop()                                      // ends the ticket
    }
    pub u0 refund(Self t) {
        io::println("money back")
        t->drop()
    }
}

u0 enter(u1 early) {
    t := Ticket(7)
    if early { t->redeem() } else { t->refund() }      // used up on both paths
}

u0 lose() {
    t := Ticket(8)              // error: `t` is neither redeemed nor refunded
}
```

```text
error: value of linear type `Ticket` must be consumed: call `Ticket::redeem`, `Ticket::refund` or `Ticket::drop`
```

The arrow in `t->redeem()` shows that the call takes the value (see [Move calls](../expr/calls.md#move-calls)).

**Rules for the destructors of affine types:**

- They are declared `@implicit pub`, because every module can end a value.
- They cannot be called. `discard x` destroys a value early.
- They cannot take fields out of `self`, except optional ones, which are `none` afterwards. The other fields are
  destroyed after the destructor.

**Rules for linear types:**

- A value must be used up on every path. If one path is missing, the error points to the branch. Reading a field
  does not use the value up.
- A linear type always has a `drop`. If none is written, the compiler provides one that destroys the fields. It is
  visible only in the module of the type, so other modules need a function of the module to end a value. A `drop` of a
  linear type cannot be `pub`.
- Taking a value apart, as in `a, b := value`, uses it up as well, and no destructor runs (see
  [Unpacking](../expr/blocks.md#unpacking)).
- An optional that is `none` holds no value, so nothing is forgotten. After `if some(t) = o { t->redeem() }`, `o` may go
  out of scope.

### Arrays of linear elements

A growable array of linear values, such as `[Future[u32]]`, can only be destroyed when it is empty. The compiler must
be able to see that. It knows that an array is empty

- after `new [T]`,
- after a loop `for x in a { .. }`, which takes all elements,
- after `pop` has returned `none`, as at the end of `while some(x) = a.pop() { .. }`,
- after a test, as in `if a.len == 0 { .. }`,

as long as the array is not changed again. This includes the destructors that run when the array is destroyed: the
destructor of another variable of the same scope must not be able to add an element through a link.

```oof
use std.io
use std.thread

u8 main() {
    mut futures := new [Future[u32]]
    for i in 0..4u32 { futures.push(thread::spawn { i * i }) }
    mut total := 0u32
    for f in futures { total += f->join() }          // takes every future out

    mut more := new [thread::spawn { 1u32 }, thread::spawn { 2u32 }]
    while some(f) = more.pop() { total += f->join() }
    io::println(f"{total}")
    0
}
```

```text
17
```

Otherwise the program is rejected:

```oof,error
use std.thread

u8 main() {
    futures := new [thread::spawn { 1u32 }]
    futures.len as u8
}                                // error: the future is still in the array
```

`drain` does the same as the loop with a function. It consumes the array and calls the function for every element, in
order:

```oof
use std.io

@linear
struct Ticket(u32 id)

impl Ticket {
    pub u0 give_back(Self self) {
        io::println(f"ticket {self.id}")
        Self::drop(self)
    }
}

u8 main() {
    tickets := new [Ticket(1), Ticket(2)]
    tickets->drain((t) => t->give_back())
    0
}
```

```text
ticket 1
ticket 2
```

The function cannot fail, since nobody would consume the elements after an error. It has to handle its errors itself, as in
`files->drain((f) => { f->try_close() catch {} })`. To stop at an error, use the loop with `pop`, which leaves the other
elements in the array.

If another function has emptied the array, the compiler does not know it. End the array with `free`. It requires that the
array is empty, and the program checks this when it runs:

```oof
use std.thread

u0 join_all(&mut [Future[u32]] futures) {
    while some(f) = futures.pop() { discard f->join() }
}

u8 main() {
    mut futures := new [thread::spawn { 1u32 }]
    join_all(&mut futures)
    futures->free()
    0
}
```

If the array must live on, state that it is empty with [`assume`](../hbc/assume.md): `assume futures.len == 0`.

An array in a field of a struct cannot be proven empty. Declare the field optional and take the array out before the
struct ends, for example in its destructor (see [Affine structs](../items/structs.md#affine-structs)).
