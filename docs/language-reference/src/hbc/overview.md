# Overview

## The model in brief

1. **Every value has one owner.** A heap object belongs to an *owner*, a value of type `*mut T` (or `*T`, which only
   allows reading). An owner can be moved, but not copied. When it goes away, so does the object.
2. **Links are free.** A *link* `&T` or `&mut T` refers to a value without owning it. Links can be copied and stored
   anywhere. Several `&mut` links to the same object may exist, and objects may link to each other in a circle.
3. **Links never dangle.** An object cannot be destroyed or moved in memory while a link to it exists. The compiler
   proves this where it can. Elsewhere the program counts the links to an object and looks at the count before it
   destroys the object.
4. **Access is exclusive where it matters.** Single reads and writes are short and cannot disturb each other. Code
   that needs a value for itself for longer says so with a `lock` block.
5. **Nothing is hidden.** The compiler reports every check that remains, with the reason and a hint how to avoid it.

## An example

In a doubly linked list, every node owns the next one and links back to the previous one:

```oof
use std.io

struct Node(
    i32 value,
    ?*mut Node next,    // owner of the next node
    ?&mut Node prev,    // link to the previous node
)

u0 push_front(&mut ?*mut Node head, i32 value) {
    node := new Node(value, none, none)
    if some(old) = *head {            // takes the old first node out of `head`
        old.prev = some(&mut *node)   // it links back to the new node ...
        node.next = some(old)         // ... which now owns it
    }
    *head = some(node)
}

u8 main() {
    mut ?*mut Node head = none
    push_front(&mut head, 1)
    push_front(&mut head, 2)
    if some(first) = &head { io::println(f"{first.value}") }
    0
}   // the nodes are destroyed together, so their links to each other do no harm
```

```text
2
```

There is no `unsafe` code and no annotation, and the compiler proves everything about this program: it runs without a
single check. The last line of its report says so:

```console
0 checks, 0 bookkeeping operations, 0 unsafe contexts, in 0 functions; 14 of 14 runtime operations eliminated statically
```

## An example with a check

Not every program is safe for a reason that the compiler can see, and not every program is safe. Here, players of a
team can link to each other, and a player leaves the team:

```oof,panic
use std.io

struct Player([char] name, ?&Player rival)
struct Team([*mut Player] players)

u0 leave(&mut Team team, usize i: i < team.players.len) {
    discard team.players.swap_remove(i)      // destroys the player
}

u8 main() {
    ada := new Player("Ada", none)
    mut team := Team(new [*mut Player])
    team.players.push(new Player("Bob", some(&*ada)))   // Bob links to Ada
    team.players.push(ada)
    leave(&mut team, 1)                      // panics: Bob still links to Ada
    io::println("this is never printed")
    0
}
```

```text
panic: runtime check L0001 in leave failed: the object is destroyed or relocated while links to it still exist
```

Whether a player may leave depends on the data, not on the code of `leave`. So the compiler keeps a check there: before
the player is destroyed, the program tests that nobody links to it. In C, Bob would now point to freed memory. In oof,
the program stops at the mistake, and the message names the check, which the [report](report.md) explains.

There are several ways to repair the program: clear Bob's link before Ada leaves, store the number of the rival instead
of a link, or test in `leave` [whether a link exists](assume.md#memory-predicates) and refuse.

## What the model does not do

- A link does not keep an object alive. Destroying an object that is still linked is an error; the destruction is not
  put off until the last link is gone.
- A failed check ends the program. Hybrid borrow checking guarantees that a program never does something unsafe, not
  that it never stops.
- The guarantee is about safe code. Code in [`unsafe` blocks](../unsafe.md) must follow the rules itself.
