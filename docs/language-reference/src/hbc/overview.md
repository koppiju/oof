# Overview

*This section is informative.*

## The model in brief

1. **Every value has one owner.** Heap objects are owned through owners `*mut T` (or `*T`, read-only); ownership
   can be moved but never duplicated, and an object can never own itself, directly or indirectly.
2. **Links are free to alias.** A link `&T` / `&mut T` can be stored anywhere, copied freely, and links may form
   cycles. Any number of `&mut` links to the same object may exist.
3. **Links never dangle.** An object cannot be destroyed or moved in memory while a link to it exists. The compiler
   proves this where it can; elsewhere it counts the links to the object and checks the count when the object is
   about to be destroyed. A failed check stops the program *before* anything unsafe happens.
4. **Access is exclusive where it matters.** Reads and writes are short and never overlap. Code that needs exclusive
   access to an object across a longer stretch of code — for instance while calling back into unknown code — says
   so with a `lock` block, and conflicting accesses are rejected or checked.
5. **Nothing is hidden.** Every check the compiler inserts appears in the instrumentation report, with the reason
   why it could not be proven and a hint how to change the program so that it can.

## An example

```oof
struct Node(
    i32 value,
    ?*mut Node next,    // owner of the next node (which may be changed through it)
    ?&mut Node prev,    // link to the previous node
)

u0 push_front(&mut ?*mut Node head, i32 value) {
    mut node := new Node(value, none, none)
    if some(mut old) = *head {        // moves the old first node out of head (head is none now)
        old.prev = some(&mut *node)   // stored link: counted
        node.next = some(old)         // ownership move into a field: checked for cycles
    }
    *head = some(node)
}
```

A program that builds a list with this function and destroys it in `main` gets a report like

```text
main (list.oof:16)
  L0001  check           lifetime        list.oof:20:1
         destroying `head` at the end of the scope, and the compiler cannot prove that no link still points into it
         What is checked: before the value is destroyed, the program checks at run time that no link still points
           into it; if one does, it stops with a panic instead of leaving a dangling link.
         Why it can't be proven: the field `Node.prev` can hold links into a `Node`, and the compiler does not track
           which object a link points to once it is stored in another object or passed on.
         ...
         Needs: l0001  list.oof:9:20  counts the link stored in `old.prev` so that the check at `list.oof:20` can see it
```

The installation of `old` into `node.next` needs no check: `node` was allocated in this function and no link into it
existed when `old` was installed, so `node` cannot be a descendant of `old`. The stored link must be counted, so that
destroying the predecessor while its successor still links to it is detected. Since nothing in `push_front` destroys
nodes, the function itself contains no *check*, only bookkeeping; the checks appear where nodes are destroyed, and the
report lists the bookkeeping under the checks that need it (since 0.0.7).

## What the model does not do

- Links do not keep objects alive. Destroying an object that is still linked to is an error, not a deferred free.
- Runtime checks do not recover: a failed memory safety check panics. Hybrid borrow checking guarantees that a program
  never *performs* an unsafe operation, not that it never stops.
- The rules apply to safe code. Code in `unsafe` regions must uphold them itself.
