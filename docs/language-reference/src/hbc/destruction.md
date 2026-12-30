# Destruction

When a value goes away, everything it owns goes away with it. Objects that link to each other are often destroyed at
the same time: the nodes of a doubly linked list, or a tree whose children link to their parent. One at a time, none of
them could be destroyed first, because another one still links to it ([Lifetime protection](lifetime.md)). So oof
destroys them together, as a **group**:

```oof
use std.io

struct Person([char] name, ?&Person friend)
impl Person {
    @implicit pub u0 drop(Self self) {
        if some(f) = self.friend { io::println(f"{self.name} leaves {f.name}") }
    }
}

u8 main() {
    ada := new Person("Ada", none)
    alan := new Person("Alan", none)
    ada.friend = some(&*alan)
    alan.friend = some(&*ada)
    0
}   // both are destroyed together
```

```text
Alan leaves Ada
Ada leaves Alan
```

Both [destructors](../ownership/lifecycle.md#destructors) can still use the other person, because no storage is given
back before all destructors have run.

## Destruction groups

- At the end of a scope, all local variables of the scope that still hold a value form one group, with everything they
  own.
- If `return`, `break`, `continue` or an error leaves several scopes at once, their variables form one group too, with
  those of the innermost scope destroyed first. A `lock` block is left on its own, like at its normal end: the variables
  in it are destroyed, then its lock or view is released, then the variables around it are destroyed.
- If an owner is overwritten or destroyed on its own, the object it owns forms a group, with everything that object
  owns.

Objects that a group only links to are not part of it.

## The protocol

1. **Destructors run.** All destructors of the group run: variables in reverse order of their declaration, each object
   before the objects it owns, fields in the order of their declaration, elements by increasing index. All storage of
   the group is still valid, so destructors may follow links to other members, and change them.
2. **Links end.** All links stored in the group are released.
3. **The check.** No link from outside may point into the group now. The compiler proves this, or the program checks it
   and panics. Nothing has been freed yet.
4. **Storage is freed.**

Links between members of the group are gone before the check, so they never stand in the way.

**Destructors must not change who owns what in the group.** While the destructors run, do not move an owner into or
out of another member of the group, and do not overwrite one. Otherwise a destructor could run twice for an object,
or not at all. The [frozen check](#frozen-storage) stops the program at such a change, with the exceptions listed there.

**`sync` objects** are checked twice. Another thread could be inside a `lock` block on such an object, while a
destructor changes the object. So before step 1, the program also checks that only links from the group itself point to
it. A `sync` object that another `sync` object of the group links to fails this check.

## Partially moved objects

If a field was moved out of an object, the object is still destroyed at its end, without this field. Its destructor
runs as well:

```oof
use std.io

struct Leaf(i32 id)
struct Pair(i32 id, *Leaf a, *Leaf b)

impl Pair {
    @implicit pub u0 drop(Self self) {
        io::println(f"drop pair {self.id}, b is {self.b.id}")    // does not use `a`
    }
}

u8 main() {
    p := Pair(1, new Leaf(10), new Leaf(11))
    x := p.a                                 // moves the field out
    io::println(f"took {x.id}")
    0
}   // destroys `x`; then runs the destructor of `p` and destroys `p.b`
```

```text
took 10
drop pair 1, b is 11
```

If the field moves away on one path only (`if early { x := p.a }`), the destructor of `p` runs first and `p.b` is
destroyed after it, possibly after other variables of the scope. The links in `p.b` count until then: if a value
destroyed in between is still linked from there, its lifetime check fails.

A destructor that takes `self` apart (`a, b := self`) runs only on a whole value. Where a variable holds a whole value on one
path and only some of its fields on another (`mut Pair p`, then `p.a = ..`), the whole value or its fields are destroyed
together with the other variables of the scope, so links among them do no harm. If a function has many such variables
(more than about three in one scope), they end one after another: a link that leads past the next one of them then fails
the lifetime check, although it would not dangle.

Three rules make this safe:

- **A field that the destructor reads cannot be moved out.** This is a compile error. Using `self` as a whole, for
  example in a method call, counts as reading every field. Optional fields are free: taking one leaves `none`.
- **A value can be taken apart as a whole.** [Unpacking](../expr/blocks.md#unpacking) moves all fields out at once. The
  value is then used up, and its destructor does not run.
- **Values of linear types stay obligations.** A partially moved value of a
  [linear type](../ownership/lifecycle.md#destructors) with a destructor of its own must still be consumed explicitly.

```oof,error
use std.io

struct Leaf(i32 id)
struct Guarded(i32 id, *Leaf a)

impl Guarded {
    @implicit pub u0 drop(Self self) { io::println(f"{self.id} {self.a.id}") }
}

u8 main() {
    g := Guarded(1, new Leaf(10))
    x := g.a                       // error: the destructor reads `a`
    io::println(f"{x.id}")

    h := Guarded(2, new Leaf(20))
    id, a := h              // fine: takes `h` apart, and its destructor does not run
    io::println(f"{id} {a.id}")
    0
}
```

### What a destructor may do with `self`

An [`@implicit` destructor](../ownership/lifecycle.md#destructors) works on a value whose fields are destroyed after it
returns. So it may

- read the fields and link to them,
- take the value out of optional fields (`if some(b) = self.buf { .. }`),
- take `self` apart as a whole (`buf, len := self`); it is then responsible for every field.

It may not move out a field that is not optional, move `self` as a whole, or declare it `mut`. Destructors that are
called explicitly have none of these limits.

Taking `self` apart removes the value from the group while other destructors still run. They must not see the emptied
value through a link. So this is a compile error if a link to a value of this type may be stored where a destructor can
read it: in a field, in a global, in a variable with a destructor, or by a function that keeps it. It is also an error if a
task links to such a value through something that it shares with other tasks, such as a global. Links in ordinary
variables and in method calls are fine, also in a task that owns the value:

```oof,error
struct Buffer(*mut u32 data, usize len)
impl Buffer {
    @implicit pub u0 drop(Self self) {
        data, .. := self              // error: `Watcher` may link to this buffer
        discard data
    }
    usize .size() { this.len }
}

struct Watcher(?&Buffer target)
impl Watcher {
    @implicit pub u0 drop(Self self) {
        if some(b) = self.target { discard b.len }
    }
}

u8 main() {
    b := Buffer(new 1u32, 1)
    discard b.size()              // fine: the link for the method call is not stored
    w := new Watcher(some(&b))    // this link is
    if w.target == none { 1 } else { 0 }
}
```

If the destructor stores a link to a field of `self` somewhere, the end of the destructor is checked like the end of a
variable that links point to.

### Owners without contents

If the contents of a heap object were moved out, its owner still owns the storage. The storage is checked and freed
like that of every other object. The same is true for a local variable: even if its value was moved out, no link may
point to its storage when its scope ends.

```oof,panic
struct Leaf(i32 id)
struct Pair(i32 a, *Leaf b)
struct Holder(?&i32 r)

u0 escape(&mut Holder h) {
    p := Pair(1, new Leaf(2))
    h.r = some(&p.a)
    x := p.b                    // moves a part of `p` out
    discard x
}                               // panics: `h.r` still links to `p.a`

u8 main() {
    mut h := Holder(none)
    escape(&mut h)
    0
}
```

## Frozen storage

Destructors must not change who owns what in the group (see [the protocol](#the-protocol)). The check of this rule is
the **frozen check** (`F`, *since 0.0.9*). A destructor can reach storage that a destruction walks through a link,
through a raw pointer, through a slice or by naming a global. If it changes ownership there, the walk breaks. For
example, it might pop an element of a growable array whose elements are being destroyed, push one (which may move
the elements), clear the array, or overwrite or swap its elements. The walk would then destroy a value twice, keep
one that was destroyed, or read freed memory.

A destruction that runs destructors marks what it enters as *frozen*. An object or the elements of a growable array
stay frozen until they are freed. A value destroyed in place (a variable or a global) is frozen while it is destroyed;
afterwards the place can be used again. The old value of an assignment is not destroyed in its place: it is moved out
before the new value is stored, and destroyed afterwards (see
[Overwriting](../ownership/lifecycle.md#destruction)), so the place holds the new value and is not frozen. An
operation that changes ownership in storage reached through a link, a raw pointer, a slice or a global is preceded by
a check if a walk could skip or repeat a destruction there: the storage holds values with a destructor, futures or
owning raw pointers. The operations are a move out of the place, a store into it, its destruction, and `push`, `pop`, `replace`,
`swap` or `reserve` on it (`clear`, `insert` and `remove` use these). For a growable array the check covers its
elements too. If the container is given by a link, the check looks at the storage the link points to when the
operation runs, no matter how the link was taken. The check panics if the storage is frozen, and the message names the destruction that walks it.
`mem::take`, `mem::destroy`, `mem::destroy_all` and `mem::put` have no frozen check: code with raw memory guarantees itself that
[nothing else destroys the value](../unsafe.md#values-in-raw-memory).


```oof,panic
struct Node(i32 id, [*mut Node] kids, ?&mut [*mut Node] up)
impl Node {
    @implicit pub u0 drop(Self self) {
        if some(u) = self.up { discard u.pop() }   // F: may pop from an array that is being destroyed
    }
}

u8 main() {
    root := new Node(0, new [*mut Node], none)
    root.kids.push(new Node(1, new [*mut Node], none))
    root.kids.push(new Node(2, new [*mut Node], none))
    root.kids[1].up = some(&mut root.kids)
    0
}   // panic: ... while the destruction of a value of type `Node` (destructor `Node::drop`) walks it ...
```

A destruction inside a destructor (a value the destructor creates and lets go) runs within the outer walk, so what
the outer walk has frozen stays frozen for it. A task that a destructor starts cannot take a link to a value being
destroyed in place with it: a task cannot use a copy of a link, and a value that carries one fails the isolation check
`T` when it moves into the task. Heap storage that a walk has frozen is frozen for every thread.

The same change of an array that no destruction walks (an array of a parent that lives on, a pool in a global) passes
the check and runs as written.

**Which programs keep a frozen check.** A frozen check stays in every destructor, and in every function a destructor
may run, that changes ownership through a link or a global: it moves an owner, a growable array or a value with a
destructor into or out of storage it does not own itself, destroys one there, or calls `push`, `pop`, `replace`,
`swap` or `reserve` on such storage. Typical cases are an element whose destructor changes the growable array it lives
in (through a link `up` to that array), and an object whose destructor changes a field of another object that may be
destroyed in the same scope. The compiler does not prove such a check: whether the other storage is being destroyed
at that moment depends on the order in which values are let go.

The check passes when the storage the destructor changes is not being destroyed at that moment. For the example
above, it is enough to take the children out of the array before they go: each is then destroyed on its own, and the
array that a destructor changes is not walked.

```oof
use std.io

struct Node(i32 id, [*mut Node] kids, ?&mut [*mut Node] up)
impl Node {
    @implicit pub u0 drop(Self self) {
        io::println(f"node {self.id} goes")
        if some(u) = self.up { discard u.pop() }    // F: the check stays, and passes
    }
}

u8 main() {
    root := new Node(0, new [*mut Node], none)
    root.kids.push(new Node(1, new [*mut Node], none))
    root.kids.push(new Node(2, new [*mut Node], none))
    root.kids[1].up = some(&mut root.kids)
    while some(kid) = root.kids.pop() { discard kid }   // the children leave the array before they go
    0
}   // node 2 goes, node 1 goes, node 0 goes
```

Between the variables of a scope, the check depends on their order. A change to a variable whose turn is still to
come passes: that variable is not being destroyed yet, and its destructor runs once, later. A change to one whose
turn has passed panics. Below, the destructor of `a` empties the field `next` of `b`, which is destroyed after `a`
(variables go in the reverse order of their declarations); with the declarations swapped, the check would panic. A
program should not rely on this order: emptying the field before the scope ends says the same without depending on
it.

```oof
use std.io

struct A([char] n, ?*mut A next, ?&mut A peer)
impl A {
    @implicit pub u0 drop(Self self) {
        io::println(self.n)
        if some(p) = self.peer { p.next = none }       // F: the check stays, and passes
    }
}

u8 main() {
    b := new A("b", some(new A("c", none, none)), none)
    a := new A("a", none, none)                         // declared after `b`, so destroyed before it
    a.peer = some(&mut *b)
    0
}   // a, c, b
```

To remove the check itself, no destructor changes ownership through a link: a destructor that only reads, or that
changes plain data (a counter, a flag), needs no check. The code that lets the value go makes the change instead, for
example by taking the element out of its array first (as `main` does above) or by emptying the field before it drops
the object.

**When the check is static.** The compiler proves the check unnecessary when the function that contains it cannot
run during a destruction. Such a function is not reachable from an implicit destructor or an `on_error` destructor:
not through calls, not through calls through function pointers or of functions without a body (`extern`, which may
call back every function whose address is taken), and not through the functions of tasks started there. All other checks
are reported with the reason *runs during a destruction*. Programs without destructors that change ownership through
links have no frozen check left.

**What the check does not cover yet.** The check protects the walk: no value is destroyed twice or left out because a
destructor changed the storage that is walked. Three changes are not stopped yet, and can lead to a read of freed memory:

- A destructor gets its value `self` as a copy. If the destructor, or code that it runs, changes the original through a
  link, `self` still names the old storage. There is no check if the changed storage holds no value with a destructor,
  for example if the destructor of a parent clears its array of texts through the link of a child and then reads
  `self.names`.
- A task that a destructor starts runs the initializers of the `@tls` globals first. The compiler does not look for changes
  there, and may remove a check that is needed.
- A task that runs already can change `sync` storage while it is walked, if a destructor hands out a link to it. That
  check may be removed, too.

So do not change a value through a link while its own destructor runs, and let destructors neither start tasks nor hand
out links to `sync` storage.

**Cost.** A remaining check reads one cell of the metadata table. For the check to find the root of any address,
every heap object is registered in the table while such a check remains. A variable or global that a destruction
walks in place is frozen for the duration of the walk without being registered (the check then also compares the
address with the few values the running thread is destroying in place). The walks that run destructors write one
cell per object and per element buffer that they enter. A program without remaining frozen checks pays nothing.

## Stack usage

Destroying a value never overflows the stack, however large the value is. A list with millions of nodes is not
destroyed by a chain of nested calls: the program keeps the objects that are still to do on a work list. While
at most a few dozen objects wait, which is always the case for lists, it needs no extra memory. Beyond that it grows on
the heap until the destruction ends. The checks that visit everything a value owns
(ownership and isolation checks, and the test [`owns`](assume.md#memory-predicates)) work the same way.

This is about the destruction itself. A destructor that destroys other values by its own code starts a new destruction
inside the running one, like any function call.

## Cost

If the compiler proves that no link from outside can exist, steps 2 and 3 do nothing at run time. Otherwise step 3 is a
lifetime check, listed in the [instrumentation report](report.md).
