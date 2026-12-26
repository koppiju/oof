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
out of another member of the group, and do not overwrite one. The program does not check this: a destructor may then
run twice for an object, or not at all.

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
read it: in a field, in a global, in a variable with a destructor, or by a function that keeps it. Links in ordinary
variables and in method calls are fine:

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
