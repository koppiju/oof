# The ownership forest

If two objects owned each other, no variable would own them any more, and nothing would ever destroy them. So oof does
not allow it: an object never owns itself, neither directly nor through other objects. Drawn as a picture, objects and
their owners form trees (a *forest*), never circles.

```oof,panic
struct Node(i32 value, ?*mut Node next)

u8 main() {
    a := new Node(1, none)
    b := new Node(2, none)
    r := &mut *b
    a.next = some(b)             // a owns b
    r.next = some(a)             // panics: b would own a, and so itself
    0
}
```

```text
panic: runtime check O0002 in main failed: moving the owner here would make the object own itself
```

Every node has exactly one owner here, so the rule "one owner per object" does not find the mistake.

## The rule

> An owner of an object X may be moved into a storage root Y only if Y is not X and X does not own Y, directly or
> through other objects.

If the move overwrites a place, the old value is destroyed first, and then the rule is checked.

## What the compiler proves

Most moves need no check. The compiler proves the rule if

- X has a type that cannot own anything of Y's type, for example because it has no owner fields; or
- X is new: it was created in the same function, and no link into it exists; or
- X and Y belong to different local variables; or
- X comes from storage of a local variable that the compiler [follows](lifetime.md#links-into-owned-storage), and no
  link that leads to Y points into this storage; or
- X was taken out of the same structure before, and is put back at the same place, above it or beside it.

The last case covers the usual changes to lists and trees:

```oof,static
struct Tree(u32 count, ?*mut Tree left, ?*mut Tree right)

u0 count_left(&mut Tree t) {
    if some(x) = t.left {               // takes the subtree out ...
        x.count +%= 1
        t.left = some(x)                // ... and puts it back
    }
}

u0 remove_left(&mut Tree t) {
    if some(x) = t.left {
        t.left = x.left                 // moves the grandchild up
    }
}

u0 left_below_right(&mut Tree t) {
    if some(x) = t.left {
        if some(r) = &mut t.right {
            r.left = some(x)            // moves the left subtree below the right one
        }
    }
}

u8 main() {
    t := new Tree(1, some(new Tree(2, none, none)), some(new Tree(3, none, none)))
    count_left(&mut *t)
    left_below_right(&mut *t)
    remove_left(&mut *t)
    0
}
```

Before the move, X lay below the object that `t` links to, so X cannot own that object. The proof ends if something
happens in between that could change this:

- a function is called, or a destructor runs (`replace` on a link variable is no such call, if its result goes into a
  local variable);
- an owner of unknown origin is stored into X;
- the variable that holds X, or the link `t` itself, is assigned or linked;
- a link was made to a place below `t` before X was taken out: it might point into X. Take the value out first, and
  then make the link.

A value that owns `sync` storage does not count either, since other threads could change what it owns.

## The check

In all other cases an **ownership check** runs before the move, and the program panics if the object would own itself:

```oof,report
struct Node(i32 value, ?*mut Node next)

u0 append(&mut Node to, *mut Node chain) {
    to.next = some(chain)               // could `chain` own the node behind `to`?
}

u8 main() {
    a := new Node(1, none)
    b := new Node(2, none)
    last := &mut *b
    append(&mut *a, b)
    append(last, new Node(3, none))
    0
}
```

```text
O0001  check           ownership       main.oof:4:5
moving an owner into `to.next`, and the compiler cannot prove that the object does not end up owning itself
```

How to avoid it: install objects through local variables, install new objects, or take the owner out of the same
structure in the same function.

The option `--no-cycle-checks` removes all ownership checks. The program then never panics for this reason; objects that
own each other are never destroyed, and their destructors do not run. The report says how many checks were removed.

## How the check works {#representations}

This section is about costs and can be skipped.

The compiler can carry out the check in four ways. They decide every case the same way, but differ in what they cost.
The option `--ownership-repr` selects one:

| `--ownership-repr` | Each object stores | Cost of moving an owner | Cost of a check |
|---|---|---|---|
| `descent` (default) | nothing | nothing | visits what X owns |
| `parent` | its ownership parent | one write | walks from Y up to its root |
| `label` | the root of its tree | relabels the moved objects, if their root changes | one comparison |
| `interleaved` | its ownership parent | one write | the cheaper of the first two walks |

The default stores nothing, so programs without ownership checks pay nothing.

### Descent

The check visits every heap object and every array buffer that X owns, and panics if the destination lies in one of
them. It costs at most as much as destroying X. Subtrees whose type cannot own an object of the destination's type are
skipped. The descent is cheap if the moved value is small (a new node at the end of a long list) and expensive if it is
large (a big tree moved into another object).

It never reads `sync` storage, because another thread may be changing it. If X owns `sync` storage in which the
destination could lie, the objects keep their ownership parent, and the check walks the parents instead.

### Ownership parents

With `parent`, each object knows its *ownership parent*:

| The owner is stored in | Parent of the object |
|---|---|
| a local variable, a temporary, a parameter or a global | none: the object is an ownership root |
| another heap object Y | Y |
| an element of a growable array | the storage root that holds the array |

Every operation that moves an owner updates the parent. An array's elements have the holder of the array as parent, not
the buffer, because the buffer moves when the array grows. The buffer itself remembers its holder, so that a check whose
destination is an element finds its way up:

```oof,panic
struct Elem(i32 v, ?*Holder child)
struct Holder([Elem] items)

u8 main() {
    x := new Holder(new [Elem])
    x.items.push(Elem(1, none))
    r := &mut x.items[0]
    r.child = some(x)           // panics: the element lies in an array that `x` owns
    0
}
```

If an object has a link back to its owner, like `prev` in a doubly linked list, the walk uses that link instead of the
stored parent ([Mirrored links](runtime-checks.md#mirrored-links)).

### Root labels

With `label`, each object knows the root of its tree. A check is a single comparison, but taking a large subtree out of
a structure relabels all of it. This pays off for deep structures that grow by small pieces, and is slow for recursive
functions like `t.left = insert(t.left, key)`, which take out and put back a subtree at every level.

### Interleaved

With `interleaved`, the walk up from Y and the descent into X take turns, and the first one that finishes decides. The
cost is at most a small multiple of the cheaper one, at the price of storing the parents. It applies to moves of a
single owner (`*T`, `?*T`); other values use the walk up.
