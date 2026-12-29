# Links and views

Code often works with a value that it does not own: a function gets a list to search, or a node refers to its
neighbour. It uses a *link* for this. Links are free to copy and to store, and several of them may write the same value.
For the few cases where that is too free, a `lock` block gives a piece of code a value for itself.

```oof
use std.io

struct Counter(u32 n)

u0 add(&mut Counter c, u32 by) { c.n +%= by }

u8 main() {
    mut c := Counter(0)
    a := &mut c              // two links to the same counter ...
    b := &mut c
    add(a, 1)                // ... and both may write it
    add(b, 2)
    io::println(f"{a.n}")
    0
}
```

```text
3
```

## Links

A link is a reference to a place that it does not own:

- `&T` allows reading the place it points to, its **target**.
- `&mut T` allows reading and writing the target. It can only be made from a
  [mutable place](../expr/index.md#mutable-places): a `mut` variable, or something reached through a `*mut T` or `&mut T`.

A link reserves nothing. While it exists, other code may still read and write the target. What a link guarantees is that
the target stays there: it is neither [destroyed](lifetime.md) nor [moved](address-stability.md) as long as the link
exists.

A link in a local variable ends after its last use. A link stored in a heap object or in an array exists until it is
overwritten or its holder is destroyed ([How long a link lives](lifetime.md#how-long-a-link-lives)).

## Accesses

Every read or write of a place is an **access**. A single access is short: loading or storing a value, comparing, or an
assignment like `+=` runs no other code of the program in between. So two accesses of one thread never overlap, and they
need no protection from each other.

Moving a value out of a place writes the place: it is left moved-out, or `none` for an optional. So taking the value of
an optional (`x := o`, `f(o)`, `if some(v) = o`, `o else d`, `o?!`, `a, b := o?!`, a closure that moves `o`) conflicts
with a view on `o` exactly like `o = none` does.

In a compound assignment, the right side is computed first, and only then the left side is read and written:

```oof
use std.io

struct Counter(u32 n)

u32 bump(&mut Counter c) { c.n = 10; 2 }

u8 main() {
    mut c := Counter(0)
    c.n += bump(&mut c)      // `bump` runs first and sets `c.n` to 10
    io::println(f"{c.n}")
    0
}
```

```text
12
```

## Held views

Sometimes a value must not change for longer than one access, for example while a function is called in the middle of an
update. A `lock` block says so:

```ebnf
lock_block  = "lock" lock_target { "," lock_target } block ;
lock_target = place "as" [ "mut" ] identifier ;
place       = prefix ;                         (* an expression that denotes a place, see Operators *)
```

- `lock x as v { .. }` keeps `x` from being written during the block. `v` can be read.
- `lock x as mut v { .. }` keeps `x` from being used at all by other code during the block. `v` can be read and written.
  `x` must be a mutable place.

The code of the block holds a **view** of the storage: a *shared* view in the first case, an *exclusive* one in the
second. The name `v` is the locked place itself, not a link and not a copy. The place cannot be moved away inside the
block, nor can an owner through which it is reached, such as `o` in `lock *o as v`.

An access that breaks a held view makes the program panic:

```oof,panic
struct Buffer([u8] data, u32 flushed)

u0 flush(&mut Buffer b) { b.flushed +%= 1 }

u8 main() {
    mut buffer := Buffer(new [u8], 0)
    lock buffer as mut v {
        v.data.push(1)               // fine: goes through the block's own name
        flush(&mut buffer)           // panics: uses `buffer` past the lock
        v.data.push(2)
    }
    0
}
```

```text
panic: runtime check A0001 in flush failed: access conflicts with a held view
```

The compiler finds out where such a conflict is possible and puts an **access check** there, and only there. Accesses
through `v` need no check.

Two other constructs hold views in the same way:

- **Pattern matching.** If a pattern binds a part of a value in place, for example `match &e { Name(text) => .. }`, the
  arm holds a view of the matched value, so that nobody can replace it while `text` is in use
  ([Bindings](../expr/match.md#bindings)). The view stays on this value until the arm ends, even if the arm changes the
  link or the owner through which it was reached.
- **Tasks.** A running task holds a view of each variable it uses by link
  ([What a task may use](../concurrency.md#what-a-task-may-use)). A direct access that conflicts is a compile error.

For [`sync` variables](../concurrency.md#shared-variables), which several threads can use, `lock` is the only way in, and
the block waits for other threads.

Ordinary code rarely needs `lock` for variables that are not `sync`. It is meant for code that keeps raw pointers into a
value, such as containers, and for code that calls unknown functions in the middle of an update.

### Lending the binding

Helper functions may work on what a block or an arm holds. A link made from the bound name, such as `&v` or
`&mut v.field`, belongs to the view. Accesses through it, also in called functions, do not conflict with the view:

```oof,static_memory
struct Member([char] key, i64 value)
enum Json(Null, Obj([Member]))

?usize find(&[Member] members, []char key) {
    for i in 0..members.len {
        if members[i].key[..] == key { return some(i) }
    }
    none
}

u8 main() {
    mut doc := Json::Obj([Member("a", 1), Member("version", 2)])
    if Obj(top) = &mut doc {                     // the branch holds a view of `doc`
        if some(i) = find(&top, "version") {     // `&top` belongs to the view
            top[i].value = 3
        }
    }
    0
}
```

The link belongs to the view of this one block or arm. It can be kept and used while a later arm runs on the same place.
What happens then depends on the type it points to:

- If the target has a type that is matched somewhere in the program, or stores such a value, the access is checked and
  conflicts with the view of the later arm.
- A link to another part of the payload, such as a number or an array in it, gets no check at run time. Such links are
  covered at compile time: the matched value must keep its variant as long as a link into its payload is in use, see
  [Matching a link](../expr/match.md#matching-a-link).

An access on any *other* way to the same storage is still checked, even in the same function. The other fields of a
matched struct are the exception: while an arm works on `p.slot`, the function may read and write `p.gold`, because that
does not change what the arm has bound. A write to `p.slot` itself or to all of `*p` is checked, and so is every access
through another variable, such as a second link to the struct.

A link that leads out of the storage root, to an element of a growable array or to the target of an owner, points to
storage of its own, for which the view does not count.

A second view on the same storage conflicts with the first one if one of them is exclusive, even if it is taken through
the bound name.

### Which accesses are checked

This section says when a check remains. It helps to understand the [report](report.md), and can be skipped at first.

An access is checked only if somebody can hold a conflicting view of its storage at that moment: the running function
itself, or one of the functions that called it. The compiler decides this as follows:

- **Local variables.** Only the function itself can hold a view of its variables, as long as no link to them is stored
  somewhere. So a loop counter is never checked because something else is locked.
- **Places behind links.** The compiler compares types. If no caller can hold a view of storage that contains a value of
  the target's type, there is no check. Different types never meet: a view of a `Pen` does not concern a `[Conn]`.
- **Link parameters.** If every call passes a link to a variable that nobody holds a view of, the accesses through the
  parameter need no check.
- **Elements of growable arrays** lie in the buffer of the array, which has views of its own.
- **Global variables.** An immutable global is never checked. A `@tls` global is checked if a view of it can be held
  somewhere in the program.
- **`sync` storage** is only reached under its lock, so other threads need no check. The block itself can still
  conflict with an arm inside of it: while an arm of `if some(x) = &mut v.slot` runs, writing `v.slot` or all of `v`
  through the bound name `v` is checked. Writing another field of `v` is not.
- **Tasks** run under the views that are held where they are started, like a called function.
- **Unknown callers.** A function that is called through a function pointer the compiler cannot resolve, and a
  destructor, may run under any view of the program.

```oof
struct Cell(i64 v)

i64 scale(&mut Cell c, i64 by) {
    before := c.v                     // no check: no caller holds a view of a `Cell`
    lock *c as mut x {
        for _ in 0..by { x.v +%= before }    // no check: goes through `x`
    }
    c.v
}

u8 main() {
    mut c := Cell(2)
    if scale(&mut c, 3) == 8 { 0 } else { 1 }
}
```

A function that is called both with links that belong to a view and with others gets a hidden argument that says which
is the case, so that the check fails only for the others.

## Granularity

Views count for a whole [storage root](owners.md#storage-roots), not for single fields. While `p.a` is locked for
writing, a write to `p.b` of the same struct conflicts, too. Lock the whole struct and use both fields through the
bound name instead.
