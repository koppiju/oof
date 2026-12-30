# Links and views

## Links

A link `&T` / `&mut T` is a non-owning reference to a place. It has

- a **target**: the place it points to, which lies in some storage root;
- an **authority**: `&T` permits reading the target, `&mut T` permits reading and writing it.

A link reserves nothing: its existence does not prevent other code from reading or writing the target through other
links or through the owner. What it guarantees is that its target remains *valid*: the target's storage root is
neither destroyed nor relocated while the link exists ([Lifetime protection](lifetime.md),
[Address stability](address-stability.md)).

Creating a `&mut` link requires a mutable place: a `mut` variable, a field reached through a mutable path, or the
target of a `&mut` link or of an owner `*mut T` that is not frozen (see
[Mutable places](../expr/index.md#mutable-places)).

A link stored in a local variable ends after its last use on every path (*since 0.0.6*; before, it lived until the
end of the variable's scope), at the latest when the variable is assigned a different link or its value is moved
away. A link stored in a field of a heap object or in a growable array exists until it is overwritten or its holder
is destroyed. Held views (below) are not links: a `lock` block and an arm with in-place bindings hold their view,
and their bindings, until the end of their block (see [How long a link lives](lifetime.md#how-long-a-link-lives)).

## Accesses

Every read or write of a place is an **access**. Conceptually, an access acquires a *view* of the storage root
containing the place — shared for a read, exclusive for a write — performs the operation and releases the view.

Moving a value out of a place writes the place: it is left moved-out, or `none` for an optional. So taking the value of
an optional (`x := o`, `f(o)`, `if some(v) = o`, `o else d`, `o?!`, `a, b := o?!`) conflicts with a view on `o`
exactly like `o = none` does.

Built-in operations — loading or storing a value, copying an aggregate, comparing, `+=` and the other compound
assignments — do not execute user code while they hold their view. Their views are **instantaneous**. For compound
assignments the right-hand side is evaluated before the destination is accessed:

```oof
u32 bump(&mut Counter c) { c.n = 10; 2 }

c.n += bump(&mut c)      // bump runs first (c.n = 10), then c.n becomes 12
```

Because no user code runs during an instantaneous view, two instantaneous views never overlap within a thread.
Instantaneous accesses therefore never conflict with each other and need no checks among themselves.

## Held views

A `lock` block acquires a view that lasts for the whole block:

```text
lock_block  = "lock" lock_target { "," lock_target } block ;
lock_target = place "as" [ "mut" ] identifier ;
place       = prefix ;                         // an expression that denotes a place, see Operators
```

`lock x as v { .. }` holds a *shared* view of `x` (the block can read `x` through `v`);
`lock x as mut v { .. }` holds an *exclusive* view (the block can read and write `x` through `v`; `x` must be a
mutable place). Several places can be locked by one block; their views are acquired together.

The binding `v` denotes the locked place itself, not a link to it: `v += 1`, `v.field` and `&v` act directly on
the place. It is in scope in the block only. The locked place cannot be moved out of inside the block (neither as a
whole nor partially), nor can an owner through which it is reached, such as `o` in `lock *o as v`: `v` would denote
moved-out storage.

```oof
lock buffer as mut v {
    // exclusive access to buffer's storage root until the end of the block
    v.clear()
    flush_callback()          // any access to buffer's storage root from here conflicts
}
```

A `match` arm (or a pattern condition) that binds a part of a move type through a link holds a view as well, for
the whole arm: on the storage root of the matched value, shared through a `&` link and exclusive through a `&mut`
link (*since 0.0.6*). Its bindings denote the parts in place, like the binding of a `lock` block; see
[Bindings](../expr/match.md#bindings). The view stays on this storage root until the arm ends, even if the arm changes
the link or the owner through which it was reached. The rules below apply to it in the same way.

The link belongs to the view of this one block or arm. If it is kept and used while a later arm runs on the same place,
the access is checked and conflicts with the view of that arm.

The same construct protects [shared-mutable](../concurrency.md) (`sync`) variables across threads. On ordinary
storage, which only one thread can access at a time, it makes exclusivity explicit and checkable; on `sync` storage it
acquires a reader-writer lock.

While a **held view** is active:

- an exclusive held view (`&mut`) conflicts with every access to the same storage root that is not made through the
  view itself (its binding, or a link it lends, see [Lending the binding](#lending-the-binding));
- a shared held view (`&`) conflicts with every write to the same storage root not made through the view.

A conflicting access is a compile error if the compiler can show it definitely happens while the view is held, and
a runtime check otherwise. Inside the block, accesses through the view need no checks, and the compiler may assume
the place is not modified by other code — as if no other links to it existed.

A `lock` block on `sync` storage holds the lock, but no view. So an arm inside of the block that matches a part of the
bound name can conflict with the block itself: while the arm of `if some(x) = &mut v.slot` runs, writing `v.slot` or all
of `v` is checked. Writing another field of `v` is not.

### Which accesses are checked

*Since 0.0.6* (before, an access was checked against every view of the program on a root of a matching type). An
access is checked only if a conflicting view can be held on its storage root while it runs. The views that can be
held at an access are those of the running function (the `lock` blocks around the access, the tasks it started
and has not joined) and those its callers hold at the call.

- The frame storage of a local variable can only be viewed by the function it belongs to, unless a link to it is
  stored somewhere or kept by a called function; the same holds for heap storage the variable owns as long as its
  [region](lifetime.md#links-into-owned-storage) is tracked and holds no storage that came from a parameter. An
  access to such a root is checked only against the function's own views *on that root*: a loop counter is not
  checked because some other integer is locked.
- An access to any other root (through a link parameter, a stored link) is checked if the function itself or one of
  its (transitive) callers may hold a conflicting view on a root of a matching type at that point. The root a link
  points into has the type of the link's target or of any value that stores the target inline: a `&mut i64` may
  point to a field of a struct that a `lock` block or a running task views, even if the link was taken before the
  view was (*preview*; before, such an access was not checked unless some view was held on an `i64`). The view of a
  `lock` block is held on the root of its place, so the matching types are those of the roots: after `lock u.a`, an
  access through a `&mut T` to the whole struct is checked. The elements of a growable array are a root of their
  own, the array's buffer: a view on `h.v[0]`, or on an element reached through a slice, is held on the buffer, and
  writes to its elements through a link to the struct holding the array, or through a slice, are checked
  (*preview*). Functions that are called through function pointers are assumed to run under every view of the
  program.
- A mutable global variable (`mut`, thread-local) is a root of its own type. A view on it (a `lock` block on it, an
  arm binding in place into it) is held on that root, so an access to the global is checked when a conflicting view
  may be held on it, also in a function that names the global directly or reaches it through a link (*preview*;
  before, such conflicts went unnoticed). Such a global carries the metadata of a root, like a shared-mutable one,
  if a view on it is registered or a link to it is created somewhere in the program; otherwise no view can be held
  on it and its accesses are not checked. An immutable global is never written, so no view on it can be broken:
  its accesses are never checked, and threads may lock and link it at the same time.
- An access through the binding of a `lock` block (or of an arm binding in place) is made under the block's own view
  and is not checked, as long as it stays in the viewed root. A place that crosses an owner, the elements of a
  growable array or another link from the binding (`x.o.v` with an owner `o`) lies in another root, on which other
  views may be held, and is checked like any other access (*preview*; before, such accesses were not checked).
- *Preview.* A function run as a task runs under the views held where the task is started (and those the starting
  code runs under), like a called function, not under every view of the program. Another thread's `lock` block or
  match arm can only hold a view on storage that thread reaches: a task reaches its own storage, `sync` storage
  (always under its lock) and the variables it uses by link, on which only the starting code and the tasks it
  starts hold views — those held at the start count, and every later access of the starting code to such a
  variable is checked against the task's view, so it fails before it could register or use a conflicting view.
  Helpers that the workers of a server call therefore need no checks because a request handler somewhere else
  matches a value of the same type in place.
- *Preview.* Root types are compared by their concrete types: in a program without generic code left after
  instantiation, no storage root has a generic type such as `[T]` or `?T`, so these stand-ins for "a generic
  container may hold the value" do not make a view and an access meet. A view on a `Pen` held by a match arm
  and an access to the elements of a `[Conn]` concern different roots.
- *Preview (D243).* An access through a link parameter whose every call passes a link no view of other code covers
  is checked only against the function's own views: the parameter's target is under no *foreign* view while the
  function runs. A call passes such a link if it is a link to a variable of the caller on which the caller holds no
  view at the call (no `lock` block or match arm around the call, no unjoined task with a link to it), or such a
  parameter of the caller passed on. A task start counts as a call, judged before the task registers its own view:
  a task's accesses through its own link are what its view protects ([Views of
  tasks](../concurrency.md#views-of-tasks)). Functions called through pointers the compiler does not resolve, and
  destructors, have callers it does not see and keep their checks.
- *Preview (D243).* The same holds for the views of `lock` blocks and match arms alone where every call passes such
  a link *or* lends the binding of its own view's holder ([Lending the binding](#lending-the-binding)): `c.m()` on the in-place
  binding of `if some(c) = &mut x.opt` and `d.m()` on a local `d` elsewhere leave no check against the arms and
  locks of `m`'s callers in `m` and in the functions it passes `this` on to. The views of tasks still count.
- *Preview (D243).* The root a place reached through a link parameter's target lies in (an access, or a view a
  `lock` block or a match arm holds on it) is also one the parameter's arguments point into. Where every call passes a link to a variable of the caller, or such a parameter of the caller passed on, the
  root has the type of one of those variables. `write(&mut out, v)` with `out` a local `[char]` at every call is
  then not checked against a view of a `Json` (a match arm binding `*v` in place) or of a `Config` (a task reading
  it), although a `[char]` may lie in either: no `[char]` variable is one. Likewise a `lock` block on a field of a
  parameter's target, where every caller passes a local `W`, holds no view on an `O` that stores a `W`.
- *Preview.* The lock of [`sync` storage](../concurrency.md#lock-blocks) is never checked: an access to such storage
  is made through a link derived from the binding of a `lock` block on it, and no such link outlives the block (a
  compile error), so the access runs while its thread holds the lock — also in a function called from the block,
  whatever its other callers pass. A function called both inside and outside of `lock` blocks on `sync` storage has
  no check for them. Locking `sync` storage of a type therefore does not make accesses to other values of that type
  checked in any mode (before, every access through a link to such a type was instrumented and checked with
  `--hbc=full`).

```oof
i64 scale(&mut Cell c, i64 by) {
    mut i64 before = c.v                // no check: outside the block, and no caller holds a view on a `Cell`
    lock *c as mut x {
        for i in 0..by { x.v += before }    // `i` and `before` are private to `scale`
    }
    c.v
}
```

The view of a task is registered at run time only if an access that may conflict with it can run while it is
held (*since 0.0.7*): between the start and the join in the starting function, or anywhere through a link that may
reach the viewed storage. Accesses after the join do not need it; an access that conflicts on every run is a compile
error, one that may conflict keeps its check `A` and the view.

### Lending the binding

*Since 0.0.8 (D193).* A link derived from the binding of a held view that stays in the viewed storage root — `&v`,
`&v.field`, `&mut v`, a copy of such a link — is *lent* by the view's holder while the view is held, and so is a link
parameter that every call of the function passes a lent link (or its own lent parameter). Accesses through a lent
link are made on the holder's behalf, like accesses through the binding: they do not conflict with the views of
`lock` blocks and match arms, and need no check for them. Helper functions can therefore work on what an arm or a
block holds:

```oof
?usize find(&[Member] members, []char key) { .. }   // reads `members` through a lent link: no check

if Obj(top) = &mut doc {
    if some(i) = find(&top, "version") { .. }        // `&top` is lent by the arm
}
```

Accesses through any *other* path to the viewed storage stay checked against the view, also in a function that is
given a lent link as well. A link into another root reached from the binding (an element of a growable array, the
target of an owner) is not lent: views on that root are other views.

Why this is safe: a lent access concerns the root the lender's view is held on, while the view is held. Any other
`lock` or arm view held on that root at the same time is compatible with the lender's: one that conflicts fails when
it is registered (`a`). An exclusive lender therefore holds the root alone, and the links a shared lender lends are
`&` links, which only read. What a lent access can still conflict with are the views of tasks; where those cannot
be ruled out, the access keeps a check `A` that looks at them only (and at the lock state of `sync` storage, which an
access through a link into it always holds, see below).

A function that is called with lent links by some calls and with other links by others keeps the checks of its
accesses through the parameter, but they skip the views of `lock` blocks and match arms when the link is lent: the
compiler passes the function a hidden *lending flag* for the parameter — set by the calls that lend the link,
cleared by the others, and passed on with the parameter to further functions. The check reads the same word of the
root's header as any access check; the flag is an ordinary argument, so no header grows. (Functions called through
function pointers, run as tasks or as destructors take no flags: their parameters are never lent.)

Limits: a view registered through the binding on the same root (an arm matching `&mut v.field` inside the arm that
binds `v`) still conflicts with the outer view when it is registered.

Held views exist for code that relies on exclusive access across calls, typically container implementations that keep
raw pointers into their storage, and for performance-critical loops. Ordinary code rarely needs them: link
parameters, method receivers (`this`) and returned links are links, not held views.

## Granularity

Views are tracked per storage root: a held view of `node.value` conflicts with an access to `node.next`. The compiler
may refine this when it can prove that the two places are disjoint.
