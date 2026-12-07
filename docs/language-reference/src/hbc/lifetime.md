# Lifetime protection

## The rule

> A storage root must not be destroyed while a link into it exists.

Destroying a storage root means: a local variable going out of scope, a heap allocation being destroyed because its
owner is destroyed or overwritten, or the buffer of a growable array being freed or replaced.

A program that definitely violates the rule is rejected:

```oof
mut ?*Point p = some(new Point(1, 2))
&Point r = &*p?!
p = none                // error: the point is destroyed while 'r' still links to it
io::println("%", r.x)
```

Where the compiler cannot decide whether links into a storage root may still exist when it is destroyed, it inserts a
*lifetime check* before the destruction. If the check fails, the program panics before the storage is invalidated:

```text
panic: lifetime check L0007 failed at list.oof:58:5
       destroying a 'Node' that is still linked to by 1 link
```

## Link counts

Lifetime checks are implemented with **link counts**. Every storage root for which a lifetime check may be needed
carries a counter of the links that point into it and that are not covered by a static proof:

| Operation | Effect on the target's count |
|---|---|
| create a link (`&x`, `&mut x`, implicit conversion) | `+1` |
| copy a link | `+1` |
| move a link | none (the contribution is transferred) |
| overwrite a link, or a link goes out of scope / is destroyed | `-1` on its old target |
| destroy the storage root | check: count must be `0` |

The counter never keeps an object alive. It is only inspected when the object is about to be destroyed, and a
non-zero count at that point is a failure.

A count overflow panics.

## When no counting is needed

The compiler omits the counting for a link if it proves that the link's target is not destroyed while the link
exists. This is the case, for example, when

- the link is a local variable pointing into a local variable of the same or an enclosing scope that is neither
  moved, overwritten nor destroyed while the link is in scope;
- the link is a local variable or parameter, and neither the function nor any function it calls (including the
  destructors run when values are destroyed) destroys, overwrites or relocates an object of the link's target type
  while the link exists — for example the cursor of a traversal that only reads a list;
- the link points into a global variable;
- the link points into an object that is only destroyed at the end of a scope enclosing the whole lifetime of the link.

If no link into a storage root needs counting, the storage root carries no counter at all.
Likewise, destroying (or relocating) an object needs no check if no counted link can point into it: when every link
the program may create into objects of a type is uncounted, the counts of those objects stay zero, and their
destructions are not checked — even though links into them exist.

Whether a link parameter is counted is decided by the called function, not by its callers: a caller cannot keep the
target alive if the callee destroys it through another link. In

```oof
u0 f(&mut Node x, &Node y) {
    x.next = none           // may destroy the target of `y`
    io::println("%", y.value)
}
...
f(&mut *a, &*a.next?!)
```

`f` destroys `Node`s while `y` exists, so `y` is counted on entry to `f` and the overwrite of `x.next` checks the
count — and fails, as it must.

### Links into owned storage

*Since 0.0.6.* Heap storage that a local variable owns — the object behind an owner, the elements of a growable array, and
everything those own in turn — is tracked like the variable itself: the variable and all it owns form its *region*.
A destruction, an overwrite, a `push` or a `pop` inside a region needs no check if no link into the region's heap
storage can exist at that point:

```oof
mut shapes := new [Shape]
shapes.push(Shape(1))
{
    first := &shapes[0]                 // a link into storage owned by `shapes`
    io::println("%", first.id)
}                                       // the link ends here
shapes.push(Shape(2))                   // no check: no link into the elements exists
```

The compiler follows the links of a function through its link variables, through the local values that hold links
([below](#links-in-local-values)), and the links of its callees through their summaries. Owners move while their
objects stay, so regions between which an owning value moved are treated as one from the move on
(`b.items.push(a)` joins the region of `a` to that of `b`: a link created into `a` earlier now points into storage
owned by `b`). If no link into the region of `a` exists when the value moves, there is nothing to join: after
`rest := list.next`, `rest` and `list` are two lists that a function can be given as two separate arguments.

A region stays tracked as long as the compiler knows where every link into it is. It becomes *open*, and its checks
stay (with the reason of the report), from the point on where

- a link into it is stored in a global variable or in storage the function reaches only through a link whose
  origin it does not know, kept by a called function, given to a context that keeps links or creates links into
  what the storage owns, or returned;
- an owning value that comes from storage the compiler does not track (a global variable, a place behind a stored
  link, the value of a context) is stored into it;
- a function whose effects are not known (a function pointer, an `extern` function) is given access to it.

What a parameter gives access to was built by the callers. The region of an owner parameter, and the region a link
parameter points into, are tracked only if every call passes a tracked region into which no link variable of the
caller points during the call (other than the passed link itself and the links it was derived from) and that no
other argument of the call reaches. Functions that are called through function pointers, run as contexts or are
destructors never have tracked parameter regions.

A check that stays in a tracked region names the link variables that may still point into it:

```text
L0002  check  lifetime  overwriting `x.p` destroys its old value
       reason:  path join — `r` may still link into the checked storage here
```

A link lives until the end of its scope, whether it is used again or not. If the named variables are not used
after the check, the reason says so (*unused link*); ending their scope before the check removes it:

```text
R0002  check  relocation  `push` onto `items` may relocate its buffer
       reason:  unused link — `first` is not used after this point, but may still link into the checked storage here
```

### Links in local values

*Since 0.0.6.* A link need not be in a link variable to be followed. A local variable whose value holds links — a struct, enum or
array with link fields, an owner of such an object, a growable array of links — is followed as a whole: the
compiler knows which storage the links *somewhere in the variable's region* may point into, and forgets them when
the variable is destroyed, moved away or leaves its scope.

```oof
copy struct Cursor([]Token rest, i32 moves)

mut tokens := new [Token]
...
{
    mut c := Cursor(tokens[..], 0)      // a struct holding a slice of `tokens`
    mut seen := new [&Token]            // an array of links into `tokens`
    for t in &tokens { seen.push(t) }
    ...
}                                       // `c` and `seen` end here, and their links with them
tokens.push(Token(0, 0))                // no check
```

- Storing a link into a field, an element or an object of the variable adds to what the variable may link to; only
  an assignment of the whole variable replaces it. Clearing a single field (`c.best = none`) is not followed: the
  variable still counts as holding the link.
- A value that holds links takes them along when it moves or is copied into another local variable. When it is
  stored where the function cannot follow it (a global variable, storage behind a link of unknown origin), its links
  escape, as above.
- A function that stores a link it is given behind another parameter — `u0 put(&mut Shelf s, &Item x)
  { s.items.push(x) }` — does not keep the link: its summary says that links given as `x` end up in what `s` gives
  access to, and the caller follows them in the variable it passed. A function that returns a value with links
  returns links derived from its arguments. Passing a variable that holds links to a function gives the function
  those links too: a function that stores one of them elsewhere makes them escape.
- A variable that other code can write to — a link to it was kept by a called function or by a context — may hold
  any link afterwards, whatever the function itself assigns to it; links stored into it escape. The same holds for
  a link variable whose address was given away.
- The user destructor of a value is a function that is given the value, with its links.

Links that point back into the variable's own region are followed the same way:

```oof
@affine struct Node[T](?*mut Node[T] next, ?&mut Node[T] prev, T value)

mut head := Node(none, none, 0)
head.next = new Node(none, &mut head, 1)    // a link into `head`, stored in storage that `head` owns
```

The link lies in the region of `head`, which is destroyed as a whole at the end of its scope: the program needs no
runtime check and no bookkeeping.

A check that stays because of such a variable names it. If the variable keeps its links in heap storage (an owner,
a growable array), the reason is a *stored link*, like the links of heap objects in general; a struct, enum or
array of links in a local variable counts as a link variable (*path join*, *loop* or *unused link*):

```text
L0002  check  lifetime  overwriting `a` destroys its old value
       reason:  stored link — 'Shelf.items' links stored in `s` may point into the checked storage here
```

The isolation check of a context start (see [Concurrency](../concurrency.md)) is discharged the same way: a value
that lies in a tracked region into which no link points is isolated.

Links stored in heap objects that the function reaches through links — such as the `prev` links of a doubly
linked list that a function is given a link to, or the edges of a graph — usually cannot be bounded statically and
are counted. Each counted link is listed as *bookkeeping* in the
[instrumentation report](report.md); each destruction that must check a count is listed as a *check*.

## Links to links

A link to a local link variable (`&&T`) protects the variable, not the target of the inner link. Destroying the
inner link variable while the outer link exists is subject to the rule like any other destruction.
