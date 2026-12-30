# Optionals

`?T` is the type of values that are either `none` or `some(v)` for a value `v` of type `T`.

```oof
?u32 a = none
?u32 b = some(5)
?u32 c = 5           // a value of type T converts implicitly to some(..) of type ?T
```

`?T` is a copy type if `T` is a copy type, and a move type otherwise.

## Inspecting optionals

```oof
if some(x) = b {             // binds x if b is some(..)
    io::println(f"{x}")
}

u32 v = b else 0             // b's payload if b is some, otherwise the right operand
u32 n = b else return none   // in a function returning an optional: give none back to the caller
u32 w = b?!                  // b's payload; panics if b is none
?u32 d = p?.x                // p's field x, or none if p is none (optional chaining)
```

The binding form `some(x) = e` may appear as the condition of `if` and `while` and as a pattern in `match`
(see [Pattern matching](../expr/match.md)). The binding `x` is a copy of the payload for copy types; for move types,
binding moves the payload out of `e` and leaves `e` as `none` (see below).

`e?.f`, `e?.m(..)` and `e?->f(..)` go on with the payload of `e`, or skip the rest of the chain and are `none`
(*since 0.0.9*, see [Optional chaining](../expr/operators.md#optional-chaining)).
`e?!` unwraps the optional and panics with a message naming the source location if it is `none` (*since 0.0.2*;
0.0.1 wrote `e!!`, which now only [aborts on errors](../errors.md#aborting-on-errors)).
`a else b` evaluates `b` only if `a` is `none` (*since 0.0.9*; before, `a ?? b`, see [`else`](../expr/operators.md#else)).

## Moving out of optionals

Moving a value out of an optional place leaves the place initialized with `none`:

```oof
mut ?*Node next = some(new Node(..))
?*Node taken = next           // next is none now, not uninitialized
```

Moving out only a part of the payload (`x := (o?!).f`, `if some((a, _)) = o`) takes the whole payload: the place is `none`
afterwards, and the other parts are destroyed at the end of the statement or the arm. If the part is an optional itself,
only this part becomes `none`, and the value around it stays where it is. There is one exception: if the way to the part
leads through a `*mut T` owner in the optional, the owner is taken out, and the outer optional becomes `none` too. For a
variable `*mut Node s`, `n := (*s.next?!).next` takes the next node out of `s` and destroys what is left of it. If `s` is a
`*Node`, whose parts are read-only, `s.next` keeps its value.

An optional variable doesn't have to be `mut` for this: taking a value is a move, not an assignment. Copying a part or
linking to it takes nothing, and neither does a pattern that doesn't match or whose guard is false. It is an error to
take a value, or a part of it, through a `&` link or out of a global variable.

This makes optional fields the natural way to take ownership out of an object that is only reachable through a link.

## Optional owners and links

`?*T` (optional owner) and `?&T` / `?&mut T` (optional link) are represented as a single pointer, with `none` as the
null pointer. They are the building blocks of linked data structures.

## Restrictions

A [link](indirection.md) into the payload of an optional stored inline (for example `&x?!` where `x` has type
`?Point`) may be used only while the optional keeps its value, because assigning `none` to the optional would
invalidate it (*since 0.0.9*; before, such a link was not allowed at all). While the link may still be used, the
optional cannot be written: see [Address stability](../hbc/address-stability.md). Links to the optional itself
(`&x`, type `&?Point`) and links to the target of an optional owner (`&*p?!` where `p` has type `?*Point`) are not
affected. A payload matched through a link and bound in place (`if some(p) = &x { .. }`, *since 0.0.6*) makes the
arm hold a view of `x`; a link into `p` that outlives the arm follows the same rule: see
[Links into a payload beyond the arm](../expr/match.md#links-into-a-payload-beyond-the-arm).
