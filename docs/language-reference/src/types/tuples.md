# Tuples

*Since 0.0.7 (D153).*

A tuple groups a fixed number of values of possibly different types without declaring a struct for them:

```oof
(u32, u1) divmod(u32 a, u32 b) {
    (a / b, a % b == 0)          // a function returning two values
}

q, exact := divmod(7, 2)         // q = 3, exact = false
t := (1u8, 'x')                  // t: (u8, char)
io::println(f"{t.0} {t.1}")      // 1 x
```

```text
tuple_type  = "(" type "," type { "," type } [ "," ] ")" ;
tuple_expr  = "(" expression "," expression { "," expression } [ "," ] ")" ;
tuple_pat   = "(" pattern "," pattern { "," pattern } [ "," ] ")" ;
```

- A tuple has **at least two elements**. `(T)` is the type `T` itself and `(e)` the value `e` (parentheses only
  group); `()` is not a type (the type without values is `u0`), and `(e,)` is an error.
- Tuple types are **structural**: two tuple types are the same type if their element types are the same, in order.
  Element types are invariant, as the type arguments of generic types are; a tuple value is converted element by
  element where it is built: `(u16, ?u8) p = (1, 2)` gives the literals the types `u16` and `?u8`.
- An element may have any type that a variable may have (not `u0`).

## Elements

`t.0`, `t.1`, … are the elements of the tuple `t`, numbered from 0. They are places like the fields of a struct:
`t.0` can be read, assigned (if `t` is a mutable place), linked to (`&mut t.1`) and moved out of; like fields they
are reached through owners and links automatically (`r.0` for a link `r: &(u8, u8)`). `t.0.1` is the element 1 of
the element 0. An index beyond the last element is an error that names the tuple's type and its number of
elements.

## Unpacking and patterns

[Unpacking](../expr/blocks.md#unpacking) takes a tuple apart like a struct: `a, _, mut c := t` binds the
elements in order, `_` drops one, `..` skips the rest; through a link (`x, y := &mut t`) the targets are links to
the elements (D145). A function returns several values by returning a tuple, which the caller unpacks.

A tuple pattern `(p, q, ..)` matches a tuple whose elements match the sub-patterns, one per element; it may appear
wherever patterns do — `match` arms, pattern conditions of `if` and `while`, and nested in other patterns — and also
looks through owners and links to a tuple, like a variant pattern:

```oof
match divmod(n, 3) {
    (0, _) => io::println("small"),
    (q, true) => io::println(f"{q} exactly"),
    (q, false) => io::println(f"about {q}"),
}
if some((x, y)) = find(points) { .. }
```

A tuple has a single shape, so a tuple pattern only tests its elements; the [exhaustiveness
check](../expr/match.md#exhaustiveness) treats it as the product of its elements (a missing value is shown as a
tuple, `(1, false)`).

A `for` loop unpacks each element that is a tuple when its variable is written as a list of unpacking targets in
parentheses: `for (k, v) in pairs { .. }` is `for e in pairs { k, v := e; .. }`. With a link binder,
`for &(k, v) in pairs` (or `&mut`), `k` and `v` are links to the elements of each element. The targets carry their
own modifiers (`for (mut k, v) in ..`); `for mut (k, v)` is an error.

## Kinds and layout

A tuple type is

- a **copy type** if every element type is a copy type: `(u32, char)` is copied like a `u32`;
- **linear** if an element type is [linear](../ownership/lifecycle.md#destructors): a value of it cannot be
  destroyed implicitly, it is consumed by unpacking it and consuming the linear elements (the error says so:
  *hint: unpack the tuple (`a, b := pair`) and consume its linear elements*);
- **affine** otherwise: it is destroyed implicitly, element by element.

A tuple has no destructor of its own, so its elements can always be moved out one by one (the rest is destroyed
with the tuple). It is laid out like a C struct of its elements, in order, without a header.

## Traits

The language implements `Fmt`, `Eq` and `Clone` for every tuple whose element types implement them, element by
element; they cannot be implemented by hand (other traits can, in the module that declares the trait:
`impl Show for (A, B) { .. }`).

- `Fmt` writes `(1, a)`: the elements in parentheses, separated by `, ` (strings and characters without quotes).
  The alternate form `{t:#}` reaches the elements: `((1, 2), Color::Red)` (D154). The elements follow the rules of
  a derived `Fmt` (D156, [Formatting](../expr/format.md)): a link element is written shallowly as `&T`, an optional
  as `none` / `some(..)`, an owner as its target, so `(&x, some(2), new 3u8)` is written `(&i32, some(2), 3)`; a
  tuple is formattable when every element is such a member.
- `Eq` compares the elements in order; `==` and `!=` on tuples call it: `(1, 'a') == t`.
- `Clone` clones the elements (a copy tuple is cloned by copying).

## Generic tuples and aliases

Tuple types may contain type parameters, `(T, u8)`, and the type arguments of a generic function are inferred
through them. A [type alias](../items/modules.md#type-aliases) can name a tuple type, also generically (D150):

```oof
use (A, B) as Pair[A, B]

Pair[B, A] swap[A, B](Pair[A, B] p) {
    a, b := p
    (b, a)
}
```

Diagnostics show the alias where one is visible (`Pair[u8, u1]`) and the tuple type otherwise.
