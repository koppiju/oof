# Tuples

A tuple groups a few values of different types, without declaring a struct for them. A typical use is a function with
two results:

```oof
use std.io

(u32, u1) divide(u32 a, u32 b) {
    (a / b, a % b == 0)            // the quotient, and whether the division is exact
}

u8 main() {
    q, exact := divide(7, 2)         // takes the tuple apart
    t := divide(8, 2)                // or keeps it together
    io::println(f"{q} {exact} {t.0} {t}")
    0
}
```

```text
3 false 4 (4, true)
```

If the values have a meaning that is not obvious from their types, a [struct](../items/structs.md) with named fields
is the better choice.

```ebnf
tuple_type  = "(" type "," type { "," type } [ "," ] ")" ;
tuple_expr  = "(" expression "," expression { "," expression } [ "," ] ")" ;
tuple_pat   = "(" pattern "," pattern { "," pattern } [ "," ] ")" ;
```

- A tuple has at least two elements. `(e)` is just `e` in parentheses.
- Two tuple types are the same if their element types are the same, in the same order.
- A tuple literal takes the element types that are expected: in `(u16, ?u8) p = (1, 2)`, the elements are a `u16` and
  a `?u8`. A finished tuple is not converted.

## Elements

`t.0`, `t.1` and so on are the elements, counted from 0. They work like the fields of a struct: they can be read,
assigned, linked to and moved out, also through a link or an owner of the tuple. `t.0.1` is the element 1 of the
element 0.

## Unpacking and patterns

A declaration with several names takes a tuple apart ([Unpacking](../expr/blocks.md#unpacking)):

```oof
# use std.io
# u8 main() {
t := (1, 'x', 2.5)
a, _, mut c := t                 // `_` skips an element
c += 1.0
first, .. := t                   // `..` skips the rest
io::println(f"{a} {c} {first}")

pairs := [(1, "one"), (2, "two")]
for (number, word) in pairs {    // unpacks each element
    io::println(f"{number} {word}")
}
#     0
# }
```

```text
1 3.5 1
1 one
2 two
```

With `for &(k, v) in pairs`, `k` and `v` are links to the elements.

A tuple is also a [pattern](../expr/match.md#patterns), in `match`, `if` and `while`:

```oof
# use std.io
(u32, u1) divide(u32 a, u32 b) { (a / b, a % b == 0) }

# u8 main() {
match divide(9, 3) {
    (0, _) => io::println("less than one"),
    (q, true) => io::println(f"exactly {q}"),
    (q, false) => io::println(f"about {q}"),
}
#     0
# }
```

```text
exactly 3
```

## Kinds and layout

A tuple behaves as its elements do:

- It is a copy type if all elements are copy types, and a move type otherwise.
- It is destroyed element by element.
- If an element is [linear](../ownership/lifecycle.md#destructors), which means that it must be used up, the tuple
  must be unpacked and the element used up.

A tuple is stored like a struct with the same elements.

## Traits

Tuples can be compared with `==` and `!=`, cloned and formatted if all their elements can. `{t}` writes `(1, a)`: the
elements as they are written in a struct with [`@impl(Fmt)`](../expr/format.md#links-and-owners-in-a-derived-fmt).
Other traits can be implemented for a tuple type in the module that declares the trait: `impl Show for (A, B) { .. }`.

## Generic tuples and aliases

Tuple types may contain [type parameters](generics.md), and a [type alias](../items/modules.md#type-aliases) gives a
tuple type a name:

```oof
use std.io

use (A, B) as Pair[A, B]

Pair[B, A] turn[A, B](Pair[A, B] p) {
    a, b := p
    (b, a)
}

u8 main() {
    io::println(f"{turn((1, 'x'))}")
    0
}
```

```text
(x, 1)
```
