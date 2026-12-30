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

If the meaning of the values is not obvious, the elements can have [names](#names).

```ebnf
tuple_type  = "(" type "," type { "," type } [ "," ] ")"
            | "(" type identifier "," type identifier { "," type identifier } [ "," ] ")" ;
tuple_expr  = "(" expression "," expression { "," expression } [ "," ] ")"
            | "(" named_elem "," named_elem { "," named_elem } [ "," ] ")" ;
named_elem  = identifier ":" expression ;
tuple_pat   = "(" pattern "," pattern { "," pattern } [ "," ] ")" ;
```

- A tuple has at least two elements. `(e)` is just `e` in parentheses.
- Two tuple types are the same if their element types are the same, in the same order, and so are their names.
- A tuple literal takes the element types that are expected: in `(u16, ?u8) p = (1, 2)`, the elements are a `u16` and
  a `?u8`. The elements of a finished tuple are not converted.

## Elements

`t.0`, `t.1` and so on are the elements, counted from 0. They work like the fields of a struct: they can be read,
assigned, linked to and moved out, also through a link or an owner of the tuple. `t.0.1` is the element 1 of the
element 0.

## Names

The elements of a tuple can have names. This is most useful for the results of a function, since the names tell the
caller what each result is:

```oof
use std.io

(u32 quotient, u32 rest) divide(u32 a, u32 b: b > 0) { (a / b, a % b) }

u8 main() {
    r := divide(7, 2)
    io::println(f"{r.quotient} {r.rest} {r}")

    (u32 x, u32 y) p = (32, 56)      // the names come from the expected type
    q := (x: 32, y: 56)              // or stand in the value
    io::println(f"{p.x} {q.1}")
    0
}
```

```text
3 1 (quotient: 3, rest: 1)
32 56
```

- `p.x` and `p.0` are the same element.
- Either all elements have names or none, and all names are different.
- Names in a value stand in the same order as in the type.
- The names are part of the type. They do not change how a tuple is stored.
- Patterns and unpacking ignore the names: `rest, quotient := divide(7, 2)` puts the quotient into `rest`.

**Conversions.** A tuple with names becomes one without names, and the other way round, wherever the other type is
expected. If both have names, the names must be the same. Otherwise a width could silently become a height. Such a
tuple gets its new names with `as`, by the position of the elements:

```oof,error
pub u0 convert((u32 x, u32 y) p) {
    (u32, u32) a = p
    (u32 x, u32 y) b = a
    (u32 k, u32 r) c = p as (u32 k, u32 r)
    (u32 k, u32 r) d = p             // error: the names are different
    discard (b, c, d)
}
```

If an element is a tuple itself, `as` renames its elements, too: `((u32 x, u32 y) at, u8 kind)` becomes
`((u32, u32), u8)` with `as ((u32, u32), u8)`. `as` never changes the types of the elements: a `(u32, u32)` does not
become a `(u64, u64)`. Inside of other types, nothing is converted: a `[(u32 x, u32 y)]` is not a `[(u32, u32)]`. None
of these conversions costs anything at run time, and a [condition](../conditions.md) that is known for the elements
still holds after it.

If [overloads](../expr/calls.md#overload-resolution) differ in the names, the one with the names of the argument is
called: with `area((u32 w, u32 h) size)` and `area((u32, u32) size)`, `area((w: 2, h: 3))` calls the first and
`area((2, 3))` the second.

A call in a [condition](../conditions.md) converts nothing either: with `u1 fits((u32, u32) size)`, the
condition `fits(p)` is an error if `p` has names.

**Tuple or struct?** A tuple with names is the better choice for a few values that belong together only for a moment,
above all for the results of a function. Declare a [struct](../items/structs.md) if the type is used in several places,
needs functions, private fields or conditions of its own, or if two types with the same fields must not be mixed up.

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
elements as they are written in a struct with [`@impl(Fmt)`](../expr/format.md#links-and-owners-in-a-derived-fmt), after
their names if they have any: `(x: 1, y: a)`.
Other traits can be implemented for a tuple type in the module that declares the trait: `impl Show for (A, B) { .. }`.
Such an implementation is only for tuples with exactly these names, here for those without names.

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
