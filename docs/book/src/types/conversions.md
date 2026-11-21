# Conversions

## Implicit conversions

An expression of type `S` is implicitly converted to type `T` where a value of type `T` is expected (initializer of a
declaration with explicit type, right-hand side of an assignment, function argument, return value, array element,
operand of a binary operator whose other operand determines the type). Only the following implicit conversions
exist; they are never chained.

| From | To | Note |
|---|---|---|
| untyped integer literal | any integer or floating point type | value must be representable |
| untyped float literal | `f32`, `f64` | |
| `u8`/`u16`/`u32` | any wider unsigned type, any signed type that is wider | lossless widening |
| `i8`/`i16`/`i32` | any wider signed type | lossless widening |
| integer of at most 24 bits / 53 bits | `f32` / `f64` | exact |
| `f32` | `f64` | |
| `&mut T` | `&T` | |
| `?&mut T` | `?&T` | |
| `*T` | `&T` | link to the owner's target |
| mutable `*T` place | `&mut T` | |
| `[T; N]`, `[T]` | `[]T` (and `[]mut T` from mutable places) | slice of all elements |
| `&[T; N]`, `&[T]` | `[]T` | slice of all elements of the linked array or buffer |
| `&mut [T; N]`, `&mut [T]` | `[]mut T` (or `[]T`) | |
| `?*T` place | `?&T` (`?&mut T` from mutable places) | optional link to the owner's target |
| `T` | `?T` | wraps in `some` |
| `none` | `?T` | |
| `S` | `T` | where `T` has an `@implicit` constructor taking an `S` (planned, not supported yet) |

The conversions from an owner to a link and from an array or growable array to a slice link apply to places and to
value expressions. A value expression is first stored in a temporary, which lives until the end of the enclosing
statement, or until the end of the variable's scope if the conversion initializes a declaration (as for `&e`, see
[Places and values](../expr/index.md#places-and-values)).

```oof
[u32; 3] a = [1, 2, 3]
[]u32 s = &a              // &[u32; 3] converts to []u32
&Point r = new Point(1, 2) // the owner is stored in a temporary that lives as long as r
```

## Unifying branches

The branches of an `if`/`else`, the arms of a `match` and the elements of a list literal must agree on one type.
If the context expects a type `T`, each of them is converted to `T`. Otherwise the type is that of the first
(non-diverging) branch, arm or element to whose type all the others convert implicitly; if there is none, the
expression is ill-typed.

## Explicit conversions

`e as T` converts explicitly. In addition to all implicit conversions, `as` performs:

- integer ↔ integer: truncation or extension (two's complement); never panics,
- integer ↔ floating point: rounding toward zero, saturating at the bounds, `NaN` becomes `0`,
- `char` ↔ `u8`, `bool` → integer (`false` = 0, `true` = 1),
- enum without payload → integer (its discriminant),
- link → raw pointer of the same mutability, raw pointer ↔ `usize`,
- between a type created with [`extend`](../items/extend.md) and its source type, if the extension allows it.
