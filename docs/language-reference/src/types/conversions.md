# Conversions

## Implicit conversions

An expression of type `S` is implicitly converted to type `T` where a value of type `T` is expected (initializer of a
declaration with explicit type, right-hand side of an assignment, function argument, return value, array element,
operand of a binary operator whose other operand determines the type). Only the following implicit conversions
exist; they are never chained.

| From | To | Note |
|---|---|---|
| untyped integer literal | any integer or floating point type | value must be representable (exactly, for floating point types) |
| untyped float literal | `f32`, `f64` | |
| `u8`/`u16`/`u32` | any wider unsigned type, any signed type that is wider | lossless widening |
| `i8`/`i16`/`i32` | any wider signed type | lossless widening |
| `u8`/`u16`/`i8`/`i16` | `f32`, `f64` | exact: `f32` holds every integer up to 2^24 |
| `u32`/`i32` | `f64` | exact: `f64` holds every integer up to 2^53 |
| `f32` | `f64` | |
| `&mut T` | `&T` | |
| `?&mut T` | `?&T` | |
| `*mut T` | `*T` | freezes the target (*since 0.0.7*; see [Frozen values](indirection.md#frozen-values)) |
| `?*mut T` | `?*T` | |
| `*T`, `*mut T` | `&T` | link to the owner's target |
| `*mut T` that is not frozen | `&mut T` | |
| `[T; N]`, `[T]` | `[]T` (and `[]mut T` from mutable places) | slice of all elements |
| `&[T; N]`, `&[T]` | `[]T` | slice of all elements of the linked array or buffer |
| `&mut [T; N]`, `&mut [T]` | `[]mut T` (or `[]T`) | |
| string literal `&[char; N]` | `[]char` | the slice of the literal's static storage (*since 0.0.7*) |
| `?*T`, `?*mut T` | `?&T` (`?&mut T` from a `?*mut T` that is not frozen) | optional link to the owner's target |
| `T` | `?T` | wraps in `some`; a `*mut T` may freeze on the way (`?*T x = new T(..)`) |
| `none` | `?T` | |
| `S` | `T` | where `T` has an `@implicit` constructor taking an `S` (planned, not supported yet) |
| `N` | `S`, and `S` → `N` | `N` an `@implicit` [`ext`](../items/ext.md) type of `S` (*since 0.0.7*); the bits are unchanged |

Owner mutability converts only at the top of a type. Inside other types the owner types must match exactly
(*invariance*): `[*mut T]` does not convert to `[*T]`, `&mut *mut T` not to `&mut *T`, `Box[*mut T]` not to
`Box[*T]`. Through a mutable link it would be unsound: with `&mut *T r = &mut m` for `m: *mut T`, `*r = frozen` would
make a frozen object mutable through `m`. Under an immutable link, or for a container value that is moved as a whole,
it would be sound, but oof keeps the rule uniform (move the elements one by one to freeze them).

When the type arguments of a generic call are inferred, an argument `*mut T` takes the type `*T` that the expected
type asks for: `Pair[u8, *i32] p = Pair(7, new 40)` is a `Pair[u8, *i32]`.

The conversions from an owner to a link and from an array or growable array to a slice link apply to places and to
value expressions. A value expression is first stored in a temporary, which lives until the end of the enclosing
statement, or until the end of the variable's scope if the conversion initializes a declaration (as for `&e`, see
[Places and values](../expr/index.md#places-and-values)).

```oof
[u32; 3] a = [1, 2, 3]
[]u32 s = &a              // &[u32; 3] converts to []u32
&Point r = new Point(1, 2) // the owner is stored in a temporary that lives as long as r
```

`u32`/`i32` do not convert implicitly to `f32` (16 777 217 is the first integer `f32` cannot represent), and the
64-bit integers `u64`, `i64`, `usize`, `isize` convert implicitly to no floating point type; `as` converts them with
rounding. A rejected numeric conversion is reported with the reason, this table and the explicit form (*since 0.0.4*):

```text
Error: mismatched types: expected `f32`, found `u32`
   │ Help: convert explicitly with `as f32` (rounds to the nearest value), or use `f64`, which represents every value exactly
   │ Note 1: `u32` does not convert implicitly to `f32`: `f32` represents every integer exactly only up to 2^24 = 16777216, …
```

## Unifying branches

The branches of an `if`/`else`, the arms of a `match` and the elements of a list literal must agree on one type.
If the context expects a type `T`, each of them is converted to `T`. Otherwise the type is that of the first
(non-diverging) branch, arm or element to whose type all the others convert implicitly; if there is none, the
expression is ill-typed. Read-only links to arrays of the same element type but different lengths, such as
string literals, meet in the slice type: `if c { "yes" } else { "no" }` has type `[]char` (*since 0.0.7*).

## Explicit conversions

`e as T` converts explicitly. In addition to all implicit conversions, `as` performs:

- integer ↔ integer: truncation or extension (two's complement); never panics,
- integer ↔ floating point: rounding toward zero, saturating at the bounds, `NaN` becomes `0`,
- `char` ↔ `u8`, `u1` → integer (`false` = 0, `true` = 1),
- enum without payload → integer (its discriminant). The reverse does not exist: `as` never fails, but an integer
  may name no variant; map the values with `match` (`match b { 0 => Color::Red, 1 => Color::Green, _ => .. }`,
  the error sketches it with the enum's variants),
- link → raw pointer of the same mutability, raw pointer ↔ `usize`; a link to an array `&[T; N]` also converts to a
  pointer to its first element (`"text" as #char`, *since 0.0.7*),
- raw pointer → raw pointer of any pointee and mutability: `p as #u8`, `p as #mut Header` (*since 0.0.7*; like
  pointer casts in C, only the type changes, the address stays). Writing through a `#mut` pointer derived from an
  immutable source remains undefined behavior ([Unsafe code](../unsafe.md#undefined-behavior)),
- between a type created with [`ext`](../items/ext.md) and its representation, if the type is declared `@explicit`
  or `@implicit`, and always in the module that declares the type.
