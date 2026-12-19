# Numeric bounds

> **Preview** (*since 0.0.8*).

Five traits of `cix.num`, re-exported by `std.num`, stand for the machine number types. A type parameter bounded by
one of them can use the built-in operators, literals and `as` conversions of those types in a generic body:

```oof
use std.num::{int}

T sum_of_squares[T: int]([]T values) {
    mut T total = 0
    for v in values { total += v * v }
    total
}
```

| Bound | Stands for | Unlocks in a generic body |
|---|---|---|
| `num` | every integer and float type | `+ - * /`, `== != < <= > >=`, `as` from and to numbers and other `num` parameters |
| `int` | `u8`…`u64`, `usize`, `i8`…`i64`, `isize` | in addition `%`, `& \| ^ ~`, `<< >>` |
| `signed` | `i8`…`i64`, `isize` | in addition unary `-` |
| `unsigned` | `u8`…`u64`, `usize` | as `int` |
| `float` | `f32`, `f64` | in addition unary `-` |

A stronger bound satisfies a weaker one: a `T: signed` can be passed where `int` or `num` is required. `u1` and
`char` are not numbers: arithmetic on them needs `as`.

## Closed membership

The compiler implements the traits for exactly the listed types. They cannot be implemented by hand, not even for
an `ext` type of a number: the bounds promise a machine number, one register with built-in operations.

```text
error: `int` cannot be implemented explicitly
  --> main.oof:2:1
   |  impl int for BigInt {}
   = note: `int` is implemented by the compiler for exactly `i8`, `i16`, …, `usize`; it cannot be implemented for other types
   = hint: declare a trait of your own for the operations the type needs
```

## Implied traits

Each bound implies `Copy`, `Clone`, `Eq`, `Ord` and `Fmt`: a `T: int` can be copied, compared, limited with
`a.max(b)` or `a.clamp(lo, hi)` (`std.cmp`) and written into an f-string.

## Literals

An untyped literal can take the type of a bounded parameter only if it fits *every* type of the bound, because the
generic function is checked once for all of them, not per instance:

| Bound | Integer literals | Float literals |
|---|---|---|
| `int` | 0 to 127 | no |
| `signed` | -128 to 127 | no |
| `unsigned` | 0 to 255 | no |
| `num` | 0 to 127 | no |
| `float` | exactly representable in `f32` | yes (within the range of `f32`) |

```text
error: integer literal `300` does not fit in every type `T: int` may stand for: not in `i8` and `u8`
   |  T f[T: int](T x) { x + 300 }
   |                        ^^^ this literal has type `T`, which may be `i8` or `u8`
```

Other values come from conversions (`300 as T` truncates for narrow instances), from parameters, or from the type
queries below.

## Cost

After monomorphization a bounded parameter is an ordinary number type, and its operations are the operations of
that type, with the same checks: `+` on a `T: int` instantiated with `u8` is checked for overflow exactly like `+`
on `u8`. Generic numeric code costs nothing.

## Type queries

Properties of a numeric type are functions of `cix.num` (also re-exported by `std.num`), constants after
monomorphization:

| Function | Result |
|---|---|
| `bits[T: num]() u32` | the width in bits |
| `min_value[T: int]() T` | the smallest value |
| `max_value[T: int]() T` | the largest value |
| `is_signed[T: num]() u1` | whether the type has negative values |
