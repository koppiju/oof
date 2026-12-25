# Numeric bounds

A [generic function](../types/generics.md) for numbers needs to calculate with a type that it does not know. The numeric
bounds make this possible. A type parameter `T: int` stands for any integer type, and the function may use the
operators of integers on it:

```oof
use std.io
use std.num::{ int }

T sum_of_squares[T: int]([]T values) {
    mut T total = 0
    for v in values { total += v * v }
    total
}

u8 main() {
    io::println(f"{sum_of_squares([1u8, 2, 3])} {sum_of_squares([-100i64, 100])}")
    0
}
```

```text
14 20000
```

There are five bounds. They are traits of the module `std.num`:

| Bound | Stands for | Allows |
|---|---|---|
| `num` | every integer and float type | `+ - * /`, comparisons, `as` from and to numbers and other `num` parameters |
| `int` | `u8`…`u64`, `usize`, `i8`…`i64`, `isize` | in addition `%`, `& \| ^ ~`, `<< >>` |
| `signed` | `i8`…`i64`, `isize` | in addition the sign `-x` |
| `unsigned` | `u8`…`u64`, `usize` | the same as `int` |
| `float` | `f32`, `f64` | the same as `num`, and the sign `-x` |

A stronger bound fulfils a weaker one: a `T: signed` can be passed where `int` or `num` is required. `u1` and `char`
are not numbers; convert them with `as` first.

The generic code costs nothing at run time. For `u8`, the compiler generates the same code as for a function that is
written with `u8`, with the same checks for overflow.

## Implied traits

Each bound includes `Copy`, `Clone`, `Eq`, `Ord` and `Fmt`. So a `T: int` can be copied, compared, limited with
`a.max(b)` or `a.clamp(lo, hi)`, and written into an f-string.

## Closed membership

The bounds stand for exactly the listed types and cannot be implemented for others, not even for an `ext` type of a
number. They promise a machine number with built-in operations.

```oof,error
use std.num::{ int }

struct BigInt([u64] digits)

impl int for BigInt {}          // error: only the compiler implements `int`
```

```text
error: `int` cannot be implemented explicitly
```

For types of your own, declare a trait with the operations that you need.

## Literals

The compiler checks a generic function once, for all types at the same time. Therefore a literal must fit into *every*
type that the parameter can stand for:

```oof,error
use std.num::{ int }

T next[T: int](T x) { x + 1 }
T far[T: int](T x) { x + 300 }           // error: `T` could be `u8`
```

```text
error: integer literal `300` does not fit in every type `T: int` may stand for: not in `i8` and `u8`
```

| Bound | Integer literals | Float literals |
|---|---|---|
| `int`, `num` | 0 to 127 | no |
| `signed` | -128 to 127 | no |
| `unsigned` | 0 to 255 | no |
| `float` | those that `f32` represents exactly | those in the range of `f32` |

Take other values as parameters, or convert them: `300 as T` gives a different number if `T` is too small.

## Type queries

The properties of the actual type are constants of the type parameter:

```oof
use std.io
use std.num::{ int }

u0 describe[T: int]() {
    io::println(f"{T::BITS} bits, from {T::MIN} to {T::MAX}, signed: {T::SIGNED}")
}

u8 main() {
    describe[i8]()
    describe[u16]()
    0
}
```

```text
8 bits, from -128 to 127, signed: true
16 bits, from 0 to 65535, signed: false
```

They exist on the types themselves, too: `u16::MAX`. The module `cix.num` has the same properties as functions:

| Constant | Function of `cix.num` | Result |
|---|---|---|
| `T::BITS` | `bits[T: num]() u32` | the width in bits |
| `T::MIN` | `min_value[T: int]() T` | the smallest value |
| `T::MAX` | `max_value[T: int]() T` | the largest value |
| `T::SIGNED` | `is_signed[T: num]() u1` | whether the type has negative values |
