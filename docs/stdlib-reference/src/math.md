# std.math

Mathematics with floating point numbers: constants like π, roots, powers, trigonometric functions, rounding, and the
limits of `f32` and `f64`.

```oof
use std.io
use std.math

u8 main() {
    r := 2.0
    io::println(f"{math::PI * r * r:.3}")
    io::println(3.0.hypot(4.0))
    io::println((-2.5).floor())
    io::println((-1.0).sqrt().is_nan())
    io::println(f64::EPSILON)
    0
}
```

```text
12.566
5
-3
true
2.220446049250313e-16
```

The functions are methods of `f32` and `f64`, so they need no `use`; only the constants of the module (`math::PI`) do.
In generic code, the methods are available for a type parameter with the bound `T: float`. In the signatures below, `T`
stands for the type of the number, `f32` or `f64`.

No method fails. Where a result does not exist, it is NaN ("not a number"), and where it is too large, it is infinite,
as the standard for floating point numbers, IEEE 754, defines it: `(-1.0).sqrt()` is NaN. All methods are declared
`@nowait @nopanic @noalloc @pure` ([capabilities](../../language-reference/book/items/capabilities.html)).

## Constants

### `PI`, `TAU` {#PI}

```oof,item
pub f64 PI = 3.141592653589793
pub f64 TAU = 6.283185307179586
```

The number π, the ratio of the circumference of a circle to its diameter, and τ = 2π, a full turn in radians.

### `E` {#E}

```oof,item
pub f64 E = 2.718281828459045
```

Euler's number, the base of the natural logarithm.

### `SQRT_2` {#SQRT_2}

```oof,item
pub f64 SQRT_2 = 1.4142135623730951
```

The square root of 2.

### `LN_2`, `LN_10` {#LN_2}

```oof,item
pub f64 LN_2 = 0.6931471805599453
pub f64 LN_10 = 2.302585092994046
```

The natural logarithms of 2 and 10.

## Limits of `f32` and `f64`

These constants belong to the types: `f64::MAX`, `f32::EPSILON`.

### `f64::MAX`, `f64::MIN` {#max-min}

```oof,item
pub f64 MAX = 1.7976931348623157e308
pub f64 MIN = -1.7976931348623157e308
pub f32 MAX = 3.40282347e38
pub f32 MIN = -3.40282347e38
```

The largest and the smallest finite value.

### `f64::MIN_POSITIVE` {#f64-MIN_POSITIVE}

```oof,item
pub f64 MIN_POSITIVE = 2.2250738585072014e-308
pub f32 MIN_POSITIVE = 1.17549435e-38
```

The smallest positive value with full precision. Smaller positive values exist, but they have fewer significant digits
(they are *subnormal*).

### `f64::EPSILON` {#f64-EPSILON}

```oof,item
pub f64 EPSILON = 2.220446049250313e-16
pub f32 EPSILON = 1.1920929e-7
```

The difference between 1.0 and the next larger value, a measure of the precision of the type.

### `f64::INFINITY`, `f64::NEG_INFINITY` {#f64-INFINITY}

```oof,item
pub f64 INFINITY = 1.0 / 0.0
pub f64 NEG_INFINITY = -1.0 / 0.0
pub f32 INFINITY = 1.0 / 0.0
pub f32 NEG_INFINITY = -1.0 / 0.0
```

Positive and negative infinity.

### `f64::NAN` {#f64-NAN}

```oof,item
pub f64 NAN = 0.0 / 0.0
pub f32 NAN = 0.0 / 0.0
```

"Not a number", the result of operations like `0.0 / 0.0`. NaN is not equal to any value, not even to itself, so test for
it with `x.is_nan()`.

## Roots and powers

### `sqrt` {#float-sqrt}

```oof,item
pub T .sqrt()
```

The square root; NaN for a negative number.

### `hypot` {#float-hypot}

```oof,item
pub T .hypot(T b)
```

The length of the longest side of a right triangle whose other sides are `this` and `b`: `3.0.hypot(4.0)` is 5. Large
arguments do not overflow on the way.

### `pow`, `powi` {#float-pow}

```oof,item
pub T .pow(T b)
pub T .powi(i32 n)
```

`this` to the power `b`, and to the integer power `n`.

### `exp`, `exp2` {#float-exp}

```oof,item
pub T .exp()
pub T .exp2()
```

e and 2 to the power `this`.

### `ln`, `log2`, `log10` {#float-ln}

```oof,item
pub T .ln()
pub T .log2()
pub T .log10()
```

The logarithms to the base e, 2 and 10. The logarithm of 0 is negative infinity, that of a negative number NaN.

## Trigonometry

### `sin`, `cos`, `tan` {#float-sin}

```oof,item
pub T .sin()
pub T .cos()
pub T .tan()
```

Sine, cosine and tangent of an angle in radians.

### `to_degrees`, `to_radians` {#float-to_degrees}

```oof,item
pub T .to_degrees()
pub T .to_radians()
```

Convert an angle from radians to degrees and from degrees to radians.

## Rounding

### `floor`, `ceil` {#float-floor}

```oof,item
pub T .floor()
pub T .ceil()
```

The nearest integral value that is not above (`floor`) or not below (`ceil`) `this`: `(-2.5).floor()` is -3,
`(-2.5).ceil()` is -2. The result is still a floating point number.

### `trunc` {#float-trunc}

```oof,item
pub T .trunc()
```

`this` without its fractional part: `(-2.5).trunc()` is -2.

### `round`, `round_even` {#float-round}

```oof,item
pub T .round()
pub T .round_even()
```

The nearest integral value. They differ for a number exactly between two: `round` goes away from zero (`2.5` becomes 3),
`round_even` to the even one (`2.5` becomes 2).

## Minimum, maximum and range

### `min`, `max` {#float-min}

```oof,item
pub T .min(T b)
pub T .max(T b)
```

The smaller and the larger of two numbers. If one of them is NaN, the result is the other one.

### `minimum`, `maximum` {#float-minimum}

```oof,item
pub T .minimum(T b)
pub T .maximum(T b)
```

The smaller and the larger of two numbers, but NaN if one of them is NaN. These methods also order the two zeros: -0.0 is
smaller than 0.0.

### `clamp` {#float-clamp}

```oof,item
pub T .clamp(T lo, T hi)
```

`this`, limited to the range from `lo` to `hi`: `1.7.clamp(0.0, 1.0)` is 1. NaN stays NaN. `lo` must not be greater than
`hi`.

### `lerp` {#float-lerp}

```oof,item
pub T .lerp(T b, T t)
```

The point between `this` and `b` at the fraction `t` of the way: `10.0.lerp(20.0, 0.25)` is 12.5. For `t` below 0 or
above 1, the point lies outside.

## Sign

### `abs` {#float-abs}

```oof,item
pub T .abs()
```

The absolute value.

### `signum` {#float-signum}

```oof,item
pub T .signum()
```

-1, 0 or 1 with the sign of `this`; NaN for NaN.

### `copy_sign` {#float-copy_sign}

```oof,item
pub T .copy_sign(T sign)
```

The absolute value of `this` with the sign of `sign`.

## Multiply and add

### `fma` {#float-fma}

```oof,item
pub T .fma(T b, T c)
```

`this * b + c`, rounded once instead of twice, so the result is more precise. On processors without an instruction for
it, this is slow.

### `mul_add` {#float-mul_add}

```oof,item
pub T .mul_add(T b, T c)
```

`this * b + c`, rounded once where the processor has an instruction for it, and otherwise rounded twice. Use it for speed,
and `fma` where the precision matters.

## Kinds of values

### `is_nan` {#float-is_nan}

```oof,item
pub u1 .is_nan()
```

Whether the value is NaN.

### `is_infinite`, `is_finite` {#float-is_infinite}

```oof,item
pub u1 .is_infinite()
pub u1 .is_finite()
```

Whether the value is positive or negative infinity, and whether it is an ordinary number (neither infinite nor NaN).

## Bounds for generic code

### `float` {#float}

```oof,item
pub trait float {}
```

The bound of a type parameter that can be `f32` or `f64`, declared in [`cix.num`](cix.md#cixnum). See
[numeric bounds](../../language-reference/book/stdlib/numeric-bounds.html).
