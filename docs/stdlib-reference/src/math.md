# std.math

Floating point mathematics: constants, the elementary functions, rounding and classification.

```oof
use std.math
```

The functions are generic over `f32` and `f64` (`T: float`). Each call compiles to one machine instruction or one
call of the C math library, and every function is `@nowait @nopanic @noalloc`. None of them fails: out-of-domain
arguments give NaN or an infinity as IEEE 754 says (`math::sqrt(-1.0)` is NaN).

## Constants

| Constant | Value |
|---|---|
| `pub f64 PI = 3.141592653589793` | π, the ratio of a circle's circumference to its diameter. |
| `pub f64 TAU = 6.283185307179586` | τ = 2π, a full turn in radians. |
| `pub f64 E = 2.718281828459045` | Euler's number, the base of the natural logarithm. |
| `pub f64 SQRT_2 = 1.4142135623730951` | The square root of 2. |
| `pub f64 LN_2 = 0.6931471805599453` | The natural logarithm of 2. |
| `pub f64 LN_10 = 2.302585092994046` | The natural logarithm of 10. |

## Re-exported intrinsics

```oof
pub use cix.num::{float}
pub use cix.math::{abs, min, max, minimum, maximum, pow, powi, sqrt, sin, cos, tan, exp, exp2, log, log2, log10}
pub use cix.cmp::{floor, ceil, trunc, round, round_even}
pub use cix.float::{fma, mul_add, copy_sign, is_nan, is_infinite, is_finite}
```

Their declarations are listed on the [`cix`](cix.md) page:

| Function | Description |
|---|---|
| `abs(x)`, `min(a, b)`, `max(a, b)` | The absolute value, the smaller and the larger value; `min` and `max` ignore a NaN operand. |
| `minimum(a, b)`, `maximum(a, b)` | The smaller and larger value, NaN if either is NaN; -0.0 is below 0.0. |
| `pow(a, b)`, `powi(a, n)` | `a` to the power `b`, or to the integer power `n` (`i32`). |
| `sqrt(x)` | The square root; NaN for negative values. |
| `sin(x)`, `cos(x)`, `tan(x)` | The trigonometric functions of `x` radians. |
| `exp(x)`, `exp2(x)` | e and 2 to the power `x`. |
| `log(x)`, `log2(x)`, `log10(x)` | The natural, base-2 and base-10 logarithms. |
| `floor(x)`, `ceil(x)`, `trunc(x)` | Rounded down, up, and toward zero. |
| `round(x)`, `round_even(x)` | Rounded to the nearest integral value, halfway cases away from zero / to the even one. |
| `fma(a, b, c)`, `mul_add(a, b, c)` | `a * b + c` with a single rounding / with a single rounding where that is faster. |
| `copy_sign(a, b)` | The magnitude of `a` with the sign of `b`. |
| `is_nan(x)`, `is_infinite(x)`, `is_finite(x)` | Classification. |

## Functions written in oof

| Function | Description |
|---|---|
| `pub T clamp[T: float](T x, T lo, T hi)` | `x` limited to `lo..=hi`: `lo` below, `hi` above, NaN stays NaN. Expects `lo <= hi`. |
| `pub T signum[T: float](T x)` | -1, 0 or 1 with the sign of `x` (0 for both zeros), NaN for NaN. |
| `pub T to_degrees[T: float](T x)` | `x` radians in degrees. |
| `pub T to_radians[T: float](T x)` | `x` degrees in radians. |
| `pub T lerp[T: float](T a, T b, T t)` | The point at the fraction `t` of the way from `a` to `b`: `a` for 0, `b` for 1; other `t` extrapolate. |
| `pub T hypot[T: float](T a, T b)` | The length of the hypotenuse of a right triangle with legs `a` and `b`, without overflow for large legs. |

## Example

```oof
use std.io
use std.math

u8 main() {
    r := 2.0
    io::println(f"{math::PI * r * r:.3} {math::hypot(3.0, 4.0)} {math::sqrt(2.0) == math::SQRT_2}")
    io::println(f"{math::floor(-2.5)} {math::round(-2.5)} {math::round_even(2.5)} {math::clamp(1.7, 0.0, 1.0)}")
    io::println(f"{math::to_degrees(math::PI)} {math::lerp(10.0, 20.0, 0.25)} {math::is_nan(math::sqrt(-1.0))}")
    0
}
```

```text
12.566 5 true
-3 -3 2 1
180 12.5 true
```

## Planned

On targets without a C library, the math functions will come from a support library of the compiler.
