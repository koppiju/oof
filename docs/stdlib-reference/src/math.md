# std.math

Floating point mathematics: constants, the elementary functions, rounding and classification, as methods of `f32`
and `f64`, and the limits of both types.

```oof
use std.math
```

The prelude loads this module into every program, so its methods, associated functions and constants need
no `use`; a `use std.math` is needed only to name its items through the module (`math::x`).

With the module in the program, `f32` and `f64` have the methods below (`x.sqrt()`, `x.floor()`, `a.hypot(b)`),
declared once by `impl T: float`, and the constants `f64::MAX`, `f64::EPSILON`, `f64::INFINITY`, ... Each method
compiles to one machine instruction or one call of the C math library and is `@nowait @nopanic @noalloc`. None of
them fails: out-of-domain arguments give NaN or an infinity as IEEE 754 says (`(-1.0).sqrt()` is NaN).

`float` is re-exported from [`cix.num`](cix.md#cixnum): `pub use cix.num::{float}`.

## Constants of the module

| Constant | Value |
|---|---|
| `pub f64 PI = 3.141592653589793` | π, the ratio of a circle's circumference to its diameter. |
| `pub f64 TAU = 6.283185307179586` | τ = 2π, a full turn in radians. |
| `pub f64 E = 2.718281828459045` | Euler's number, the base of the natural logarithm. |
| `pub f64 SQRT_2 = 1.4142135623730951` | The square root of 2. |
| `pub f64 LN_2 = 0.6931471805599453` | The natural logarithm of 2. |
| `pub f64 LN_10 = 2.302585092994046` | The natural logarithm of 10. |

## Constants of `f32` and `f64`

| Constant (`f64`) | Description |
|---|---|
| `pub f64 MAX = 1.7976931348623157e308` | The largest finite value. |
| `pub f64 MIN = -1.7976931348623157e308` | The smallest finite value, `-MAX`. |
| `pub f64 MIN_POSITIVE = 2.2250738585072014e-308` | The smallest positive normal value. |
| `pub f64 EPSILON = 2.220446049250313e-16` | The difference between 1.0 and the next larger value. |
| `pub f64 INFINITY = 1.0 / 0.0` | Positive infinity. |
| `pub f64 NEG_INFINITY = -1.0 / 0.0` | Negative infinity. |
| `pub f64 NAN = 0.0 / 0.0` | Not a number: compares unequal to every value, itself included; test it with `x.is_nan()`. |

`f32` has the same constants for its own range: `f32::MAX` is about 3.4028235e38, `f32::MIN_POSITIVE` about
1.1754944e-38, `f32::EPSILON` about 1.1920929e-7.

## Methods of `f32` and `f64`

| Method | Description |
|---|---|
| `pub T .abs()` | The absolute value. |
| `pub T .min(T b)` | The smaller of `this` and `b`; a NaN operand is ignored. |
| `pub T .max(T b)` | The larger of `this` and `b`; a NaN operand is ignored. |
| `pub T .minimum(T b)` | The smaller of `this` and `b`, NaN if either is NaN; -0.0 is below 0.0. |
| `pub T .maximum(T b)` | The larger of `this` and `b`, NaN if either is NaN; 0.0 is above -0.0. |
| `pub T .pow(T b)` | `this` to the power `b`. |
| `pub T .powi(i32 n)` | `this` to the integer power `n`. |
| `pub T .sqrt()` | The square root; NaN for negative values. |
| `pub T .sin()` | The sine of `this` radians. |
| `pub T .cos()` | The cosine of `this` radians. |
| `pub T .tan()` | The tangent of `this` radians. |
| `pub T .exp()` | e to the power `this`. |
| `pub T .exp2()` | 2 to the power `this`. |
| `pub T .ln()` | The natural logarithm. |
| `pub T .log2()` | The base-2 logarithm. |
| `pub T .log10()` | The base-10 logarithm. |
| `pub T .floor()` | The largest integral value not above `this`. |
| `pub T .ceil()` | The smallest integral value not below `this`. |
| `pub T .trunc()` | `this` rounded toward zero. |
| `pub T .round()` | `this` rounded to the nearest integral value, halfway cases away from zero. |
| `pub T .round_even()` | `this` rounded to the nearest integral value, halfway cases to the even one. |
| `pub T .fma(T b, T c)` | `this * b + c` with a single rounding. |
| `pub T .mul_add(T b, T c)` | `this * b + c`, with a single rounding where that is faster than two. |
| `pub T .copy_sign(T sign)` | The magnitude of `this` with the sign of `sign`. |
| `pub u1 .is_nan()` | Whether the value is NaN. |
| `pub u1 .is_infinite()` | Whether the value is positive or negative infinity. |
| `pub u1 .is_finite()` | Whether the value is neither infinite nor NaN. |
| `pub T .clamp(T lo, T hi)` | `this` limited to `lo..=hi`: `lo` below, `hi` above, NaN stays NaN. Expects `lo <= hi`. |
| `pub T .signum()` | -1, 0 or 1 with the sign of `this` (0 for both zeros), NaN for NaN. |
| `pub T .to_degrees()` | `this` radians in degrees. |
| `pub T .to_radians()` | `this` degrees in radians. |
| `pub T .lerp(T b, T t)` | The point at the fraction `t` of the way from `this` to `b`: `this` for 0, `b` for 1; `t` outside 0 to 1 extrapolates. One fused multiply-add. |
| `pub T .hypot(T b)` | The length of the hypotenuse of a right triangle with legs `this` and `b`, without overflow for large legs. |

## Example

```oof
use std.io
use std.math

u8 main() {
    r := 2.0
    io::println(f"{math::PI * r * r:.3} {3.0.hypot(4.0)} {r.sqrt() == math::SQRT_2}")
    io::println(f"{(-2.5).floor()} {(-2.5).round()} {2.5.round_even()} {1.7.clamp(0.0, 1.0)}")
    io::println(f"{math::PI.to_degrees()} {10.0.lerp(20.0, 0.25)} {(-1.0).sqrt().is_nan()}")
    io::println(f"{f64::INFINITY > f64::MAX} {f64::NAN.is_nan()} {1.0 + f64::EPSILON > 1.0}")
    0
}
```

```text
12.566 5 true
-3 -3 2 1
180 12.5 true
true true true
```

## Planned

On targets without a C library, the math functions will come from a support library of the compiler.
