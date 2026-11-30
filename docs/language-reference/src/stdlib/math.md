# `std.math`

> **Preview** (*since 0.0.8*). Tier `core`: works on every target. On targets without a C library the math
> functions will come from `cix.libcalls` (planned).

Floating point mathematics, generic over `T: float` (`f32`, `f64`):

| Group | Contents |
|---|---|
| constants (`f64`) | `PI`, `TAU`, `E`, `SQRT_2`, `LN_2`, `LN_10` |
| from `cix.math` | `abs`, `min`, `max` (ignore NaN), `minimum`, `maximum` (NaN-propagating), `pow`, `powi`, `sqrt`, `sin`, `cos`, `tan`, `exp`, `exp2`, `log`, `log2`, `log10` |
| from `cix.cmp` | `floor`, `ceil`, `trunc`, `round` (halfway away from zero), `round_even` |
| from `cix.float` | `fma`, `mul_add`, `copy_sign`, `is_nan`, `is_infinite`, `is_finite` |
| written in oof | `clamp(x, lo, hi)`, `signum`, `to_degrees`, `to_radians`, `lerp(a, b, t)`, `hypot(a, b)` (no overflow for large legs) |
