# `std.num`

> **Preview** (*since 0.0.8*). Tier `core`: works on every target. Nothing in the module panics or needs a runtime
> check.

Numbers: the [numeric bounds](numeric-bounds.md) and type queries (re-exported from `cix.num`), arithmetic that
reports overflow instead of panicking, integer powers and roots, and conversion between numbers and digits. All
functions are generic over `T: int` unless stated otherwise.

| Group | Functions |
|---|---|
| bounds, limits | `num`, `int`, `signed`, `unsigned`, `float`, `bits[T]()`, `min_value[T]()`, `max_value[T]()`, `is_signed[T]()` |
| checked (`none` on overflow) | `checked_add`, `checked_sub`, `checked_mul`, `checked_neg`, `checked_div`, `checked_rem` (`none` for a zero divisor and `min / -1`), `checked_shl`, `checked_shr` (`none` for an amount of at least the width), `checked_abs`, `checked_pow(base, u32 exp)` |
| wrapping (modulo 2^width) | `wrapping_add`, `wrapping_sub`, `wrapping_mul`, `wrapping_neg`, `wrapping_shl`, `wrapping_shr` (amount modulo the width), `wrapping_pow` |
| saturating | `saturating_add`, `saturating_sub`, `saturating_mul`, `saturating_pow` |
| overflowing | `overflowing_add`, `overflowing_sub`, `overflowing_mul`, `overflowing_pow`: an `Overflowing[T](value, overflowed)` |
| roots, signs | `isqrt[T: unsigned]` (the largest `r` with `r * r <= x`), `signum` (-1, 0, 1 as an `i8`) |
| digits | `count_digits(a, u32 radix) ?u32`, `digit_value(char c, u32 radix) ?u32`, `parse[T]([]char) T !ParseErr`, `parse_radix[T]([]char, u32 radix) T !ParseErr` |

`parse` accepts an optional sign (`-` only for signed types) followed by at least one digit and nothing else.
It fails with `ParseErr::EMPTY` without a digit, `INVALID_DIGIT` for any other character, `OVERFLOW` for a number out
of range and `INVALID_RADIX` for a base outside 2 to 36: `parse[i8]("-128")` is `-128`, `parse[u8]("256")` fails
with `OVERFLOW`. The letters `a`–`z` (either case) are the digits from 10. The text methods `s.parse_u64()`
and `s.parse_i64()` of `std.str` are `parse` for these two types.

```oof
use std.io
use std.num

u8 main() {
    io::println(num::checked_add(200u8, 100u8) ?? 255) // 255: the sum 300 does not fit in u8
    io::println(num::saturating_mul(-3i8, 100i8))     // -128
    io::println(num::isqrt(1000000u32))               // 1000
    0
}
```
