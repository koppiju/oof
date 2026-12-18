# std.num

Numbers: the numeric bounds and the limits of each type, arithmetic that reports overflow instead of panicking,
integer powers and roots, and conversion between numbers and their digits.

```oof
use std.num
use std.num::{ int, ParseErr }
```

Nothing in this module panics or needs a runtime check: overflow is part of every result. The plain operators
`+`, `-` and `*` stay checked (and are reported where the compiler cannot prove them safe); these functions are the
explicit alternatives. Every function is `@nowait @nopanic @noalloc`. They are generic over the integer types
(`T: int`) unless stated otherwise.

## Bounds and limits

```oof
pub use cix.num::{num, int, signed, unsigned, float, bits, min_value, max_value, is_signed}
pub use cix.arith::{Overflowing}
```

The [numeric bounds](../../language-reference/book/stdlib/numeric-bounds.html) `num`, `int`, `signed`, `unsigned`
and `float`, and the type queries, re-exported from [`cix.num`](cix.md#cixnum): `bits[T]()` (the width in bits),
`min_value[T]()`, `max_value[T]()` and `is_signed[T]()`. `Overflowing[T]` is the result of the overflowing
operations, `@copy pub struct Overflowing[T: int](pub T value, pub u1 overflowed)`: the wrapped value and whether
the exact result was out of range.

## Checked: `none` on overflow

| Function | Description |
|---|---|
| `pub ?T checked_add[T: int](T a, T b)` | `a + b`, or `none` if the sum is out of range. |
| `pub ?T checked_sub[T: int](T a, T b)` | `a - b`, or `none` if the difference is out of range. |
| `pub ?T checked_mul[T: int](T a, T b)` | `a * b`, or `none` if the product is out of range. |
| `pub ?T checked_neg[T: int](T a)` | `-a`, or `none` if it is out of range (the minimum of a signed type, every nonzero unsigned value). |
| `pub ?T checked_div[T: int](T a, T b)` | `a / b` rounded toward zero, or `none` if `b` is zero or the quotient is out of range (`min_value() / -1`). |
| `pub ?T checked_rem[T: int](T a, T b)` | The remainder of `a / b` (with the sign of `a`), or `none` where `checked_div` is `none`. |
| `pub ?T checked_shl[T: int](T a, u32 n)` | `a << n`, or `none` if `n` is at least the width of `T`. Bits shifted out are lost. |
| `pub ?T checked_shr[T: int](T a, u32 n)` | `a >> n`, or `none` if `n` is at least the width of `T`. |
| `pub ?T checked_abs[T: int](T a)` | The absolute value, or `none` for the minimum of a signed type. |
| `pub ?T checked_pow[T: int](T base, u32 exp)` | `base` to the power `exp`, or `none` if the result is out of range. |

## Wrapping: modulo 2^width

| Function | Description |
|---|---|
| `pub T wrapping_add[T: int](T a, T b)` | `a + b` modulo 2^width. |
| `pub T wrapping_sub[T: int](T a, T b)` | `a - b` modulo 2^width. |
| `pub T wrapping_mul[T: int](T a, T b)` | `a * b` modulo 2^width. |
| `pub T wrapping_neg[T: int](T a)` | `-a` modulo 2^width. |
| `pub T wrapping_shl[T: int](T a, u32 n)` | `a << (n mod width)`. |
| `pub T wrapping_shr[T: int](T a, u32 n)` | `a >> (n mod width)`, arithmetic for signed and logical for unsigned types. |
| `pub T wrapping_pow[T: int](T base, u32 exp)` | `base` to the power `exp` modulo 2^width. |

## Saturating: clamped to the range of the type

| Function | Description |
|---|---|
| `pub T saturating_add[T: int](T a, T b)` | `a + b`, clamped to the range of `T`. |
| `pub T saturating_sub[T: int](T a, T b)` | `a - b`, clamped to the range of `T`. |
| `pub T saturating_mul[T: int](T a, T b)` | `a * b`, clamped to the range of `T`. |
| `pub T saturating_pow[T: int](T base, u32 exp)` | `base` to the power `exp`, clamped to the range of `T`. |

## Overflowing: the wrapped value and a flag

| Function | Description |
|---|---|
| `pub Overflowing[T] overflowing_add[T: int](T a, T b)` | `a + b` modulo 2^width, and whether the exact sum is out of range. |
| `pub Overflowing[T] overflowing_sub[T: int](T a, T b)` | `a - b` modulo 2^width, and whether the exact difference is out of range. |
| `pub Overflowing[T] overflowing_mul[T: int](T a, T b)` | `a * b` modulo 2^width, and whether the exact product is out of range. |
| `pub Overflowing[T] overflowing_pow[T: int](T base, u32 exp)` | `base` to the power `exp` modulo 2^width (by squaring), and whether the exact power is out of range. |

## Roots and signs

| Function | Description |
|---|---|
| `pub T isqrt[T: unsigned](T x)` | The integer square root: the largest `r` with `r * r <= x`. |
| `pub i8 signum[T: int](T a)` | -1, 0 or 1 as `a` is negative, zero or positive. |

## Digits and parsing

```oof
pub errset ParseErr ( EMPTY, INVALID_DIGIT, OVERFLOW, INVALID_RADIX )
```

| Item | Description |
|---|---|
| `ParseErr` | Why `parse` rejected its text: `EMPTY` (no digit: `""`, `"-"`), `INVALID_DIGIT` (a character that is not a digit of the base, or a sign the type cannot have, such as `-` for an unsigned type), `OVERFLOW` (the number is out of the range of the type), `INVALID_RADIX` (a base outside 2 to 36). |
| `pub ?u32 count_digits[T: int](T a, u32 radix)` | The number of digits of `a` in base `radix` (2 to 36), without a sign; 1 for zero. `none` for another radix. |
| `pub ?u32 digit_value(char c, u32 radix)` | The value of the digit `c` in base `radix` (`'7'` is 7, `'f'` and `'F'` are 15), or `none` if `c` is not a digit of the base. |
| `pub T parse_radix[T: int]([]char text, u32 radix) !ParseErr` | The number written in `text` in base `radix` (2 to 36): an optional sign (`+`, or `-` for signed types) and at least one digit, nothing else (no spaces, no prefix like `0x`). The letters `a`–`z` and `A`–`Z` are the digits from 10. |
| `pub T parse[T: int]([]char text) !ParseErr` | The decimal number written in `text`: `num::parse[i32]("-42")`. |

The methods `s.parse_u64()` and `s.parse_i64()` of text ([`std.str`](str.md)) are `parse` for these two types.

## Example

```oof
use std.io
use std.num

u8 main() {
    io::println(num::checked_add(200u8, 100u8) ?? 255)
    io::println(f"{num::wrapping_add(200u8, 100u8)} {num::saturating_mul(-3i8, 100i8)} {num::isqrt(1000000u32)}")
    o := num::overflowing_mul(16u8, 17u8)
    io::println(f"{o.value} {o.overflowed} {num::max_value[i16]()} {num::bits[u64]()}")
    n := num::parse_radix[u32]("ff", 16) catch { 0 }
    io::println(n)
    bad := num::parse[u8]("256") catch e {
        io::println(f"error: {e}")
        0
    }
    io::println(bad)
    0
}
```

```text
255
44 -128 1000
16 true 32767 64
255
error: OVERFLOW
0
```
