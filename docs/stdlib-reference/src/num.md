# std.num

Numbers: the limits of each integer type, parsing integers and floating point numbers, and arithmetic that
reports overflow instead of panicking, as constants, associated functions and methods of the number types
themselves.

```oof
use std.num
```

The prelude loads this module into every program, so its methods, associated functions and constants need
no `use`; a `use std.num` is needed only to name its items through the module (`num::x`).

With the module in the program, every integer type (`u8` .. `u64`, `usize`, `i8` .. `i64`, `isize`) has the
constants `T::MIN`, `T::MAX`, `T::BITS` and `T::SIGNED`, the functions `T::parse` and `T::parse_radix`, and the
arithmetic methods below: `u32::MAX`, `u32::parse("42")`, `x.try_add(1)`, `n.isqrt()`. They are declared once
for all integer types, by an impl for every type of the bound `int` (`impl T: int`); in generic code with
`T: int` they are available on `T` too (`T::MAX`, `a.wrapping_add(b)`). The floating point types `f32` and `f64`
have `T::parse` (`impl T: float`, [below](#parsing-floating-point-numbers)); their constants and mathematics are
in [`std.math`](math.md).

Nothing here panics or needs a runtime check: overflow is part of every result. The plain operators `+`, `-` and
`*` stay checked (and are reported where the compiler cannot prove them safe); these methods are the explicit
alternatives. Every function and method is `@nowait @nopanic @noalloc`. The receiver is a number, copied.

*Since 0.0.9-preview* (D-2026-12-17c) the methods that return `none` instead of panicking follow the `try_`
convention of the standard library: `try_add`, `try_sub`, `try_mul`, `try_neg`, `try_div`, `try_rem`, `try_shl`,
`try_shr`, `try_abs` and `try_pow` were called `checked_add` and so on before. A call with the old name is an error
that names the new one, with a fix that renames it.

## Bounds

```oof
pub use cix.num::{num, int, signed, unsigned, float}
pub use cix.arith::{Overflowing}
```

The [numeric bounds](../../language-reference/book/stdlib/numeric-bounds.html) `num`, `int`, `signed`,
`unsigned` and `float`, re-exported from [`cix.num`](cix.md#cixnum). `Overflowing[T]` is the result of the
overflowing methods, `@copy pub struct Overflowing[T: int](pub T value, pub u1 overflowed)`: the wrapped value and
whether the exact result was out of range.

## Constants

| Constant | Description |
|---|---|
| `pub T MIN = min_value[T]()` | The smallest value of the type: `i8::MIN` is -128, `u32::MIN` is 0. |
| `pub T MAX = max_value[T]()` | The largest value of the type: `u8::MAX` is 255. |
| `pub u32 BITS = bits[T]()` | The width of the type in bits: `u16::BITS` is 16. |
| `pub u1 SIGNED = is_signed[T]()` | Whether the type has negative values: `i32::SIGNED` is `true`, `u32::SIGNED` is `false`. |

## Parsing

```oof
@copy
pub enum ParseErr( Empty, InvalidDigit, Overflow, InvalidRadix )
```

`ParseErr`: why `parse` rejected its text. `Empty`: no digit (`""`, `"-"`; for a float also `"."`);
`InvalidDigit`: a character that is not a digit of the base, or a sign the type cannot have (`-` for an unsigned
type); for a float also a character out of place (a second `.`, an `e` before any digit) or an exponent without
digits (`"1e"`); `Overflow`: the integer is out of the range of the type; `InvalidRadix`: a base outside 2 to 36.

| Function | Description |
|---|---|
| `pub T MIN = min_value[T]()` | The smallest value of the type: `i8::MIN` is -128, `u32::MIN` is 0. |
| `pub T MAX = max_value[T]()` | The largest value of the type: `u8::MAX` is 255. |
| `pub u32 BITS = bits[T]()` | The width of the type in bits: `u16::BITS` is 16. |
| `pub u1 SIGNED = is_signed[T]()` | Whether the type has negative values: `i32::SIGNED` is `true`, `u32::SIGNED` is `false`. |
| `pub T parse_radix([]char text, u32 radix) !ParseErr` | The number written in `text` in base `radix` (2 to 36): an optional sign (`+`, or `-` for signed types) and at least one digit, nothing else (no spaces, no prefix like `0x`). The letters `a`-`z` and `A`-`Z` are the digits from 10. Errors: `Empty`, `InvalidDigit`, `Overflow`, `InvalidRadix`. `parse_radix[u32]("ff", 16)` is 255. |
| `pub T parse([]char text) !ParseErr` | The decimal number written in `text`: `num::parse[i32]("-42")!`. See `parse_radix` for the syntax and the errors. |

### Parsing floating point numbers

*Since 0.0.9.* Declared for `f32` and `f64` by `impl T: float`:

| Function | Description |
|---|---|
| `pub T parse([]char text) !ParseErr` | The number written in `text`, rounded to the nearest `T` (ties to even): `f64::parse("-2.5e-3")!`, `f32::parse("0.1")!`. Errors: `Empty` (no digit), `InvalidDigit` (any other text that is not a number). |

The syntax is an optional sign (`+` or `-`), decimal digits with at most one `.` and at least one digit (`"1"`,
`"1.5"`, `".5"`, `"5."`), and an optional exponent: `e` or `E`, an optional sign and at least one digit
(`"6.02e23"`, `"1E-7"`). `inf`, `infinity` and `nan` in any mix of cases, after an optional sign, are the special
values. Nothing else is accepted: no spaces around the number, no `_` between digits, no hexadecimal floats.

The result is correctly rounded for every input, however many digits it has: it is the value the literal with the
same text has, `f32::parse("0.1")!` is the `f32` nearest to 0.1 (not the `f64` nearest to it, rounded again), and
subnormal values are rounded exactly. As in Rust, a number beyond the range of the type is not an error but
infinite (`f64::parse("1e400")!` is `f64::INFINITY`, `"-1e400"` gives `-inf`), and a number too small for the type
is zero with its sign (`"1e-400"` gives `0`, `"-1e-400"` gives `-0`). Formatting is the counterpart:
[`{x}`](../../language-reference/book/expr/format.html) writes as many digits as needed for the text to read back
as the same value, so `f64::parse(x.to_str())!` is `x` for every finite `x`.

The function checks the syntax itself and leaves the conversion to the C library's `strtod` and `strtof` (through
the language runtime), which round correctly on Linux (glibc) and macOS. The text is passed on with at most 800
significant digits and a digit standing for the rest, which rounds the same, so no input allocates or needs an
unbounded buffer. The C library reads `.` as the decimal point because the runtime never changes the locale from
the "C" locale every C program starts in.

## Arithmetic methods

| Method | Description |
|---|---|
| `pub ?T .try_add(T b)` | `this + b`, or `none` if the sum is out of range. |
| `pub ?T .try_sub(T b)` | `this - b`, or `none` if the difference is out of range. |
| `pub ?T .try_mul(T b)` | `this * b`, or `none` if the product is out of range. |
| `pub ?T .try_neg()` | `-this`, or `none` if it is out of range (the minimum of a signed type, every nonzero unsigned value). |
| `pub ?T .try_div(T b)` | `this / b` rounded toward zero, or `none` if `b` is zero or the quotient is out of range (`T::MIN / -1`). |
| `pub ?T .try_rem(T b)` | The remainder of `this / b` (with the sign of `this`), or `none` where `try_div` is `none`. |
| `pub ?T .try_shl(u32 n)` | `this << n`, or `none` if `n` is at least the width of `T`. Bits shifted out are lost. |
| `pub ?T .try_shr(u32 n)` | `this >> n`, or `none` if `n` is at least the width of `T`. |
| `pub ?T .try_abs()` | The absolute value of `this`, or `none` for the minimum of a signed type. |
| `pub ?T .try_pow(u32 exp)` | `this` to the power `exp`, or `none` if the result is out of range. |
| `pub T .wrapping_add(T b)` | `this + b` modulo 2^width. |
| `pub T .wrapping_sub(T b)` | `this - b` modulo 2^width. |
| `pub T .wrapping_mul(T b)` | `this * b` modulo 2^width. |
| `pub T .wrapping_neg()` | `-this` modulo 2^width. |
| `pub T .wrapping_shl(u32 n)` | `this << (n mod width)`. |
| `pub T .wrapping_shr(u32 n)` | `this >> (n mod width)`. |
| `pub T .wrapping_pow(u32 exp)` | `this` to the power `exp` modulo 2^width. |
| `pub T .saturating_add(T b)` | `this + b`, clamped to the range of `T`. |
| `pub T .saturating_sub(T b)` | `this - b`, clamped to the range of `T`. |
| `pub T .saturating_mul(T b)` | `this * b`, clamped to the range of `T`. |
| `pub T .saturating_pow(u32 exp)` | `this` to the power `exp`, clamped to the range of `T`. |
| `pub Overflowing[T] .overflowing_add(T b)` | `this + b` modulo 2^width, and whether the exact sum is out of range. |
| `pub Overflowing[T] .overflowing_sub(T b)` | `this - b` modulo 2^width, and whether the exact difference is out of range. |
| `pub Overflowing[T] .overflowing_mul(T b)` | `this * b` modulo 2^width, and whether the exact product is out of range. |
| `pub Overflowing[T] .overflowing_pow(u32 exp)` | `this` to the power `exp` modulo 2^width (by squaring), and whether the exact power is out of range. |
| `pub i8 .signum()` | -1, 0 or 1 as `this` is negative, zero or positive. |
| `pub ?u32 .count_digits(u32 radix)` | The number of digits of `this` in base `radix` (2 to 36), without a sign; 1 for zero. `none` for another radix. |

## Methods of the unsigned types and of `char`

| Method | Description |
|---|---|
| `pub T .isqrt()` | The integer square root: the largest `r` with `r * r <= this`. |
| `pub ?u32 .digit_value(u32 radix)` | The value of the character as a digit of base `radix` (`'7'` is 7, `'f'` and `'F'` are 15), or `none` if it is not a digit of the base. |

## Example

```oof
use std.io

u8 main() {
    io::println(f"{u8::MAX} {i8::MIN} {u64::BITS} {i32::SIGNED}")
    x := 200u8
    io::println(f"{x.try_add(100) else 255} {x.wrapping_add(100)} {(-3i8).saturating_mul(100)} {1000000u32.isqrt()}")
    o := 16u8.overflowing_mul(17)
    io::println(f"{o.value} {o.overflowed} {'f'.digit_value(16) else 0} {255u32.count_digits(2) else 0}")
    n := u32::parse_radix("ff", 16) catch { 0 }
    io::println(n)
    bad := u8::parse("256") catch e {
        io::println(f"error: {e}")
        0
    }
    io::println(bad)
    avogadro := f64::parse("6.02e23") catch { 0.0 }
    io::println(f"{avogadro} {f32::parse("0.1") catch { 0.0 }} {f64::parse("-1e400") catch { 0.0 }}")
    io::println(f64::parse("1.5.2") catch e { io::println(f"error: {e}"); 0.0 })
    0
}
```

```text
255 -128 64 true
255 44 -128 1000
16 true 15 8
255
error: Overflow
0
6.02e+23 0.1 -inf
error: InvalidDigit
0
```
