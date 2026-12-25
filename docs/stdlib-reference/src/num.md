# std.num

The integer types' constants (`u32::MAX`), text to number conversion (`u32::parse("42")`), and arithmetic that says what
happens when a result does not fit into its type. The operators `+`, `-` and `*` panic in that case; the methods of
this module return `none`, wrap around, or stop at the largest or smallest value instead.

```oof
use std.io

u8 main() {
    x := 200u8
    io::println(u8::MAX)
    io::println(x.try_add(100) == none)
    io::println(x.saturating_add(100))
    io::println(x.wrapping_add(100))

    n := u32::parse("42") catch { 0 }
    io::println(n + 1)
    0
}
```

```text
255
true
255
44
43
```

No `use` is needed for the constants and methods: they belong to the number types. In generic code, they are available
for a type parameter with the bound `T: int` (`T::MAX`, `a.wrapping_add(b)`). In the signatures below, `T` stands for
the integer type itself.

Nothing in this module panics, waits or allocates: every function and method is declared `@nowait @nopanic @noalloc`
([capabilities](../../language-reference/book/items/capabilities.html)), so none of them adds a runtime check to a
program.

The constants and mathematical functions of `f32` and `f64` are in [`std.math`](math.md), operations on single bits in
[`std.bits`](bits.md).

## Constants of the integer types

### `T::MIN`, `T::MAX` {#int-MIN}

```oof,item
pub T MIN
pub T MAX
```

The smallest and the largest value of the type: `i8::MIN` is -128, `u32::MIN` is 0, `u8::MAX` is 255.

### `T::BITS` {#int-BITS}

```oof,item
pub u32 BITS
```

The width of the type in bits: `u16::BITS` is 16.

### `T::SIGNED` {#int-SIGNED}

```oof,item
pub u1 SIGNED
```

Whether the type has negative values: `i32::SIGNED` is `true`, `u32::SIGNED` is `false`.

## Text to integers

### `T::parse` {#int-parse}

```oof,item
pub T parse([]char text) !ParseErr
```

The decimal number written in `text`: `i32::parse("-42")`. The text consists of an optional sign (`+`, or `-` for a
signed type) and at least one digit, and nothing else: no spaces and no `_`. Fails with a [`ParseErr`](#ParseErr).

```oof
use std.io

u8 main() {
    for text in ["42", "256", "4x", ""] {
        n := u8::parse(text) catch e {
            io::println(f"'{text}': {e}")
            continue
        }
        io::println(f"'{text}' is {n}")
    }
    0
}
```

```text
'42' is 42
'256': Overflow
'4x': InvalidDigit
'': Empty
```

### `T::parse_radix` {#int-parse_radix}

```oof,item
pub T parse_radix([]char text, u32 radix) !ParseErr
```

Like `parse`, for a number in the base `radix` from 2 to 36: `u32::parse_radix("ff", 16)` is 255. The letters `a` to
`z` and `A` to `Z` are the digits from 10. A prefix like `0x` is not accepted.

### `ParseErr` {#ParseErr}

```oof,item
@copy
pub enum ParseErr(
    /// The text has no digit (`""`, `"-"`; for a float also `"."`).
    Empty,
    /// A character is not a digit of the base, or a sign the type cannot have (`-` for an unsigned type); for a float
    /// also a character out of place (a second `.`, `e` before any digit) or an exponent without digits (`"1e"`).
    InvalidDigit,
    /// The number is out of the range of the type.
    Overflow,
    /// The base is outside 2 to 36.
    InvalidRadix,
)
```

Why a text could not be converted into a number.

## Text to floating point numbers

### `T::parse` {#float-parse}

```oof,item
pub T parse([]char text) !ParseErr
```

The number written in `text`: `f64::parse("-2.5e-3")`. The text consists of

- an optional sign, `+` or `-`,
- decimal digits with at most one `.` and at least one digit: `"1"`, `"1.5"`, `".5"`, `"5."`,
- an optional exponent: `e` or `E`, an optional sign and at least one digit, as in `"1e-7"`.

`inf`, `infinity` and `nan`, in upper or lower case and with an optional sign, are the special values. Nothing else is
accepted, neither spaces nor `_`.

The result is the value of the type closest to the written number, the same as for a literal in the source code. A
number beyond the range of the type is not an error but infinite: `f64::parse("1e400")` gives `inf`. A number too close
to zero gives zero. Every finite number that is [formatted](../../language-reference/book/expr/format.html) with `{x}`
and parsed again gives the same value.

Fails with `Empty` if the text has no digit, and with `InvalidDigit` if it is not a number for another reason.

```oof
use std.io

u8 main() {
    for text in ["6.02e23", "0.1", "-1e400", "1.5.2"] {
        x := f64::parse(text) catch e {
            io::println(f"{text}: {e}")
            continue
        }
        io::println(x)
    }
    0
}
```

```text
6.02e+23
0.1
-inf
1.5.2: InvalidDigit
```

## Arithmetic that returns `none`

These methods return the exact result, or `none` where it does not fit into the type. Handle that case with `else`:
`total := a.try_add(b) else return none`.

### `try_add`, `try_sub`, `try_mul` {#int-try_add}

```oof,item
pub ?T .try_add(T b)
pub ?T .try_sub(T b)
pub ?T .try_mul(T b)
```

Sum, difference and product: `200u8.try_add(100)` is `none`.

### `try_div`, `try_rem` {#int-try_div}

```oof,item
pub ?T .try_div(T b)
pub ?T .try_rem(T b)
```

The quotient, rounded toward zero, and the remainder, which has the sign of `this`. The result is `none` if `b` is 0,
and for `T::MIN` divided by -1, whose quotient is larger than `T::MAX`.

### `try_neg`, `try_abs` {#int-try_neg}

```oof,item
pub ?T .try_neg()
pub ?T .try_abs()
```

The negative and the absolute value of `this`. For a signed type, the result is `none` only for `T::MIN`: `-128i8` has
no positive counterpart. For an unsigned type, `try_neg` is `none` for every value except 0.

### `try_pow` {#int-try_pow}

```oof,item
pub ?T .try_pow(u32 exp)
```

`this` to the power `exp`: `10u32.try_pow(9)` is 1000000000, `10u32.try_pow(10)` is `none`.

### `try_shl`, `try_shr` {#int-try_shl}

```oof,item
pub ?T .try_shl(u32 n)
pub ?T .try_shr(u32 n)
```

`this` shifted left or right by `n` bits, or `none` if `n` is not smaller than the width of the type. Bits that are
shifted out are lost; that is not an error.

## Arithmetic that wraps around

These methods drop the bits of the result that do not fit, so the values continue at the other end of the range:
`200u8.wrapping_add(100)` is 44, `i8::MAX.wrapping_add(1)` is -128. Checksums, hash functions and counters that may
start over use this kind of arithmetic.

### `wrapping_add`, `wrapping_sub`, `wrapping_mul` {#int-wrapping_add}

```oof,item
pub T .wrapping_add(T b)
pub T .wrapping_sub(T b)
pub T .wrapping_mul(T b)
```

Sum, difference and product.

### `wrapping_neg` {#int-wrapping_neg}

```oof,item
pub T .wrapping_neg()
```

The negative of `this`; `T::MIN` stays `T::MIN` for a signed type.

### `wrapping_pow` {#int-wrapping_pow}

```oof,item
pub T .wrapping_pow(u32 exp)
```

`this` to the power `exp`.

### `wrapping_shl`, `wrapping_shr` {#int-wrapping_shl}

```oof,item
pub T .wrapping_shl(u32 n)
pub T .wrapping_shr(u32 n)
```

`this` shifted left or right by the remainder of `n` divided by the width of the type: shifting a `u8` by 9 shifts it by
1.

## Arithmetic that stops at the limits

These methods return the largest value of the type where the exact result is larger, and the smallest value where it is
smaller: `200u8.saturating_add(100)` is 255, `3u8.saturating_sub(5)` is 0.

### `saturating_add`, `saturating_sub`, `saturating_mul` {#int-saturating_add}

```oof,item
pub T .saturating_add(T b)
pub T .saturating_sub(T b)
pub T .saturating_mul(T b)
```

Sum, difference and product.

### `saturating_pow` {#int-saturating_pow}

```oof,item
pub T .saturating_pow(u32 exp)
```

`this` to the power `exp`.

## Arithmetic that reports whether it wrapped

### `overflowing_add`, `overflowing_sub`, … {#int-overflowing_add}

```oof,item
pub Overflowing[T] .overflowing_add(T b)
pub Overflowing[T] .overflowing_sub(T b)
pub Overflowing[T] .overflowing_mul(T b)
pub Overflowing[T] .overflowing_pow(u32 exp)
```

The same results as the `wrapping_` methods, together with a flag that says whether the exact result was out of range.

```oof
use std.io

u8 main() {
    r := 16u8.overflowing_mul(17)
    io::println(f"{r.value} {r.overflowed}")
    0
}
```

```text
16 true
```

### `Overflowing` {#Overflowing}

```oof,item
@copy
pub struct Overflowing[T: int](pub T value, pub u1 overflowed)
```

The result of the `overflowing_` methods. The type is declared in [`cix.arith`](cix.md#cixarith).

## Other methods

### `signum` {#int-signum}

```oof,item
pub i8 .signum()
```

The sign of `this`: -1, 0 or 1.

### `isqrt` {#unsigned-isqrt}

```oof,item
pub T .isqrt()
```

The integer square root, rounded down: `17u32.isqrt()` is 4. Only unsigned types have this method.

### `count_digits` {#int-count_digits}

```oof,item
pub ?u32 .count_digits(u32 radix)
```

The number of digits `this` has in the base `radix`, without a sign: `255u32.count_digits(16)` is 2. Zero has one digit.
The result is `none` if `radix` is not between 2 and 36.

### `digit_value` {#char-digit_value}

```oof,item
pub ?u32 .digit_value(u32 radix)
```

The value of a character as a digit in the base `radix`: `'7'` is 7, `'f'` and `'F'` are 15 in base 16. The result is
`none` if the character is not a digit of the base.

## Bounds for generic code

### `num`, `int`, `signed`, `unsigned`, `float` {#num}

```oof,item
pub trait num {}
pub trait int {}
pub trait signed {}
pub trait unsigned {}
pub trait float {}
```

The kinds of numbers, as bounds of type parameters: `T: int` accepts every integer type, `T: num` every number. The
traits are declared in [`cix.num`](cix.md#cixnum) and re-exported here; the compiler implements them. See
[numeric bounds](../../language-reference/book/stdlib/numeric-bounds.html).

```oof
use std.io
use std.num::{ int }

// the sum of the elements, or `none` if it does not fit
?T sum[T: int]([]T xs) {
    mut T total = 0
    for x in xs { total = total.try_add(x) else return none }
    total
}

u8 main() {
    io::println(sum([1u8, 2, 3]) else 0)
    io::println(sum([200u8, 100]) == none)
    0
}
```

```text
6
true
```
