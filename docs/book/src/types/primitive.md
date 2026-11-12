# Primitive types

| Type | Values | Size (bytes) |
|---|---|---|
| `u0` | the single value of the empty tuple; used as "no value" | 0 |
| `bool` | `false`, `true` | 1 |
| `char` | a byte, `0 ..= 255` | 1 |
| `u8`, `u16`, `u32`, `u64` | unsigned integers of 8, 16, 32, 64 bits | 1, 2, 4, 8 |
| `i8`, `i16`, `i32`, `i64` | two's complement signed integers | 1, 2, 4, 8 |
| `usize`, `isize` | unsigned / signed integers of the target's pointer width | 4 or 8 |
| `f32`, `f64` | IEEE 754 binary32 / binary64 | 4, 8 |

`u0` is the return type of functions that return no value. It must not be the type of a variable, parameter, field or
array element.

`char` is a distinct type from `u8`: it represents a byte of text. Conversions between `char` and the integer types
are explicit (`c as u8`, `65u8 as char`).

## Integer arithmetic

Arithmetic on integers is checked: if the mathematical result of `+`, `-`, `*`, or of a shift whose amount is not
smaller than the bit width, is not representable in the operand type, the program panics. Division and remainder
by zero panic; `MIN / -1` for signed types panics. Wrapping, saturating and unchecked variants are provided by the
standard library.

In builds with the `--release` profile the compiler may omit overflow checks; division by zero is always checked.

## Floating point arithmetic

Floating point operations follow IEEE 754 with round-to-nearest-even. They never panic.
