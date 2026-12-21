# Primitive types

| Type | Values | Size (bytes) |
|---|---|---|
| `u0` | the single value of the empty tuple; used as "no value" | 0 |
| `u1` | `false`, `true` | 1 |
| `char` | a byte, `0 ..= 255` | 1 |
| `u8`, `u16`, `u32`, `u64` | unsigned integers of 8, 16, 32, 64 bits | 1, 2, 4, 8 |
| `i8`, `i16`, `i32`, `i64` | two's complement signed integers | 1, 2, 4, 8 |
| `usize`, `isize` | unsigned / signed integers of the target's pointer width | 4 or 8 |
| `f32`, `f64` | IEEE 754 binary32 / binary64 | 4, 8 |
| `never` | none: the type of expressions that do not complete (*since 0.0.8*) | 0 |

`u0` is the return type of functions that return no value. It must not be the type of a variable, parameter, field or
array element.

`never` has no values. It is the type of expressions that never complete (`return`, `break`, a panic, an endless
`loop`) and the return type of *diverging* functions, functions that do not return to their caller, such as
`sal.rt::exit`. An expression of type `never` converts to every type, so a call of a diverging function can stand
where a value is expected:

```oof
never fail(i32 code) {
    io::println("giving up")
    sal.rt::exit(code as u8)        // never returns either
}

u8 digit(char c) {
    if c >= '0' && c <= '9' { return c as u8 - 48 }
    fail(2)                         // no value needed after it
}
```

The body of a function returning `never` must not complete: its last expression must itself have type `never`.
Code after a call of a diverging function is unreachable. Like `u0`, `never` is not the type of a variable,
parameter, field or array element. In an [`extern` block](../items/extern.md) it is the return type of C functions
that do not return (`_Noreturn void exit(int)`).

`u1` is the boolean type: the type of `true` and `false`, of comparisons and of conditions (*since 0.0.7*; until 0.0.6
it was spelled `bool`). It is not an integer type: arithmetic is not defined on it, and it converts to integers only
explicitly (`b as u8`). `bool` is no longer a type name; using it is an error whose fix writes `u1`.

`char` is a distinct type from `u8`: it represents a byte of text. Conversions between `char` and the integer types
are explicit (`c as u8`, `65u8 as char`).

## Integer arithmetic

Arithmetic on integers is checked: if the mathematical result of `+`, `-`, `*`, or of a shift whose amount is not
smaller than the bit width, is not representable in the operand type, the program panics. Division and remainder
by zero panic; `MIN / -1` for signed types panics. Wrapping, saturating and unchecked variants are provided by the
standard library.

In builds with the `--release` profile the compiler may omit overflow checks; division by zero is always checked.

*Since 0.0.12 (preview)*, an operation that panics whenever it runs is a compile error: arithmetic whose operands are
constants and whose result does not fit the type (``200u8 + 100``: *the result 300 does not fit `u8`*), a division
or remainder by a constant zero, a shift by a constant amount that is negative or not smaller than the bit width
(`1u8 << 9`). *Preview:* so is such an operation on variables whose values the compiler's range analysis knows
(`x + 3` after `u32 x = u32::MAX`), if it fails for every value they can have when it runs. See
[Operations that always fail](../../../compiler-reference/book/warnings.html#operations-that-always-fail).

The compiler removes the overflow check of a `+`, `-` or `*` that it proves unable to overflow *(since 0.0.3)*: it
follows the ranges of integer variables through constants, conversions from narrower types (`b as i64` for a `u8`
is in `0..=255`), remainders, masks and comparisons, so the counter of `while i < n { ..; i += 1 }` and a hash
`h = (h * 131 + b as i64) % M` run without checks. It also knows the range of a field that every store in the
program keeps in bounds (`this.state = (this.state * a + c) % m`), unless the field is written through a link or
raw pointer to it or is reachable by foreign code. *Preview:* it also knows the elements of an array variable
that is only ever assigned literals of constants and of which no `mut` link or `[]mut` slice is taken
(`a := [3u8, 5, 6]`: `a[i]` and every element of `a[1..]` are in `3..=6`). *Since 0.2.8, preview*, the result
of a saturating `+|` or `-|` has the range of the exact operation clamped to the type (`x +| 1` of a `u8 x <= 9` is
in `1..=10`, `n -| k` is never below 0). The observable behaviour does not change:
an operation that can overflow keeps its check. `--hbc=full` keeps every check.

Index arithmetic that grows with the counter of a `for j in lo..hi` loop (`a[i * n + j]` with unsigned `i` and `n`
that do not change in the loop) is checked once before the loop, for the last value of `j`: if neither the
arithmetic nor the bounds check of a fixed-length array or slice can fail, a copy of the loop without these checks
runs; otherwise the loop runs with all its checks and panics exactly where it would have *(since 0.0.3)*.

## Floating point arithmetic

Floating point operations follow IEEE 754 with round-to-nearest-even. They never panic.
