# Primitive types

The primitive types are the numbers, the truth values and the characters. All other types are built from them.

```oof
# use std.io
# u8 main() {
u8 age = 36                    // a whole number from 0 to 255
i32 temperature = -4           // a whole number with a sign
f64 height = 1.62              // a floating point number
u1 ready = age > 18            // a truth value: `true` or `false`
char initial = 'A'             // a byte of text
io::println(f"{age} {temperature} {height} {ready} {initial}")
#     0
# }
```

```text
36 -4 1.62 true A
```

| Type | Values | Size in bytes |
|---|---|---|
| `u8`, `u16`, `u32`, `u64` | whole numbers from 0, with 8, 16, 32, 64 bits | 1, 2, 4, 8 |
| `i8`, `i16`, `i32`, `i64` | whole numbers with a sign (two's complement) | 1, 2, 4, 8 |
| `usize`, `isize` | whole numbers as large as an address, for lengths and indexes | 8 |
| `f32`, `f64` | floating point numbers (IEEE 754) | 4, 8 |
| `u1` | `false`, `true` | 1 |
| `char` | one byte of text | 1 |
| `u0` | no value | 0 |
| `never` | none: for expressions that never end | 0 |

- **`u1`** is the type of comparisons and conditions. It is not a number: there is no arithmetic with it, and it
  becomes a number only through a conversion (`ready as u8` is 0 or 1).
- **`char`** and `u8` are different types, although both are one byte. `c as u8` and `65u8 as char` convert between
  them.
- **`u0`** is the result of functions that return nothing. Variables, parameters, fields and array elements cannot have
  this type.

The numeric types have constants and functions of their own, such as `u8::MAX` and `u32::parse("17")`; see
[std.num](../../../stdlib-reference/book/num.html).

## Functions that never return

A function with the result type `never` does not return to its caller, because it ends the program or runs forever. A
call of it can stand where any value is needed:

```oof
use sal.rt
use std.io

never fail(u8 code) {
    io::println("giving up")
    rt::exit(code)               // ends the program
}

u8 digit(char c) {
    if c >= '0' && c <= '9' { c as u8 - '0' as u8 } else { fail(2) }
}

u8 main() {
    io::println(f"{digit('7')}")
    0
}
```

```text
7
```

`return`, `break`, `continue` and an endless `loop` have the type `never` too (see
[Diverging expressions](../expr/index.md#diverging-expressions)). The compiler checks that the end of a function with
the result type `never` cannot be reached. In an [`extern` block](../items/extern.md), it is the result type of C
functions that do not return. Like `u0`, `never` cannot be the type of a variable, parameter, field or array element.

## Integer arithmetic

Integer arithmetic never gives a wrong result silently. If the exact result does not fit the type, the program
[panics](../errors.md#panics):

```oof,panic
# use std.io
# u8 main() {
mut u8 level = 200
for step in 0u8..3 {
    level += 10 * step
    io::println(f"{level}")
}
for step in 0u8..3 {
    level += 30                   // panics in the first round: 260 does not fit `u8`
    io::println(f"{step} {level}")
}
#     0
# }
```

- `+`, `-` and `*` panic if the result does not fit (*overflow*).
- `/` and `%` panic if the right operand is zero, and for the smallest value of a signed type divided by `-1`, whose
  result does not fit.
- Shifts panic if the amount is negative or not smaller than the number of bits.

Where overflow is intended, the [wrapping and saturating
operators](../expr/operators.md#wrapping-and-saturating-arithmetic) `+%` and `+|` are used. The functions of
[std.num](../../../stdlib-reference/book/num.html) such as `try_add` report an overflow instead of panicking.

If the compiler sees that an operation always fails, it reports an error:

```oof,error
# u8 main() {
x := 200u8 + 100         // error: 300 does not fit `u8`
#     x
# }
```

**When a check is left out.** The compiler removes a check that it can prove unnecessary. For this, it follows the range
of values that a variable can have: through constants, conversions (`b as i64` of a `u8` is from 0 to 255), masks,
remainders and comparisons. Here, no check remains:

```oof,static
u32 checksum([]u8 bytes) {
    mut h := 0u32
    for b in bytes { h = (h * 131 + b as u32) % 65521 }
    h
}

u8 main() {
    if checksum(&[1u8, 2, 3]) == 17426 { 0 } else { 1 }
}
```

The checks that remain are listed in the [instrumentation report](../hbc/report.md#arithmetic-checks).

For arithmetic on an index in a loop (`a[i * n + j]` in a loop over `j`), the program checks once before the loop
whether any round could fail. If not, it runs the loop without these checks, otherwise with all of them.

## Floating point arithmetic

Floating point numbers follow the standard IEEE 754: results are rounded to the nearest number of the type. The
operations never panic. A division by zero gives infinity or `NaN` ("not a number").

While a program runs, the same operation with the same arguments always has the same result, also when the compiler
computes it in advance. In particular, `a * b + c` is always rounded twice ([`fma`](../../stdlib-reference/book/math.html#float-fma)
rounds once), and very small numbers are not replaced by zero. All operations have the same results on every system,
except `sin`, `cos`, `tan`, `exp`, `exp2`, `ln`, `log2`, `log10` and `pow`: they come from the C library of the system, so
their last digits may differ on another one. The sign of a `NaN` cannot be observed in safe code: it is printed as `nan`,
and `copy_sign` treats it as positive. Flags for clang that could change this, such as `-ffast-math`, are errors.
