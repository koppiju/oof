# std.bits

Bit operations on integers: counting, rotating and reversing bits, byte order, and the bits of an integer used as
a set, as methods of the integer types.

```oof
use std.bits
```

The prelude loads this module into every program, so its methods, associated functions and constants need
no `use`; a `use std.bits` is needed only to name its items through the module (`bits::x`).

With the module in the program, every integer type has these methods (`x.count_ones()`, `x.rotate_left(3)`) and
the associated functions `T::from_be` and `T::from_le` (`u32::from_be(x)`); the unsigned types also have the powers
of two. They are declared by `impl T: int` and `impl T: unsigned`. Every method is defined for every input (zero,
the full width, positions beyond the width), compiles to single machine instructions where the target has them and
is `@nowait @nopanic @noalloc`. `int` and `unsigned` are re-exported from [`cix.num`](cix.md#cixnum).

The bit methods treat an integer as a set of bit positions: positions beyond the width are never set, and changing
them leaves the value unchanged. They return a new value; the receiver is copied, not changed.

## Methods of every integer type

| Method | Description |
|---|---|
| `pub u32 .count_ones()` | The number of one bits. |
| `pub u32 .count_zeros()` | The number of zero bits. |
| `pub u32 .leading_zeros()` | The number of zero bits above the highest one bit; the width for zero. |
| `pub u32 .trailing_zeros()` | The number of zero bits below the lowest one bit; the width for zero. |
| `pub u32 .leading_ones()` | The number of one bits above the highest zero bit. |
| `pub u32 .trailing_ones()` | The number of one bits below the lowest zero bit. |
| `pub T .rotate_left(u32 n)` | `this` rotated left by `n` bits (modulo the width). |
| `pub T .rotate_right(u32 n)` | `this` rotated right by `n` bits (modulo the width). |
| `pub T .reverse_bits()` | The bits of `this` in reverse order. |
| `pub T .swap_bytes()` | The bytes of `this` in reverse order. |
| `pub T .to_be()` | `this` in big-endian byte order: its bytes swapped on a little-endian target. |
| `pub T .to_le()` | `this` in little-endian byte order: its bytes swapped on a big-endian target. |
| `pub T from_be(T x)` | The number whose big-endian representation is `x`. |
| `pub T from_le(T x)` | The number whose little-endian representation is `x`. |
| `pub u1 .bit(u32 i)` | Whether bit `i` of `this` is set (`false` for `i` beyond the width). |
| `pub T .with_bit(u32 i)` | `this` with bit `i` set (`this` itself for `i` beyond the width). |
| `pub T .without_bit(u32 i)` | `this` with bit `i` cleared (`this` itself for `i` beyond the width). |
| `pub T .with_bit_flipped(u32 i)` | `this` with bit `i` flipped (`this` itself for `i` beyond the width). |

## Methods of the unsigned types

| Method | Description |
|---|---|
| `pub u1 .is_power_of_two()` | Whether `this` is a power of two (exactly one bit is set). |
| `pub ?T .next_power_of_two()` | The smallest power of two that is at least `this` (1 for 0), or `none` if it is out of range. |

## Example

```oof
use std.io

u8 main() {
    x := 0b0110_1000u8
    io::println(f"{x.count_ones()} {x.leading_zeros()} {x.trailing_zeros()}")
    io::println(f"{x.rotate_left(4)} {x.reverse_bits()} {0x1234u16.swap_bytes():x}")
    io::println(f"{64u32.is_power_of_two()} {100u32.next_power_of_two() else 0} {200u8.next_power_of_two() == none}")
    flags := 0u32.with_bit(3).with_bit_flipped(0)
    io::println(f"{flags} {flags.bit(3)} {flags.bit(40)} {flags.without_bit(3)} {u32::from_be(7u32.to_be())}")
    0
}
```

```text
3 1 3
134 22 3412
true 128 true
9 true false 1 7
```
