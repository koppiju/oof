# std.bits

Bit operations on integers: counting, rotating and reversing bits, byte order, and the bits of an integer used as
a set.

```oof
use std.bits
```

Every function is generic over the integer types (`T: int`, or `T: unsigned` where noted), is defined for every
input (zero, the full width, positions beyond the width) and is `@nowait @nopanic @noalloc`. They compile to single
machine instructions where the target has them. `int` and `unsigned` are re-exported from
[`cix.num`](cix.md#cixnum): `pub use cix.num::{int, unsigned}`.

## Counting

| Function | Description |
|---|---|
| `pub u32 count_ones[T: int](T x)` | The number of one bits. |
| `pub u32 count_zeros[T: int](T x)` | The number of zero bits. |
| `pub u32 leading_zeros[T: int](T x)` | The number of zero bits above the highest one bit; the width for zero. |
| `pub u32 trailing_zeros[T: int](T x)` | The number of zero bits below the lowest one bit; the width for zero. |
| `pub u32 leading_ones[T: int](T x)` | The number of one bits above the highest zero bit. |
| `pub u32 trailing_ones[T: int](T x)` | The number of one bits below the lowest zero bit. |

## Rotating, reversing, powers of two

| Function | Description |
|---|---|
| `pub T rotate_left[T: int](T x, u32 n)` | `x` rotated left by `n` bits, modulo the width. |
| `pub T rotate_right[T: int](T x, u32 n)` | `x` rotated right by `n` bits, modulo the width. |
| `pub T reverse_bits[T: int](T x)` | The bits of `x` in reverse order. |
| `pub T swap_bytes[T: int](T x)` | The bytes of `x` in reverse order (`x` itself for 8-bit types). |
| `pub u1 is_power_of_two[T: unsigned](T x)` | Whether exactly one bit is set. |
| `pub ?T next_power_of_two[T: unsigned](T x)` | The smallest power of two that is at least `x` (1 for 0), or `none` if it does not fit in `T`. |

## Byte order

| Function | Description |
|---|---|
| `pub T to_be[T: int](T x)` | `x` in big-endian byte order: its bytes swapped on a little-endian target. |
| `pub T to_le[T: int](T x)` | `x` in little-endian byte order: its bytes swapped on a big-endian target. |
| `pub T from_be[T: int](T x)` | The number whose big-endian representation is `x`. |
| `pub T from_le[T: int](T x)` | The number whose little-endian representation is `x`. |

## Single bits

An integer used as a set of bit positions. Positions beyond the width are never set, and changing them leaves `x`
unchanged.

| Function | Description |
|---|---|
| `pub u1 test[T: int](T x, u32 i)` | Whether bit `i` of `x` is set (`false` beyond the width). |
| `pub T set[T: int](T x, u32 i)` | `x` with bit `i` set. |
| `pub T clear[T: int](T x, u32 i)` | `x` with bit `i` cleared. |
| `pub T toggle[T: int](T x, u32 i)` | `x` with bit `i` flipped. |

## Example

```oof
use std.io
use std.bits

u8 main() {
    x := 0b0110_1000u8
    io::println(f"{bits::count_ones(x)} {bits::leading_zeros(x)} {bits::trailing_zeros(x)}")
    io::println(f"{bits::rotate_left(x, 4)} {bits::reverse_bits(x)} {bits::swap_bytes(0x1234u16):x}")
    io::println(f"{bits::is_power_of_two(64u32)} {bits::next_power_of_two(100u32) ?? 0} {bits::next_power_of_two(200u8) == none}")
    mut u32 flags = 0
    flags = bits::set(flags, 3)
    flags = bits::toggle(flags, 0)
    io::println(f"{flags} {bits::test(flags, 3)} {bits::test(flags, 40)} {bits::clear(flags, 3)}")
    0
}
```

```text
3 1 3
134 22 3412
true 128 true
9 true false 1
```
