# `std.bits`

> **Preview** (*since 0.0.8*). Tier `core`: works on every target; nothing panics.

Bit operations on integers (`T: int`), defined for every input:

| Function | Result |
|---|---|
| `count_ones`, `count_zeros`, `leading_zeros`, `trailing_zeros`, `leading_ones`, `trailing_ones` | counts as `u32` (the width for an all-zero / all-one input) |
| `rotate_left(x, u32 n)`, `rotate_right(x, u32 n)` | `x` rotated by `n` modulo the width |
| `reverse_bits`, `swap_bytes` | the bits / bytes in reverse order |
| `is_power_of_two[T: unsigned]`, `next_power_of_two[T: unsigned] ?T` | `none` if the next power is out of range |
| `to_be`, `to_le`, `from_be`, `from_le` | byte order conversion (no-ops where the target already uses that order) |
| `test(x, u32 i) u1`, `set`, `clear`, `toggle` | single bits of an integer used as a set; positions beyond the width are never set and leave `x` unchanged |
