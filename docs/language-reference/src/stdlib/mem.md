# `std.mem`

> **Preview** (*since 0.0.8*). Tier `core`: works on every target; nothing fails or panics.

Safe operations on slices of copy types. Each one means exactly the element-wise assignments that describe it
(`dst[i] = src[i]`), including the link counts of elements that are links, so they are safe for every `T: Copy`.
For plain data the C compiler turns the loops into `memcpy` and `memset`; raw byte copies are `cix.mem` (unsafe).

| Function | Result |
|---|---|
| `size_of[T]() usize` | the size of a `T` in bytes |
| `copy([]mut T dst, []T src) usize` | copies the common prefix, returns its length |
| `fill([]mut T dst, T value)` | sets every element |
| `equal([]T a, []T b) u1` (`T: Eq`) | same length and equal elements |
| `compare([]T a, []T b) Ordering` (`T: Ord`) | the lexicographic order |
| `swap_elements([]mut T a, []mut T b) usize` | exchanges the common prefix, returns its length |

Slices of different lengths are not an error: the operations work on the common prefix and say how much they did.
