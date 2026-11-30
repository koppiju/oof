# `std.mem`

> **Preview** (*since 0.0.8*). Tier `core` (`append` and `to_array` need the heap); nothing fails or panics.

Safe operations on slices and growable arrays of copy types. Each one means exactly the element-wise assignments that describe it
(`dst[i] = src[i]`), including the link counts of elements that are links, so they are safe for every `T: Copy`.
For plain data the C compiler turns the loops into `memcpy` and `memset`; raw byte copies are `cix.mem` (unsafe).

| Function | Result |
|---|---|
| `size_of[T]() usize` | the size of a `T` in bytes |
| `copy([]mut T dst, []T src) usize` | copies the common prefix, returns its length |
| `fill([]mut T dst, T value)` | sets every element |
| `append(&mut [T] out, []T items)` | appends copies of the elements |
| `to_array([]T items) [T]` | a new growable array with copies of the elements |
| `swap_elements([]mut T a, []mut T b) usize` | exchanges the common prefix, returns its length |

Slices of different lengths are not an error: the operations work on the common prefix and say how much they did.
Sequences are compared with the operators: `a == b` and `a < b` compare element by element.
