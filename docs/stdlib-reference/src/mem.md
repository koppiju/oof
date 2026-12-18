# std.mem

Safe memory operations on slices and growable arrays of copy types: copying, appending, filling and exchanging
elements.

```oof
use std.mem
```

Each operation means exactly the element-wise assignments it is described by (`dst[i] = src[i]`, `out.push(x)`),
including the link counts of elements that are links, so they are safe for every `T: Copy`. For plain data the C
compiler turns the loops into `memcpy` and `memset`. Raw byte copies are [`cix.mem`](cix.md#cixmem) (unsafe).

None of them fails or panics: an operation on slices of different lengths works on their common prefix and returns
how many elements it touched. Comparing slices needs no function: `a == b` and `a < b` compare element by element.

## Functions

| Function | Description |
|---|---|
| `pub usize size_of[T]()` | The size of a value of type `T` in bytes, a constant: `mem::size_of[i64]()` is 8. |
| `pub usize copy[T: Copy]([]mut T dst, []T src)` | Copies `src[i]` to `dst[i]` for every index of the shorter slice; returns the number of elements copied. The slices cannot overlap: a `[]mut T` excludes every other link to its elements. |
| `pub u0 append[T: Copy](&mut [T] out, []T items)` | Appends copies of the elements of `items` to `out`, in order. May relocate `out`'s buffer, so no link into `out` may be alive. |
| `pub [T] to_array[T: Copy]([]T items)` | A new growable array with copies of the elements of `items`, owned by the caller. |
| `pub u0 fill[T: Copy]([]mut T dst, T value)` | Sets every element of `dst` to `value`. |
| `pub usize swap_elements[T: Copy]([]mut T a, []mut T b)` | Exchanges `a[i]` and `b[i]` for every index of the shorter slice; returns the number exchanged. |

A `[]mut T` is passed as `&mut a` for an array or growable array `a`.

## Example

```oof
use std.io
use std.mem

u8 main() {
    mut [i32; 4] a = [1, 2, 3, 4]
    mut [i32; 2] b = [0, 0]
    copied := mem::copy(&mut b, &a)
    mem::fill(&mut a, 7)
    mut grown := mem::to_array(&b)
    mem::append(&mut grown, &a)
    io::println(f"{copied} {b[1]} {grown.len} {grown == new [1, 2, 7, 7, 7, 7]} {mem::size_of[u64]()}")
    0
}
```

```text
2 2 6 true 8
```

## Planned

`align_of`, and `zeroed` (unsafe).
