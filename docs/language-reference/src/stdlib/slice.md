# `std.slice`

> **Preview** (*since 0.0.8*). Tier `core`: nothing allocates, fails or panics.

| Function | Result |
|---|---|
| `index_of(s, &x) ?usize`, `last_index_of`, `contains`, `count` (`T: Eq`) | searching |
| `starts_with(s, prefix) u1` (`T: Eq`) | whether `s` begins with `prefix` |
| `min(s) ?T`, `max(s) ?T` (`T: Ord + Copy`) | `none` for an empty slice |
| `is_sorted(s)` (`T: Ord`) | ascending order |
| `sort([]mut T s)` (`T: Ord + Copy`) | in place, stable (insertion sort: for short or nearly sorted slices) |
| `binary_search(s, &x) ?usize` (`T: Ord`) | an index of `x` in the sorted `s` |
| `reverse([]mut T s)` (`T: Copy`) | in place |

A `[]mut T` is passed as `&mut a` for an array or growable array `a`.
