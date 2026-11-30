# `std.atomic`

> **Preview** (*since 0.0.8*). Tier `core`: works on every target with atomic instructions.

`Atomic[T: int]` is an integer that is only accessed with atomic instructions, for hand-written lock-free code and
interrupt flags. Its methods take a read-only link, so one atomic can be shared:

```oof
use std.atomic::{Atomic}

hits := Atomic[u64](0)
discard hits.fetch_add(1)
io::println(hits.load())
```

| Method | Result |
|---|---|
| `load()`, `load_relaxed()`, `load_acquire()` | the value |
| `store(v)`, `store_relaxed(v)`, `store_release(v)` | replaces the value |
| `swap(v)` | replaces the value, returns the previous one |
| `compare_exchange(expected, desired)` | `Exchange[T](previous, exchanged)` |
| `fetch_add`, `fetch_sub` (wrapping), `fetch_and`, `fetch_or`, `fetch_xor`, `fetch_min`, `fetch_max` | updates the value, returns the previous one |

The operations without a suffix are sequentially consistent. Since the ordering of an atomic instruction must be
a constant, the weaker orderings are separate methods rather than a parameter. The atomics need no runtime check
and no link counting: the address of the value only ever reaches atomic instructions.
