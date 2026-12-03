# std.atomic

Typed atomic integers, for hand-written lock-free code and interrupt flags.

```oof
use std.atomic::{ Atomic }
```

`Atomic[T]` holds an integer that is only ever accessed with the atomic instructions of [`cix.atomic`](cix.md#cixatomic),
so its operations are safe, also through a read-only link: no ordinary load can see a write half done. Every method
takes `this` by read-only link, so one atomic can be shared. The operations without a suffix are sequentially
consistent. An ordering must be a constant where the instruction is chosen, so the weaker orderings are separate
methods (`load_relaxed`, `load_acquire`, `store_relaxed`, `store_release`) rather than a parameter.

The atomics need no runtime check and no link counting. Every method is `@nowait @nopanic @noalloc`.

## Items

```oof
pub use cix.num::{int}
pub struct Atomic[T: int](T value)
```

`int` is re-exported from [`cix.num`](cix.md#cixnum): the bound of the integer types. `Exchange[T]` is the result
type of `compare_exchange`, from `cix.atomic`: `@copy pub struct Exchange[T: int](pub T previous, pub u1 exchanged)`.

| Method | Description |
|---|---|
| `pub Self init(T value)` | An atomic integer holding `value`: `Atomic[u32](0)`. |
| `pub T .load()` | The value. |
| `pub T .load_relaxed()` | The value; orders nothing else. |
| `pub T .load_acquire()` | The value; the accesses after it are not moved before it. |
| `pub u0 .store(T v)` | Replaces the value with `v`. |
| `pub u0 .store_relaxed(T v)` | Replaces the value with `v`; orders nothing else. |
| `pub u0 .store_release(T v)` | Replaces the value with `v`; the accesses before it are not moved after it. |
| `pub T .swap(T v)` | Replaces the value with `v` and returns the previous one. |
| `pub Exchange[T] .compare_exchange(T expected, T desired)` | Replaces the value with `desired` if it equals `expected`. Returns the value found (`previous`) and whether it was replaced (`exchanged`). |
| `pub T .fetch_add(T v)` | Adds `v` (wrapping) and returns the previous value. |
| `pub T .fetch_sub(T v)` | Subtracts `v` (wrapping) and returns the previous value. |
| `pub T .fetch_and(T v)` | `value &= v`; returns the previous value. |
| `pub T .fetch_or(T v)` | `value \|= v`; returns the previous value. |
| `pub T .fetch_xor(T v)` | `value ^= v`; returns the previous value. |
| `pub T .fetch_min(T v)` | `value = min(value, v)`; returns the previous value. |
| `pub T .fetch_max(T v)` | `value = max(value, v)`; returns the previous value. |

## Example

```oof
use std.io
use std.atomic::{ Atomic }

u8 main() {
    hits := Atomic[u64](0)
    discard hits.fetch_add(1)
    discard hits.fetch_add(1)
    previous := hits.swap(10)
    e := hits.compare_exchange(10, 11)
    io::println(f"{previous} {e.previous} {e.exchanged} {hits.load()}")
    0
}
```

```text
2 10 true 11
```
