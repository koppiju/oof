# std.atomic

Integers that several threads can change at the same time without a lock. An operation on an `Atomic` happens as a whole:
no other thread sees it half done, and no addition is lost.

```oof
use std.io
use std.atomic::{ Atomic }

u8 main() {
    hits := Atomic[u64](0)
    discard hits.fetch_add(1)
    discard hits.fetch_add(1)
    io::println(hits.load())

    previous := hits.swap(10)
    io::println(f"{previous} {hits.load()}")
    0
}
```

```text
2
2 10
```

Atomics are the basis of counters, flags and hand-written data structures without locks. For values that are more than
one integer, use a [`sync` global](../../language-reference/book/concurrency.html) with a `lock` block.

All methods take their receiver as a read-only link, so an `Atomic` can be shared and does not need to be `mut`. They
never wait, panic or allocate (`@nowait @nopanic @noalloc`).

## Memory order

Processors and compilers reorder memory accesses of a thread. A thread that sees a new value of an atomic therefore does not
necessarily see the other values written before it. The methods without a suffix prevent this: all threads see their
operations in one common order (*sequentially consistent*). Use them unless you have a reason not to.

The methods with a suffix promise less and can be faster:

- `_relaxed` promises nothing about other accesses. It is enough for a counter that is only read at the end.
- `store_release` and `load_acquire` belong together: a thread that loads the stored value also sees everything the other
  thread wrote before it stored it.

## The type

### `Atomic` {#Atomic}

```oof,item
@affine
pub struct Atomic[T: int]
```

An integer of the type `T` that is only accessed atomically. It is moved, not copied: threads that count in a copy would
not see each other's changes. `x.load()` copies its value.

### `Atomic()` {#atomic-init}

```oof,item
pub Self init(T value)
```

An atomic with the given value: `Atomic[u32](0)`.

## Reading and writing

### `load`, `load_acquire`, `load_relaxed` {#atomic-load}

```oof,item
pub T .load()
pub T .load_acquire()
pub T .load_relaxed()
```

The current value.

### `store`, `store_release`, `store_relaxed` {#atomic-store}

```oof,item
pub u0 .store(T v)
pub u0 .store_release(T v)
pub u0 .store_relaxed(T v)
```

Replaces the value with `v`.

### `swap` {#atomic-swap}

```oof,item
pub T .swap(T v)
```

Replaces the value with `v` and returns the previous one.

### `compare_exchange` {#atomic-compare_exchange}

```oof,item
pub Exchange[T] .compare_exchange(T expected, T desired)
```

Replaces the value with `desired` if it is `expected`, and leaves it unchanged otherwise. The result tells what
happened. This way a thread can change a value only if no other thread was faster:

```oof
use std.io
use std.atomic::{ Atomic }

u8 main() {
    state := Atomic[u32](0)
    first := state.compare_exchange(0, 1)
    second := state.compare_exchange(0, 2)
    io::println(f"{first.exchanged} {second.exchanged} {second.previous}")
    0
}
```

```text
true false 1
```

### `Exchange` {#Exchange}

```oof,item
@copy
pub struct Exchange[T: int](pub T previous, pub u1 exchanged)
```

The result of `compare_exchange`: the value that was found, and whether it was replaced. The type is declared in
[`cix.atomic`](cix.md#cixatomic).

## Changing the value

Each of these methods combines the value with `v`, stores the result and returns the **previous** value. Drop it with
`discard` if you don't need it.

### `fetch_add`, `fetch_sub` {#atomic-fetch_add}

```oof,item
pub T .fetch_add(T v)
pub T .fetch_sub(T v)
```

Adds or subtracts `v`. A result that does not fit into the type wraps around.

### `fetch_and`, `fetch_or`, `fetch_xor` {#atomic-fetch_and}

```oof,item
pub T .fetch_and(T v)
pub T .fetch_or(T v)
pub T .fetch_xor(T v)
```

Combines the bits of the value and `v` with "and", "or" or "exclusive or".

### `fetch_min`, `fetch_max` {#atomic-fetch_min}

```oof,item
pub T .fetch_min(T v)
pub T .fetch_max(T v)
```

Stores the smaller or the larger of the value and `v`.
