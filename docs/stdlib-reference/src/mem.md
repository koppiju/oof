# std.mem

The size of types, the values in raw memory, and the error of an allocation that fails.

```oof
use std.io
use std.mem

u8 main() {
    io::println(mem::size_of[i64]())
    0
}
```

```text
8
```

Copying, filling and growing arrays are methods of the arrays, see [`std.array`](array.md).

### `size_of` {#size_of}

```oof,item
pub usize size_of[T]()
```

The size of a value of type `T` in bytes.

### `put`, `take`, `destroy`, `destroy_all` {#put}

```oof,item
pub unsafe u0 put[T](#mut T p, T value)
pub unsafe T take[T](#mut T p)
pub unsafe u0 destroy[T](#mut T p)
pub unsafe u0 destroy_all[T](#mut T first, usize count)
```

For containers that manage a block of memory from [`sal.heap`](sal.md#salheap) themselves.

- `put` stores a value and destroys nothing. The memory at `p` must be uninitialized.
- `take` moves the value out.
- `destroy` destroys the value: its destructor runs, the links it holds are given back, and what it owns is freed. Nothing
  happens for a type that needs no destruction, such as `u32`.
- `destroy_all` destroys the `count` values from `first` on together, so they may link to each other.

After `take` and `destroy`, the memory at `p` is uninitialized. Both panic if a link still leads to the value, unless the
compiler proves that there is none. They check nothing for types like `u32`, where such a link would stay readable. `put` has no
check: no link may lead to a value that was at `p` before. The caller guarantees that `p` points to a value that nothing
else destroys, not even a destructor that `destroy` or `destroy_all` runs. See
[values in raw memory](../../language-reference/book/unsafe.html#values-in-raw-memory).

A growable `Vector[T]` that manages its own block, like the built-in `[T]`. `sal.heap` hands out the block, `std.mem` stores,
moves and destroys the values in it, and the public methods make sure that only the first `len` places are read:

```oof
use sal.heap
use std.io
use std.mem

/// The first `len` of the `cap` places of the block at `data` hold a value, the others are uninitialized.
pub struct Vector[T](#own T data, usize len, usize cap)

impl Vector[T] {
    pub Self empty() { Self(unsafe heap::alloc[T](4)!!, 0, 4) }

    /// Appends `value`. The block may move, so no link into the vector may be alive.
    pub u0 mut.push(T value) {
        if this.len == this.cap {
            // a capacity that does not fit into a `usize` fails in `realloc`
            this.cap = this.cap.saturating_mul(2)
            unsafe heap::realloc(&mut this.data, this.cap)!!
        }
        // the place is uninitialized: `put` does not destroy what was there
        unsafe mem::put(this.data + this.len, value)
        // `len` is less than `cap` here: `+|` needs no check for an overflow
        this.len = this.len +| 1
    }

    /// Removes the last value and returns it.
    pub ?T mut.pop() {
        if this.len > 0 {
            this.len -= 1
            // `take` leaves the place uninitialized, and `len` does not count it any more
            some(unsafe mem::take(this.data + this.len))
        } else {
            none
        }
    }

    /// Destroys all values. The destructor of a value may push into the vector: each value is out of the block before it
    /// is destroyed.
    pub u0 mut.clear() {
        while this.len > 0 {
            this.len -= 1
            discard unsafe mem::take(this.data + this.len)
        }
    }

    /// A link to the value at index `i`, `none` if there is no such value.
    pub ?&T .get(usize i) {
        if i >= this.len { return none }
        some(unsafe &*(this.data + i))
    }

    /// Consumes the vector and passes every value to `consumer`, in order.
    pub u0 drain(Self self, fn u0 (T) consumer) {
        data, len, .. := self
        for i in 0..len { consumer(unsafe mem::take(data + i)) }
        unsafe heap::dealloc(data)
    }

    /// Runs when a vector goes out of scope: destroys its values, then frees the block. `destroy_all` does nothing for a
    /// type like `u32`, so this one destructor serves every `T`.
    @implicit
    pub u0 drop(Self self) {
        data, len, .. := self
        unsafe mem::destroy_all(data, len)
        unsafe heap::dealloc(data)
    }
}

/// A value that says when it is destroyed.
struct Guest(u32 id)

impl Guest {
    @implicit
    pub u0 drop(Self self) { io::println(f"guest {self.id} leaves") }
}

u8 main() {
    mut squares := Vector[u64]::empty()
    for i in 0..10u64 { squares.push(i * i) }
    if some(x) = squares.get(7) { io::println(f"square 7 is {x}") }

    mut guests := Vector[Guest]::empty()
    for id in 1..=4u32 { guests.push(Guest(id)) }
    if some(g) = guests.pop() { io::println(f"guest {g.id} goes first") }
    guests->drain((g) => io::println(f"goodbye, guest {g.id}"))

    mut last := Vector[Guest]::empty()
    last.push(Guest(5))
    io::println("the end")
    0
}
```

```text
square 7 is 49
guest 4 goes first
guest 4 leaves
goodbye, guest 1
guest 1 leaves
goodbye, guest 2
guest 2 leaves
goodbye, guest 3
guest 3 leaves
the end
guest 5 leaves
```

### `HeapErr` {#HeapErr}

```oof,item
@copy
pub enum HeapErr(
    /// No memory is left, or the size of the block (`count * sizeof(T)`) does not fit into a `usize`.
    OutOfMemory,
)
```

Why memory could not be allocated. The type is declared in [`sal.heap`](sal.md#salheap).
