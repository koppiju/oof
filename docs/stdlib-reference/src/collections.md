# std.collections

Containers for many values: `Map` finds a value by its key, `Set` knows which values it contains, `Deque` is a queue with
two ends, and `Heap` always returns its largest element first.

```oof
use std.io
use std.collections::{ Map, Set }

u8 main() {
    mut Map[[char], u32] ages = [("ada", 36), ("alan", 41)]
    discard ages.insert("grace", 45)
    [char] name = "ada"
    io::println(ages.get_copy(&name) else 0)
    for (k, v) in &ages { io::println(f"{k} is {v}") }

    Set[u32] seen = [3, 1, 3, 2]
    io::println(seen.len())
    0
}
```

```text
36
ada is 36
alan is 41
grace is 45
3
```

For a simple list of values, use a [growable array](builtin-types.md#growable-arrays-t).

## What all collections have in common

**Creating one.** `Set[u32]()` is an empty set. Where a collection is expected, a list creates one with these elements:
`Set[u32] s = [1, 2]`, or `Map[u32, [char]] m = [(0, "a"), (1, "b")]` for a map. The list can also be a growable array
or a collecting `for`: `Set[u32] squares = for x in xs { x * x }`.

**Ownership.** Elements are moved into the collection and belong to it. `remove` and `pop` move them out again. Methods
such as `get` and `peek` return a *link* to an element; while the link is used, the collection cannot be changed.
Methods whose name ends in `_copy` return a copy instead and need a
[copy type](../../language-reference/book/ownership/copy-move.html).

**Failure.** The methods don't fail and don't panic; if there is nothing to return, the result is `none`. Only `m[&k]`
and `q[i]` panic if the element does not exist.

**Loops.** Every collection can be used in a `for` loop:

- `for x in &c` visits links to the elements,
- `for x in &mut c` visits mutable links, so that the loop can change the elements (`Map` and `Deque` only),
- `for x in c` uses the collection up and moves the elements out one by one.

The elements of a map are pairs: `for (k, v) in &m`.

**Printing.** If the elements can be printed, so can the collection: `{ada: 36, alan: 41}` for a map, `{3, 1, 2}` for a
set, `[1, 2]` for a deque and a heap.

## Map

A map stores values under keys. Each key exists at most once. Numbers, `char`, `u1`, text and bytes can be keys. A type of
your own can too if it implements [`Hash`](hash.md#Hash) and [`Eq`](cmp.md#Eq), which `@impl(Hash, Eq)` does.

### `Map` {#Map}

```oof,item
pub struct Map[K, V]
```

A hash table. The entries stay in the order in which they were inserted, until one is removed: then the last entry takes
its place.

### `Map()` {#map-init}

```oof,item
pub Self init()
@implicit pub Self init([(K, V)] entries)
```

An empty map, or one with the given entries. If a key appears more than once, the last value counts.

### `insert` {#map-insert}

```oof,item
pub ?V mut.insert(K key, V value)
```

Stores `value` under `key` and returns the value that was there before, or `none` if the key is new. Write
`discard m.insert(k, v)` if you don't need the result.

### `get` {#map-get}

```oof,item
pub ?&V .get(&K key)
```

A link to the value of `key`, or `none`:

```oof
use std.io
use std.collections::{ Map }

u8 main() {
    Map[u32, [char]] names = [(1, "ada"), (2, "alan")]
    if some(name) = names.get(&2) { io::println(name) }
    io::println(names.get(&3) == none)
    0
}
```

```text
alan
true
```

### `get_copy` {#map-get_copy}

```oof,item
pub ?V .get_copy(&K key)
```

A copy of the value of `key`, or `none`. The values must be of a copy type.

### `contains` {#map-contains}

```oof,item
pub u1 .contains(&K key)
```

Whether there is an entry for `key`.

### `m[&k]` {#map-index}

```oof,item
&V .index(&K key: this.contains(key))
&mut V mut.index_mut(&K key: this.contains(key))
```

The value of an existing key, to read or to change: `m[&k]`, `m[&k] = v`, `m[&k] += 1`. The key must exist; use `insert` to
add one and `get` if you are not sure. The compiler proves that it exists, for example after `if m.contains(&k)`, or
checks it when the program runs, and the program panics if it does not.

### `remove` {#map-remove}

```oof,item
pub ?V mut.remove(&K key)
```

Removes the entry of `key` and returns its value, or `none` if there was no entry.

### `clear` {#map-clear}

```oof,item
pub u0 mut.clear()
```

Removes and destroys all entries.

### `len`, `is_empty` {#map-len}

```oof,item
@pure pub usize .len()
@pure pub u1 .is_empty()
```

The number of entries, and whether there are none.

### `keys`, `values` {#map-keys}

```oof,item
pub [K] .keys()
pub [V] .values()
```

Copies of all keys, and copies of all values, in the order of the entries. They must be of a copy type.

### `key_at`, `value_at` {#map-key_at}

```oof,item
pub ?&K .key_at(usize i)
pub ?&V .value_at(usize i)
```

Links to the key and the value of the entry at position `i`, or `none` if `i` is not smaller than `len()`.

## Set

A set contains each value at most once. The elements must implement [`Hash`](hash.md#Hash) and [`Eq`](cmp.md#Eq), like the
keys of a map.

### `Set` {#Set}

```oof,item
pub struct Set[T]
```

A hash table without values. The order of the elements is that of the entries of a map.

### `Set()` {#set-init}

```oof,item
pub Self init()
@implicit pub Self init([T] elements)
```

An empty set, or one with the given elements.

### `insert` {#set-insert}

```oof,item
pub u1 mut.insert(T x)
```

Adds `x` and returns whether it is new. If the set contains an equal element already, it keeps that one, and `x` is
destroyed.

```oof
use std.io
use std.collections::{ Set }

u8 main() {
    mut seen := Set[u32]()
    for x in [3u32, 1, 3] {
        if !seen.insert(x) { io::println(f"{x} appears twice") }
    }
    0
}
```

```text
3 appears twice
```

### `contains` {#set-contains}

```oof,item
pub u1 .contains(&T x)
```

Whether `x` is an element.

### `remove` {#set-remove}

```oof,item
pub u1 mut.remove(&T x)
```

Removes `x` and returns whether it was an element.

### `clear` {#set-clear}

```oof,item
pub u0 mut.clear()
```

Removes all elements.

### `len`, `is_empty` {#set-len}

```oof,item
@pure pub usize .len()
@pure pub u1 .is_empty()
```

The number of elements, and whether there are none.

### `elements` {#set-elements}

```oof,item
pub [T] .elements()
```

Copies of all elements. They must be of a copy type.

## Deque

A queue to which elements can be added, and from which they can be removed, at both ends. Both take constant time on
average, however long the queue is.

```oof
use std.io
use std.collections::{ Deque }

u8 main() {
    mut Deque[i32] queue = [2, 3]
    queue.push_front(1)
    queue.push_back(4)
    while some(x) = queue.pop_front() { io::println(x) }
    0
}
```

```text
1
2
3
4
```

### `Deque` {#Deque}

```oof,item
pub struct Deque[T]
```

A queue with two ends, *front* and *back*.

### `Deque()` {#deque-init}

```oof,item
pub Self init()
@implicit pub Self init([T] elements)
```

An empty queue, or one with the given elements, the first one at the front.

### `push_front`, `push_back` {#deque-push_front}

```oof,item
pub u0 mut.push_front(T x)
pub u0 mut.push_back(T x)
```

Adds an element at the front or at the back.

### `pop_front`, `pop_back` {#deque-pop_front}

```oof,item
pub ?T mut.pop_front()
pub ?T mut.pop_back()
```

Removes the element at the front or at the back and returns it, or `none` if the queue is empty.

### `q[i]` {#deque-index}

```oof,item
&T .index(usize i: i < this.len())
&mut T mut.index_mut(usize i: i < this.len())
```

The element at position `i` from the front, to read or to change: `q[0]`, `q[i] = x`. As for an array, `i` must be smaller
than `len()`. The compiler proves that, for example in `for i in 0..q.len()`, or checks it when the program runs, and the
program panics if it is not.

### `get` {#deque-get}

```oof,item
pub ?&T .get(usize i)
```

A link to the element at position `i` from the front, or `none` if there is no such position.

### `get_copy` {#deque-get_copy}

```oof,item
pub ?T .get_copy(usize i)
```

A copy of the element at position `i`, or `none` if there is no such position. Needs a copy type.

### `front_copy`, `back_copy` {#deque-front_copy}

```oof,item
pub ?T .front_copy()
pub ?T .back_copy()
```

A copy of the element at the front or at the back, or `none` if the queue is empty. Needs a copy type.

### `clear` {#deque-clear}

```oof,item
pub u0 mut.clear()
```

Removes all elements.

### `len`, `is_empty` {#deque-len}

```oof,item
@pure pub usize .len()
@pure pub u1 .is_empty()
```

The number of elements, and whether there are none.

## Heap

A heap returns its elements ordered by size, the largest first, no matter in which order they were added. Use it as a
queue in which the most important element comes next. The elements must implement [`Ord`](cmp.md#Ord).

```oof
use std.io
use std.collections::{ Heap }

u8 main() {
    mut Heap[u32] heap = [5, 1, 8]
    heap.push(6)
    while some(x) = heap.pop() { io::println(x) }
    0
}
```

```text
8
6
5
1
```

### `Heap` {#Heap}

```oof,item
pub struct Heap[T]
```

A priority queue.

### `Heap()` {#heap-init}

```oof,item
pub Self init()
@implicit pub Self init([T] elements)
```

An empty heap, or one with the given elements.

### `push` {#heap-push}

```oof,item
pub u0 mut.push(T x)
```

Adds an element.

### `pop` {#heap-pop}

```oof,item
pub ?T mut.pop()
```

Removes the largest element and returns it, or `none` if the heap is empty. Elements that are equal come in any order.

### `peek`, `peek_copy` {#heap-peek}

```oof,item
pub ?&T .peek()
pub ?T .peek_copy()
```

The largest element without removing it, as a link or as a copy, or `none` if the heap is empty.

### `len`, `is_empty` {#heap-len}

```oof,item
@pure pub usize .len()
@pure pub u1 .is_empty()
```

The number of elements, and whether there are none.

A `for` loop over `&heap` visits the elements in no particular order; one over `heap` visits them from the largest to
the smallest.

## Iterators

The types behind the `for` loops. You need their names only to store an iterator, for example in a struct. To step
through a collection by hand, call `mut it := m.iter()` and then `it.next()`. See
[`Iterator`](prelude.md#Iterator).

### `MapIter`, `SetIter`, `DequeIter`, `HeapIter` {#MapIter}

```oof,item
@affine
pub struct MapIter[K, V]
@affine
pub struct SetIter[T]
@affine
pub struct DequeIter[T]
@affine
pub struct HeapIter[T]
```

Returned by `iter()`, for `for x in &c`: visit links to the elements. An iterator is moved, not copied: a copy would
visit the same elements again.

### `MapIterMut`, `DequeIterMut` {#MapIterMut}

```oof,item
@affine
pub struct MapIterMut[K, V]
@affine
pub struct DequeIterMut[T]
```

Returned by `iter_mut()`, for `for x in &mut c`: visit mutable links to the elements.

### `MapDrain`, `SetDrain`, `DequeDrain`, `HeapDrain` {#MapDrain}

```oof,item
pub struct MapDrain[K, V]
pub struct SetDrain[T]
pub struct DequeDrain[T]
pub struct HeapDrain[T]
```

Returned by `c->into_iter()`, for `for x in c`: own the elements and move them out.

### `drain` {#drain}

```oof,item
pub u0 drain(Self self, fn u0 (K, V) consumer)     // of a `Map[K, V]`
pub u0 drain(Self self, fn u0 (T) consumer)        // of a `Set[T]`, `Deque[T]` or `Heap[T]`
```

Consumes the container and passes every element to `consumer`, in the order of `for x in c`:
`scores->drain((name, score) => io::println(f"{name}: {score}"))`. These containers cannot hold values of linear types; to end
those, keep them in a growable array and use [its `drain`](array.md#drain).
