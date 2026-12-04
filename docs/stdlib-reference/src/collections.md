# std.collections

Containers that own their elements: `Map[K, V]` (a hash table), `Set[T]`, `Deque[T]` (a double-ended queue) and
`Heap[T]` (a priority queue).

```oof
use std.collections::{ Map, Set, Deque, Heap }
```

Elements are moved in by `insert` and `push` and moved out by `remove` and `pop`. The functions that return an
element without removing it either return a link into the container (`get`, `key_at`, `value_at`, `peek`) or a copy
(`get_copy`, `front_copy`, `peek_copy`, ...), which needs a copy type. A link into a container keeps it from
being changed: the compiler rejects a program that inserts into a map while a link returned by `get` is still used.
None of the functions fails or panics; growing allocates, and running out of memory ends the program like every
allocation.

Keys and set elements are compared with `==` (the [`Eq`](cmp.md) trait) and hashed with [`Hash`](hash.md). The
numbers, `char`, `u1`, text (`[char]`, `[]char`) and bytes (`[u8]`, `[]u8`) can be keys; `@impl(Hash, Eq)` makes a
struct or enum a key. The module implements `Eq` for `[char]`, `[]char`, `[u8]` and `[]u8`, so that text and bytes
can be keys.

An array literal initializes a collection where one is expected (a *collection literal*, D200): `Set[u8] s = [1, 2]`,
`Map[u32, [char]] m = [(0, "ju"), (1, "joseph")]`. Every collection declares an implicit constructor taking a
growable array of its elements (`@implicit pub Self init([T] elements)`, D224), which the literal converts by: its
elements are moved into a new growable array, so the literal allocates. A collecting `for` expression converts the
same way (`Set[u32] squares = for x in xs { x * x }`), and so does a growable array value (`Set[u8] s = bytes`);
`Set[u8](a)` converts other values explicitly. A local variable may leave out the type arguments when its
initializer gives them: `Set s = [1, 2]`. A map literal that gives the same constant key
twice gets the warning `duplicate_key`.

The hash function is FNV-1a: fast, but not suitable for keys chosen by an attacker who wants to make the table slow.

## `Map[K, V]`

```oof
pub struct Map[K, V]([Entry[K, V]] entries, [u32] index)
```

A map from keys to values. The entries are kept densely in the order of insertion, until a removal moves the last
entry into the gap; an open-addressing index over them is at most half full. The methods need `K: Hash + Eq`.

| Method | Description |
|---|---|
| `pub Self init()` | An empty map: `Map[[char], u32]()`. |
| `@implicit pub Self init([(K, V)] entries)` | The map with the entries `entries`; a list literal converts implicitly: `Map[u32, [char]] m = [(0, "ju"), (1, "joseph")]`. A later entry with the same key replaces an earlier one, as `insert` does. |
| `pub usize .len()` | The number of entries. |
| `pub u1 .is_empty()` | Whether the map has no entries. |
| `pub u1 .contains(&K key)` | Whether the map has an entry for `key`. |
| `pub ?V mut.insert(K key, V value)` | Sets the value of `key` to `value` (both moved in) and returns the value it had, or `none` for a new key. The result must be used or dropped with `discard`. |
| `pub ?V mut.remove(&K key)` | Removes the entry of `key` and returns its value, `none` if there was none. The last entry moves into the gap. |
| `pub ?&V .get(&K key)` | A link to the value of `key`, or `none`. The map cannot be changed while the link is used. |
| `pub ?&K .key_at(usize i)` | The key of the entry at position `i` (`0..len()`, in the order of the entries), `none` past the end. With `value_at`, a way to visit every entry. |
| `pub ?&V .value_at(usize i)` | The value of the entry at position `i`, `none` past the end. |
| `pub u0 mut.clear()` | Removes every entry, destroying keys and values. |
| `pub ?V .get_copy(&K key)` | A copy of the value of `key`, or `none`. Needs `V: Copy`. |
| `pub [V] .values()` | Copies of the values, in the order of the entries. Needs `V: Copy`. |
| `pub [K] .keys()` | Copies of the keys, in the order of the entries. Needs `K: Copy`. |

## `Set[T]`

```oof
pub struct Set[T](Map[T, u1] map)
```

A set of values: a `Map` without values. The methods need `T: Hash + Eq`.

| Method | Description |
|---|---|
| `pub Self init()` | An empty set: `Set[u32]()`. |
| `@implicit pub Self init([T] elements)` | The set with the elements `elements`; a list literal converts implicitly: `Set[u8] s = [1, 2, 3]`. Repeated elements are kept once. |
| `pub usize .len()` | The number of elements. |
| `pub u1 .is_empty()` | Whether the set has no elements. |
| `pub u1 .contains(&T x)` | Whether `x` is an element. |
| `pub u1 mut.insert(T x)` | Adds `x` and returns whether it was new; if not, the set keeps its element and `x` is destroyed. |
| `pub u1 mut.remove(&T x)` | Removes `x` and returns whether it was an element. |
| `pub u0 mut.clear()` | Removes every element. |
| `pub [T] .elements()` | Copies of the elements, in the order of insertion (until a removal moves the last one into the gap). Needs `T: Copy`. |

## `Deque[T]`

```oof
pub struct Deque[T]([?T] slots, usize head, usize len)
```

A double-ended queue in a ring buffer: adding and removing at both ends takes constant time (amortized).

| Method | Description |
|---|---|
| `pub Self init()` | An empty queue: `Deque[i32]()`. |
| `@implicit pub Self init([T] elements)` | The queue with the elements `elements`, the first in front; a list literal converts implicitly: `Deque[u8] q = [1, 2]`. |
| `pub usize .len()` | The number of elements. |
| `pub u1 .is_empty()` | Whether the queue has no elements. |
| `pub u0 mut.push_back(T x)` | Adds `x` at the back. |
| `pub u0 mut.push_front(T x)` | Adds `x` at the front. |
| `pub ?T mut.pop_front()` | Removes the front element and returns it; `none` if the queue is empty. |
| `pub ?T mut.pop_back()` | Removes the back element and returns it; `none` if the queue is empty. |
| `pub u0 mut.clear()` | Removes every element. |
| `pub ?T .get_copy(usize i)` | A copy of the element at position `i` from the front, `none` if `i` is not below `len()`. Needs `T: Copy`. |
| `pub ?T .front_copy()` | A copy of the front element, `none` if the queue is empty. Needs `T: Copy`. |
| `pub ?T .back_copy()` | A copy of the back element, `none` if the queue is empty. Needs `T: Copy`. |

## `Heap[T]`

```oof
pub struct Heap[T]([T] items)
```

A priority queue: a binary heap in a growable array, `pop` removes the largest element by `Ord`. The methods need
`T: Ord`.

| Method | Description |
|---|---|
| `pub Self init()` | An empty heap: `Heap[u32]()`. |
| `@implicit pub Self init([T] elements)` | The heap with the elements `elements`; a list literal converts implicitly: `Heap[u8] h = [3, 1, 2]`. |
| `pub usize .len()` | The number of elements. |
| `pub u1 .is_empty()` | Whether the heap has no elements. |
| `pub u0 mut.push(T x)` | Adds `x`. |
| `pub ?T mut.pop()` | Removes the largest element and returns it; `none` if the heap is empty. Of equal elements, any may come first. |
| `pub ?&T .peek()` | A link to the largest element, `none` if the heap is empty. |
| `pub ?T .peek_copy()` | A copy of the largest element, `none` if the heap is empty. Needs `T: Copy`. |

## Example

```oof
use std.io
use std.collections::{ Map, Set, Deque, Heap }

u8 main() {
    mut Map[[char], u32] ages = [("ada", 36), ("alan", 41)]      // a collection literal
    old := ages.insert("ada", 37)                                // the key converts to a new `[char]`
    [char] key = "ada"
    io::println(f"{ages.get_copy(&key) else 0} (was {old else 0}), {ages.len()} entries")
    for i in 0..ages.len() {
        if some(k) = ages.key_at(i) {
            if some(v) = ages.value_at(i) { io::println(f"  {k}: {v}") }
        }
    }
    mut seen := Set[u32]()
    for x in [3u32, 1, 3, 2, 1] {
        if !seen.insert(x) { io::println(f"duplicate {x}") }
    }
    io::println(f"{seen.len()} distinct")
    mut Deque[i32] queue = [2, 3]
    queue.push_front(1)
    io::println(f"front {queue.front_copy() else 0}, back {queue.back_copy() else 0}")
    while some(x) = queue.pop_front() { io::print(f"{x} ") }
    io::println("")
    mut Heap[u32] heap = [5, 1, 8, 3]
    while some(x) = heap.pop() { io::print(f"{x} ") }
    io::println("")
    0
}
```

```text
37 (was 36), 2 entries
  ada: 37
  alan: 41
duplicate 3
duplicate 1
3 distinct
front 1, back 3
1 2 3 
8 5 3 1 
```

## Planned

A sorted map (`BTreeMap`) and fixed-capacity containers backed by arrays (`std.collections.fixed`).
