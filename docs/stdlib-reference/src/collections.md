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
struct or enum a key. Text and bytes implement `Eq` like every sequence of `Eq` elements ([std.cmp](cmp.md)).

An array literal initializes a collection where one is expected (a *collection literal*, D200): `Set[u8] s = [1, 2]`,
`Map[u32, [char]] m = [(0, "ju"), (1, "joseph")]`. Every collection declares an implicit constructor taking a
growable array of its elements (`@implicit pub Self init([T] elements)`, D224), which the literal converts by: its
elements are moved into a new growable array, so the literal allocates. A collecting `for` expression converts the
same way (`Set[u32] squares = for x in xs { x * x }`), and so does a growable array value (`Set[u8] s = bytes`);
`Set[u8](a)` converts other values explicitly. A local variable may leave out the type arguments when its
initializer gives them: `Set s = [1, 2]`. A map literal that gives the same constant key
twice gets the warning `duplicate_key`.

The hash function is FNV-1a: fast, but not suitable for keys chosen by an attacker who wants to make the table slow.

Every collection works with `for` loops through the iterator traits of the prelude (D225, see
[prelude](prelude.md#iterators)): `for x in &c` links to the elements (`Iterable`), `for x in &mut c` links to them
mutably (`IterableMut`, not for sets and heaps, whose elements must not change in place), and `for x in c` consumes
the collection (`IntoIterator`):

| Collection | `for x in &c` | `for x in &mut c` | `for x in c` |
|---|---|---|---|
| `Map[K, V]` | `(&K, &V)`, in the order of the entries | `(&K, &mut V)` | `(K, V)`, in the order of the entries |
| `Set[T]` | `&T`, in the order of insertion | — | `T`, in the order of insertion |
| `Deque[T]` | `&T`, front to back | `&mut T`, front to back | `T`, front to back |
| `Heap[T]` | `&T`, in no particular order | — | `T`, largest first (as `pop`) |

The iterator types (`MapIter`, `MapIterMut`, `MapDrain`, `SetIter`, `SetDrain`, `DequeIter`, `DequeIterMut`,
`DequeDrain`, `HeapIter`, `HeapDrain`) are public, so that an iterator can be stored or advanced by hand
(`mut it := m.iter()`, `it.next()`). An iterator of links holds a link to its collection: changing the collection
while one of its links is still used is checked like every link into it (a relocation or lifetime check in the
report; a loop that only reads needs none). A collecting loop converts into another collection where one is
expected: `Set[[char]] names = for (name, _) in &ages { name.copy() }`.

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
| `pub u1 .contains(&K key)` | Whether the map has an entry for `key`. Pure where the key type's `Hash` and `Eq` are: the precondition of `m[&k]` calls it. |
| `pub ?V mut.insert(K key, V value)` | Sets the value of `key` to `value` (both moved in) and returns the value it had, or `none` for a new key. The result must be used or dropped with `discard`. |
| `pub ?V mut.remove(&K key)` | Removes the entry of `key` and returns its value, `none` if there was none. The last entry moves into the gap. |
| `pub ?&V .get(&K key)` | A link to the value of `key`, or `none`. The map cannot be changed while the link is used. |
| `pub ?&K .key_at(usize i)` | The key of the entry at position `i` (`0..len()`, in the order of the entries), `none` past the end. With `value_at`, a way to visit every entry. |
| `pub ?&V .value_at(usize i)` | The value of the entry at position `i`, `none` past the end. |
| `pub u0 mut.clear()` | Removes every entry, destroying keys and values. |
| `pub ?V .get_copy(&K key)` | A copy of the value of `key`, or `none`. Needs `V: Copy`. |
| `pub [V] .values()` | Copies of the values, in the order of the entries. Needs `V: Copy`. |
| `pub [K] .keys()` | Copies of the keys, in the order of the entries. Needs `K: Copy`. |
| `&V .index(&K key: this.contains(key))` | `m[&k]` (`Index[&K, V]`): the value of `key`. The precondition is proven where the caller tested `m.contains(&k)`, and otherwise checked at the call and reported (*since 0.2.10, preview*, D-2026-12-22l): a panic there if the map has no entry for `key` (`get` returns `none` instead). For a key type whose `Hash` or `Eq` has side effects, `contains` is not pure and `m[&k]` has no precondition: no check at the call, a panic inside if the entry is missing. |
| `&mut V mut.index_mut(&K key: this.contains(key))` | `m[&k] = v`, `m[&k] += 1`, `m[&k].push(x)` (`IndexMut[&K, V]`): changes the value of an existing entry, with the precondition of `index` (`insert` adds entries). |
| `MapIter[K, V] .iter()` | An iterator over the entries `(&K, &V)` (`Iterable`): `for (k, v) in &m`. |
| `MapIterMut[K, V] mut.iter_mut()` | An iterator over the entries with mutable values `(&K, &mut V)` (`IterableMut`): `for (k, v) in &mut m`. |
| `MapDrain[K, V] into_iter(Self m)` | Consumes the map: an iterator over the entries `(K, V)` (`IntoIterator`): `for (k, v) in m`. |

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
| `SetIter[T] .iter()` | An iterator over links to the elements (`Iterable`): `for x in &s`. |
| `SetDrain[T] into_iter(Self s)` | Consumes the set: an iterator over the elements (`IntoIterator`): `for x in s`. |

## `Deque[T]`

```oof
pub struct Deque[T]([T] front, [T] back)
```

A double-ended queue of two stacks: `front` holds the first elements in reverse order, `back` the others in order.
An end that runs empty takes half of the elements of the other, so adding and removing at both ends takes constant
time (amortized), and every element is an element of a growable array that an iterator can link to.

| Method | Description |
|---|---|
| `pub Self init()` | An empty queue: `Deque[i32]()`. |
| `@implicit pub Self init([T] elements)` | The queue with the elements `elements`, the first in front; a list literal converts implicitly: `Deque[u8] q = [1, 2]`. |
| `@pure pub usize .len()` | The number of elements. Conditions can call it (the precondition of `q[i]`). |
| `pub u1 .is_empty()` | Whether the queue has no elements. |
| `pub u0 mut.push_back(T x)` | Adds `x` at the back. |
| `pub u0 mut.push_front(T x)` | Adds `x` at the front. |
| `pub ?T mut.pop_front()` | Removes the front element and returns it; `none` if the queue is empty. |
| `pub ?T mut.pop_back()` | Removes the back element and returns it; `none` if the queue is empty. |
| `pub u0 mut.clear()` | Removes every element. |
| `pub ?T .get_copy(usize i)` | A copy of the element at position `i` from the front, `none` if `i` is not below `len()`. Needs `T: Copy`. |
| `pub ?T .front_copy()` | A copy of the front element, `none` if the queue is empty. Needs `T: Copy`. |
| `pub ?T .back_copy()` | A copy of the back element, `none` if the queue is empty. Needs `T: Copy`. |
| `&T .index(usize i: i < this.len())` | `q[i]` (`Index[usize, T]`): the element at position `i` from the front. Like an index into an array, the precondition is proven where the caller shows it (`for i in 0..q.len()`), and otherwise checked at the call and reported (*since 0.2.10, preview*, D-2026-12-22l): a panic there if `i` is not below `len()`. |
| `&mut T mut.index_mut(usize i: i < this.len())` | `q[i] = x` (`IndexMut[usize, T]`): changes the element at position `i` from the front, with the precondition of `index`. A loop that changes `q[i]` keeps the check: the call through `&mut q` may change the length, as far as the caller knows. |
| `DequeIter[T] .iter()` | An iterator over links to the elements, front to back (`Iterable`): `for x in &q`. |
| `DequeIterMut[T] mut.iter_mut()` | An iterator over mutable links to the elements, front to back (`IterableMut`): `for x in &mut q`. |
| `DequeDrain[T] into_iter(Self q)` | Consumes the queue: an iterator over the elements, front to back (`IntoIterator`): `for x in q`. |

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
| `HeapIter[T] .iter()` | An iterator over links to the elements in the order of the array, not sorted (`Iterable`): `for x in &h`. |
| `HeapDrain[T] into_iter(Self h)` | Consumes the heap: an iterator over the elements, largest first (`IntoIterator`): `for x in h`. |

## Formatting

Every collection implements `Fmt` when its elements do (*since 0.0.9*), so `io::println(m)` and `f"{m}"` work:

| Collection | Written as |
|---|---|
| `Map[K: Fmt, V: Fmt]` | `{k: v, ..}` in iteration order, `{}` when empty |
| `Set[T: Fmt]` | `{a, ..}` in iteration order, `{}` when empty |
| `Deque[T: Fmt]` | `[a, ..]`, front first |
| `Heap[T: Fmt]` | `[a, ..]` in the order of the array: the largest element first, the others not sorted |

```oof
Map m := for i in 0 .. 3usize { (i, f"v{i}") }
io::println(m)                                   // {0: v0, 1: v1, 2: v2}
```

## Example

```oof
use std.io
use std.collections::{ Map, Set, Deque, Heap }

u8 main() {
    mut Map[[char], u32] ages = [("ada", 36), ("alan", 41)]      // a collection literal
    old := ages.insert("ada", 37)                                // the key converts to a new `[char]`
    [char] key = "ada"
    io::println(f"{ages.get_copy(&key) else 0} (was {old else 0}), {ages.len()} entries")
    for (k, v) in &ages { io::println(f"  {k}: {v}") }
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
