# Arrays and slices

## Arrays

`[T; N]` is a fixed-size sequence of `N` values of type `T`, stored inline. `N` is a constant expression of type
`usize`. Multi-dimensional arrays are arrays of arrays: `[[f32; 4]; 4]`.

```oof
[u32; 3] a = [1, 2, 3]
[u8; 64] buf = [0; 64]        // repetition: the element is copied N-1 times
```

A repetition `[x; N]` evaluates `x` once. A copy value is copied into every element. *Since 0.0.10, preview*, a
value of a move type that implements [`Clone`](../items/traits.md#clone) is cloned `N - 1` times and moved into the
last element (for `N = 0` it is destroyed), so `[Name("anon"); 3]` holds three names of their own; `new [x; N]`
fills a growable array the same way. A move type without `Clone` cannot be repeated: the error proposes
`@impl(Clone)` (or the bound `T: Clone` on a type parameter).

The brackets come first: `T[]` (as in C or Java) is an error that names the element type and proposes `[T; N]` or
`[T]` (*since 0.0.12, preview*; `[]char[] names` is written `[[]char; N] names`).

An array type with `N = 0` is equivalent to `u0`: it stores nothing, so it cannot be the type of a variable, a field
or a parameter. The error says so and proposes the growable array `[T]` or the slice `[]T` for an empty sequence, which
the [empty list](#the-empty-list) `[]` converts to.

## Indexing

`a[i]` denotes the `i`-th element of `a` (`i` of type `usize`, untyped literals adapt). The expression is a *place*:
it can be read, assigned, and linked to (`&a[i]`, `&mut a[i]`).

Other types can be indexed by implementing the [indexing traits](../items/traits.md#indexing-traits) `Index` and
`IndexMut` (*preview*): `m[k]` is then the element their methods link to.

A raw pointer can be indexed too, but `p[i]` is an address, not a place: see
[raw pointer arithmetic](../expr/operators.md#arithmetic-operators) (*since 0.0.7*).

If `i` is a constant the compiler checks it against the length. Otherwise the index is checked at run time and
an out-of-range index panics with the index and the length (`index 9 out of range for length 2`); the check is
listed in the [instrumentation report](../hbc/report.md) unless the compiler can prove the index in range: a loop
`for i in 0..a.len` over the same array, or an index the program compared with the length, also as one side of
`&&` (`if i < a.len && i < b.len { a[i] = b[i] }`, `if i > 0 && i <= a.len { a[i - 1] }`).

## Slices

A slice `[]T` (or `[]mut T`) refers to a contiguous sequence of elements stored elsewhere: in an array, in a
growable array, in another slice or in static storage. It consists of a link to the first element and a length
(`s.len`). A slice is created by indexing with a *range*:

| range | elements |
|---|---|
| `a[..]` | all |
| `a[lo..]` | from `lo` to the end |
| `a[..hi]` | from the start to `hi`, excluding `hi` |
| `a[lo..hi]` | from `lo` to `hi`, excluding `hi` |
| `a[lo..=hi]` | from `lo` to `hi`, including `hi` |

```oof
mut [u32; 5] a = [1, 2, 3, 4, 5]
[]u32 mid = a[1..4]           // elements 1, 2, 3
tail := mid[1..]              // []u32: elements 2, 3
[]mut u32 front = a[..2]      // a mutable slice: one is expected and `a` is mutable
front[0] = 7
```

The bounds are of type `usize`; a range out of bounds, or with `lo > hi`, panics. The compiler removes the check
where it can prove `lo <= hi <= len` from comparisons in the program (*since 0.0.8*): `s[..k]` after
`if k > s.len { return }`, `s[s.len - k..]`, `s[i..]` in a loop `for i in 0..s.len`. A range index yields a mutable slice `[]mut T` exactly where one is expected (a
declaration, an argument, a field or a return value of type `[]mut T`) and the indexed place is mutable; otherwise
it yields `[]T`. A mutable slice converts to an immutable one. A link to an array or growable array converts to a
slice of all its elements: `[]u32 all = &a`, `[]mut u32 every = &mut a`. The array itself does not (*since
0.0.9-preview*): a whole list is borrowed with `&` (see [No implicit slice of a whole
array](conversions.md#no-implicit-slice-of-a-whole-array)).

Slices are links: they protect the storage they point into in the same way as `&T`. A slice is not created with
`&` (`&a[1..3]` is an error); `&[T]` is a link to a growable array, not a slice.

The empty list `[]` is the empty slice where a slice is expected (`[]u32 none = []`, an argument `count([])`): it
links to no storage at all (see [The empty list](#the-empty-list), *since 0.0.16, preview*).

## Growable arrays

`[T]` is an owner of a heap buffer of `T`s with a length and a capacity. It is a move type.

```oof
mut v := new [u32]                 // [u32], empty
v.push(1)
v.push(2)
[]u32 view = &v                   // slice of the current elements
```

A *buffer literal* `new [a, b, c]` creates a growable array holding the listed elements, `new [e; n]` one holding
`n` copies of the copy value `e` (`n` a constant). The elements are evaluated (and moved, for move types) first, in
order; then the array is created and the elements are stored in it as if by `push`. The element type is that of the
list, or the element type of an expected `[T]`:

```oof
mut v := new [1, 2, 3]             // [i32]
zeros := new [0u8; 16]             // [u8], 16 elements
nodes := new [new Node(1), new Node(2)]   // [*Node]: the owners move into the array
```

Since 0.0.14 a plain list literal also converts to a growable array where one is expected (`[u8] v = [1, 2]`),
like every array ([Conversions](conversions.md#growable-arrays)); `new [..]` creates one where no type is expected.

Growing the buffer may move its elements to a new allocation. While a link into the buffer exists, an operation that
would relocate it is rejected statically or panics at run time (see [Address stability](../hbc/address-stability.md)).

The methods of a growable array `v` (a mutable place) are `v.push(x)`, which appends `x`; `v.pop()`, which
removes the last element and returns it (`?T`, `none` for an empty array); and *since 0.0.8* `v.swap_remove(i)`,
which removes the element at index `i` and returns it (`none` if `i` is not below `v.len`), moving the last element
into its place: it takes constant time, and the order of the remaining elements changes.

```oof
mut v := new [10, 20, 30, 40]
x := v.swap_remove(1)             // some(20); v is [10, 40, 30]
y := v.swap_remove(7)             // none; v is unchanged
```

`push` panics when no memory is left for the larger buffer. The *fallible growth* of
[`std.mem`](../../../stdlib-reference/book/mem.html) (*since 0.0.12, preview*) reports that as the error
`HeapErr::OutOfMemory` instead, and leaves the array unchanged: `v.try_push(x)` appends `x`, `v.try_reserve(n)` makes
room for `n` more elements (so that the next `n` pushes do not grow the buffer), and `v.try_append(items)` appends
copies of the elements of the slice `items` (element types that are `Copy`), all of them or none. They may relocate
the buffer like `push`, with the same check for links into it. A `@nopanic` function can grow arrays only through them
(see [Capabilities](../items/capabilities.md)): the compiler knows that a push onto an array that `try_reserve` made
room for does not grow it.

```oof
use std.mem::{ HeapErr }

@nopanic
[u8] doubled([]u8 bytes) !HeapErr {
    mut out := new [u8]
    out.try_reserve(bytes.len +| bytes.len)!
    for b in bytes {
        out.try_push(b)!
        out.try_push(b)!
    }
    out
}
```

## The empty list

*Since 0.0.16, preview.* The empty list `[]` has no element to take its type from, so it takes the type that the
context expects: in a declaration with a type, an argument, a return value, the right operand of `else`, and where it
meets the other branch of an `if` or `match` (or the other operand of `==`):

| expected type | `[]` is |
|---|---|
| `[T; 0]` | the empty array |
| `[T]` | a new empty growable array; it does not allocate |
| `[]T`, `[]mut T` | the empty slice: no elements, linked to no storage |
| `&[T]` | a link to the one static empty growable array; nothing writes through a read-only link, so all of them share it |
| `&mut [T]`, `&[]T` | a link to a new empty value stored in a temporary, like every linked value (see [Places and values](../expr/index.md#places-and-values)) |

The empty slice and the link to the static empty growable array depend on no temporary and protect no storage, so
they are valid as long as they are used: as the value of a variable, the branch of an `if`, or the result of a
function. A missing entry of a map of growable arrays is thus an empty sequence:

```oof
usize count([]Operator ops) { ops.len }

&[Operator] operators_of(&Map[u32, [Operator]] m, u32 p) { m.get(&p) else [] }

n := count(m.get(&p) else [])                                   // the `?&[Operator]` of `get`, or an empty one
k := count(if some(l) = m.get(&p) { l[..] } else { [] })        // the branches meet in `[]Operator`
```

This is the typing of a literal, not a conversion of a value: an empty list never borrows anything, so it needs no
`&`, unlike a whole array or growable array passed as a slice (`[]u32 all = &a`, *since 0.0.9-preview*); `[]` stays
valid wherever a slice is expected.

Without an expected type `[]` has no type a variable can have (it is an array of `never`, `[never; 0]`): `x := []` is
an error that asks for the element type, `[u8] x = []` (a growable array) or `[]u8 x = []` (an empty slice).
`[T; N] a = []` with `N > 0` is an error too.

## Collection literals

*Since 0.0.14* (D200). Where a library collection is expected, an array literal initializes it:

```oof
Set s = [1, 2, 3, 4]                     // Set[i32]
Map m = [
    (0, "ju"),
    (1, "joseph")
]                                        // Map[i32, [char]]
Map[u32, [[char]]] groups = [(0, ["a", "b"]), (1, [])]
Set[u8] empty = []
usize n = count([7, 8])                  // a parameter `Set[u8] s`
```

- A type takes part by declaring an [implicit constructor](conversions.md#implicit-constructors) that takes a
  growable array, `@implicit pub Self init([E] elements)` (*since 0.0.14*, D224; before, the compiler called a
  function named `from_elements`); liboof's `Set[T]`, `Deque[T]` and `Heap[T]` do with `E = T`, `Map[K, V]` with
  `E = (K, V)`. The literal takes the parameter type directly: its elements are checked against `E`, so the implicit
  conversions apply to them (`"ju"` becomes a `[char]`), moved into a new growable array in order, and passed to the
  constructor. A map keeps the last entry of a key, like repeated `insert`; a key given twice as a constant is a
  warning (`duplicate_key`, see the compiler reference). A collecting `for` expression converts the same way:
  `Set[u32] s = for x in xs { x * x }`.
- The literal applies wherever the collection type is expected: declarations, assignments, arguments, returns,
  constructor fields, `push`. A growable array value `[E]` converts too (it is the constructor's argument), but a
  fixed array *value* `[E; N]` does not: that would be two conversions; write `Set[u8](a)`.
- In a local variable declaration the type arguments may be left out (`Set s = [..]`): they are taken from the
  elements, the first one deciding, with text literals taken as `[char]` and integer literals as `i32` unless the
  declaration names the type (`Set[u8] s = [1, 2]`). An empty literal needs the type arguments. A collecting `for`
  gives them by the type of the values it collects (`Map m = for i in 0..10usize { (i, f"{i}") }` is a
  `Map[usize, [char]]`, see [Collecting loops](../expr/control-flow.md#collecting-loops)).
- The literal allocates (the collection and the growable array with the elements): in a `@noalloc` function it is
  an error at the literal, and `--report=allocs` lists it.

The protocol is an ordinary language feature: a user type with an `@implicit init([E] elements)` takes literals in
the same way.
