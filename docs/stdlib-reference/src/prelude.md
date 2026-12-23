# The prelude

The prelude is the module `std.prelude`. Every program loads it, and its public names are available in every module
without `use` ([name resolution](../../language-reference/book/items/modules.html#name-resolution)). A name declared
in the module itself or imported explicitly takes precedence.

Besides the items below, the prelude makes the comparison and formatting traits of [`std.cmp`](cmp.md) and
[`std.fmt`](fmt.md) available everywhere: `Eq`, `Ord`, `Ordering`, `Fmt` and `Formatter` need no import, nor does the
type of range values, [`Range`](range.md) (*since 0.0.16*); so do the byte stream traits `Read` and `Write` of [`std.io`](io.md) (*since 0.0.9*, Q97): `f.read_to_end(&mut out)` and
`out.write_line(text)` work without a `use`. A type's own method of the same name wins over a trait method. It also
loads the modules that declare the methods of the built-in types ([`std.str`](str.md), [`std.string`](string.md),
[`std.slice`](slice.md), [`std.mem`](mem.md), [`std.num`](num.md), [`std.bits`](bits.md), [`std.math`](math.md)),
so that every value offers its methods without a `use`: type `.` after a value to see what it can do. Their
module names are not imported: an item named through the module (`math::PI`) still needs the `use`. The
compiler builds only the library functions a program reaches, and it loads these modules only into programs that
use one of their names or methods, so a program without input and output is checked without `std.io`.

## Traits

```oof
pub trait Copy {}
pub trait Affine {}
pub trait Clone {
    Self .clone()
}
```

| Item | Description |
|---|---|
| `pub trait Copy {}` | The values of the type are duplicated bit by bit on every transfer instead of being moved. The compiler implements it for the numbers, `u1`, `char`, links, and structs and enums declared `@copy`; it cannot be implemented by hand. See [Copy, move and clone](../../language-reference/book/ownership/copy-move.html). |
| `pub trait Affine {}` | Values of the type may be destroyed implicitly where they go out of scope: copy types, structs and enums declared without `@linear`, and types with an `@implicit pub` destructor. Implemented by the compiler only; use it as a bound (`T: Affine`) in generic code that lets values go out of scope. |
| `pub trait Clone` | An independent duplicate of a value, including the resources it owns. `@impl(Clone)` lets the compiler implement it for a struct or enum whose fields all implement it. |
| `Self .clone()` | A deep copy of the value: the copy owns duplicates of everything the original owns. `this` is only borrowed. |

### Iterators

*Since 0.0.9-preview (D225).* The iterator traits are [generic traits](../../language-reference/book/items/traits.html#generic-traits)
that `for` loops use for every type that is not a range or a built-in sequence
([Iterators](../../language-reference/book/expr/control-flow.html#iterators)):

```oof
pub trait Iterator[T] {
    ?T mut.next()
}
pub trait Iterable[T] {
    Iterator[T] .iter()
}
pub trait IterableMut[T] {
    Iterator[T] mut.iter_mut()
}
pub trait IntoIterator[T] {
    Iterator[T] into_iter(Self c)
}
```

| Item | Description |
|---|---|
| `pub trait Iterator[T]` | A source of values that a `for` loop takes one by one: `for x in it` calls `it.next()` until it returns `none`. |
| `?T mut.next()` | The next value, `none` once there are no more. |
| `pub trait Iterable[T]` | A container whose elements a `for` loop links to: `for x in &c` (also `for &x in c`) iterates over `c.iter()`. |
| `Iterator[T] .iter()` | An iterator over links to the elements (some type implementing `Iterator[T]`, chosen by the impl); it links to `this`. |
| `pub trait IterableMut[T]` | A container whose elements a `for` loop links to mutably: `for x in &mut c` (also `for &mut x in c`). |
| `Iterator[T] mut.iter_mut()` | An iterator over mutable links to the elements; it links to `this`. |
| `pub trait IntoIterator[T]` | A container that a `for` loop consumes: `for x in c` moves `c` into `C::into_iter(c)` (also `c->into_iter()`). |
| `Iterator[T] into_iter(Self c)` | An iterator that owns the elements of `c` and hands them out one by one. |

```oof
use std.io

struct Countdown(u32 n)

impl Iterator[u32] for Countdown {
    ?u32 mut.next() {
        if this.n == 0 { return none }
        this.n -= 1
        this.n + 1
    }
}

u8 main() {
    for i in Countdown(3) { io::print(f"{i} ") }
    io::println("")
    0
}
```

```text
3 2 1 
```

The collections of [`std.collections`](collections.md) implement them.

### Indexing

*Preview (D-2026-12-21h).* The indexing traits are generic traits that give `x[k]` its meaning for every type that
is not an array, a growable array or a slice
([Indexing traits](../../language-reference/book/items/traits.html#indexing-traits)): `x[k]` is `*x.index(k)`, and
`*x.index_mut(k)` where the element is changed.

```oof
pub trait Index[K, V] {
    &V .index(K key)
}
pub trait IndexMut[K, V]: Index[K, V] {
    &mut V mut.index_mut(K key)
}
```

| Item | Description |
|---|---|
| `pub trait Index[K, V]` | A container whose elements `x[k]` reads. A type may implement it for several key types; `x[k]` takes the impl for the type of `k`. |
| `&V .index(K key)` | A link to the element at `key`; panics if there is none. |
| `pub trait IndexMut[K, V]: Index[K, V]` | A container whose elements `x[k]` changes: assignments to `x[k]`, `&mut x[k]` and `mut.` methods on it. Every impl needs the `Index` impl with the same arguments. |
| `&mut V mut.index_mut(K key)` | A mutable link to the element at `key`; panics if there is none. |

```oof
use std.io

struct Grid([u32] cells, usize width)

impl Index[(usize, usize), u32] for Grid {
    &u32 .index((usize, usize) at) { &this.cells[at.1 * this.width + at.0] }
}

impl IndexMut[(usize, usize), u32] for Grid {
    &mut u32 mut.index_mut((usize, usize) at) { &mut this.cells[at.1 * this.width + at.0] }
}

u8 main() {
    mut g := Grid([0, 0, 0, 0], 2)
    g[(1, 0)] = 5
    g[(1, 0)] += 2
    io::println(f"{g[(1, 0)]} {g[(0, 1)]}")
    0
}
```

```text
7 0
```

`Map` and `Deque` of [`std.collections`](collections.md) implement both traits.

## Results and errors

*Since 0.0.9-preview (D228).* A function that can fail returns a `Result`: `T f() !E` is the same signature as
`Result[T, E] f()` ([Results](../../language-reference/book/types/results.html)). The traits connect other types to
the error operators `catch`, `!` and `!!` ([Error handling](../../language-reference/book/errors.html#fallible-and-fromerror)).

```oof
@linear(T, E)
pub enum Result[T, E](Ok(T value), Err(E error))
pub trait Fallible[T, E] {
    Result[T, E] into_result(Self self)
}
pub trait FromError[E] {
    Self from_error(E error)
}
```

| Item | Description |
|---|---|
| `pub enum Result[T, E]` | The outcome of an operation that can fail: `Ok` with its value or `Err` with the error. A call stores it (`r := f()`) or handles it at once; a stored result is handled later with `catch`, `!`, `!!` or a `match` on `Ok(v)` / `Err(e)`. It is a copy type if `T` and `E` are, and linear if one of them is linear. |
| `pub trait Fallible[T, E]` | A value that holds the outcome of an operation that can fail. `catch`, `!` and `!!` accept any value of a type implementing it. `Result` implements it. |
| `Result[T, E] into_result(Self self)` | The outcome: `Ok` with the value or `Err` with the error. |
| `pub trait FromError[E]` | A type that a function returning it can return an error as: `x!` in a function returning `Self` that cannot fail returns `Self::from_error(e)` when `x` fails with `e`. `Result` implements it. |
| `Self from_error(E error)` | The value standing for the error `error`. |

```oof
use std.io

@copy
enum ParseErr(Empty, BadDigit)

u32 digit([]char s) !ParseErr {
    if s.len == 0 { oof::Empty }
    u8 c = s[0] as u8
    if c < '0' as u8 || c > '9' as u8 { oof::BadDigit }
    (c - '0' as u8) as u32
}

u8 main() {
    r := digit("7")                         // the outcome, stored: Result[u32, ParseErr]
    match r {
        Ok(v) => io::println(f"ok: {v}"),
        Err(e) => io::println(f"failed: {e}"),
    }
    u32 d = digit("x") catch e {
        io::println(f"failed: {e:#}")
        0
    }
    io::println(f"{d}")
    0
}
```

```text
ok: 7
failed: ParseErr::BadDigit
0
```

## Functions

The prelude's functions are implemented by the compiler.

| Function | Description |
|---|---|
| `T replace[T](&mut T place, T value)` | Stores `value` in `place` and returns the previous value. The way to move a value out of a place the compiler cannot leave moved-out, such as the target of a link: `old := replace(&mut node.next, none)`. |
| `u0 swap[T](&mut T a, &mut T b)` | Exchanges the values of `a` and `b`. |
| `u0 ignore[T](#own T p)` | Gives up the [owning raw pointer](../../language-reference/book/types/indirection.html#owning-raw-pointers) `p` without freeing its memory: a deliberate leak. Also written `p->ignore()`. |

The *memory predicates* `unlinked(p)`, `owns(p, q)`, `unviewed(p)` and `unlocked` are also part of the prelude.
They ask hybrid borrow checking about the state of memory and are used in `if` conditions and `assume`
statements; see [Assumptions](../../language-reference/book/hbc/assume.html).

The prelude also holds `buffer_swap_remove`, which implements the built-in method `v.swap_remove(i)` of growable
arrays ([Built-in types](builtin-types.md)); it is not public.

## Example

```oof
use std.io

@impl(Clone, Fmt)
struct Tags([char] names)

u8 main() {
    mut a := 1
    mut b := 2
    swap(&mut a, &mut b)
    old := replace(&mut a, 10)
    io::println(f"a = {a}, b = {b}, old = {old}")
    t := Tags(['x', 'y'])
    mut u := t.clone()
    u.names.push('z')
    io::println(f"{t.names.len} {u.names.len}")
    0
}
```

```text
a = 10, b = 1, old = 2
2 3
```
