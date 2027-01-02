# The prelude

The prelude is the part of the standard library that every program can use without `use`. It contains the traits the
language itself works with (copying, comparing, printing, `for` loops, `x[k]`, errors) and a few functions.

```oof
use std.io

@impl(Clone)
struct Tags([[char]] names)

u8 main() {
    mut a := 1
    mut b := 2
    swap(&mut a, &mut b)
    io::println(f"a = {a}, b = {b}")

    t := Tags(["red", "blue"])
    mut u := t.clone()
    u.names.push("green")
    io::println(f"{t.names} {u.names}")
    0
}
```

```text
a = 2, b = 1
[red, blue] [red, blue, green]
```

These items of other modules are part of the prelude too:

- `Eq`, `Ord` and `Ordering` of [`std.cmp`](cmp.md),
- `Fmt` and `Formatter` of [`std.fmt`](fmt.md),
- `Range` of [`std.range`](range.md),
- `Read` and `Write` of [`std.io`](io.md), so `f.read_to_end(&mut out)` and `out.write_line(text)` work without a `use`.

The methods of the [built-in types](builtin-types.md) (`s.trim()`, `u32::MAX`) need no `use` either. An item that is
named through its module does: `math::PI` needs `use std.math`.

A name your module declares or imports itself takes precedence over the same name in the prelude, and a type's own
method over a trait method of the same name. See
[name resolution](../../language-reference/book/items/modules.html#name-resolution).

## Copying and destroying values

### `Copy` {#Copy}

```oof,item
pub trait Copy {}
```

The values of the type are copied bit by bit where they are assigned or passed on, instead of being moved. The compiler
implements this trait for numbers, `u1`, `char`, links, and the structs and enums that hold nothing else, unless they have
a destructor or are declared `@affine` or `@linear`; it cannot be implemented by hand. See [copy, move and clone](../../language-reference/book/ownership/copy-move.html).

### `Clone` {#Clone}

```oof,item
pub trait Clone {
    /// A deep copy of the value: the copy owns duplicates of everything the original owns. `this` is only borrowed.
    Self .clone()
}
```

A type whose values can be duplicated together with everything they own, such as heap objects and growable arrays.
`@impl(Clone)` lets the compiler implement the trait for a struct or enum whose fields all implement it. `x.clone()`
only reads `x`.

### `Affine` {#Affine}

```oof,item
pub trait Affine {}
```

A type whose values may simply go out of scope, which destroys them. That is true for almost every type; the exceptions
are [linear types](../../language-reference/book/ownership/lifecycle.html), whose values must be used up explicitly. The
compiler implements the trait. Write it as a bound (`T: Affine`) in generic code that lets a `T` go out of scope.

## Loops

A `for` loop over a type that is not a range, an array or a slice calls these traits. The collections of
[`std.collections`](collections.md) implement them. See
[iterators](../../language-reference/book/expr/control-flow.html#iterators) in the language reference.

### `Iterator` {#Iterator}

```oof,item
pub trait Iterator[T] {
    /// The next value, `none` once there are no more (later calls may return `none` again or start over).
    ?T mut.next()
}
```

A source of values that a `for` loop takes one by one: `for x in it` calls `it.next()` until it returns `none`.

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
    for i in Countdown(3) { io::println(i) }
    0
}
```

```text
3
2
1
```

### `Iterable` {#Iterable}

```oof,item
pub trait Iterable[T] {
    /// An iterator over links to the elements; it links to `this`.
    Iterator[T] .iter()
}
```

A container whose elements a loop can read: `for x in &c`, or `for &x in c`, iterates over `c.iter()`. The loop
variable is a link to an element, and the container stays usable. The return type `Iterator[T]` stands for some type
that implements `Iterator[T]`; the implementation chooses it.

### `IterableMut` {#IterableMut}

```oof,item
pub trait IterableMut[T] {
    /// An iterator over mutable links to the elements; it links to `this`.
    Iterator[T] mut.iter_mut()
}
```

A container whose elements a loop can change: `for x in &mut c`, or `for &mut x in c`, iterates over `c.iter_mut()`.
The loop variable is a mutable link to an element.

### `IntoIterator` {#IntoIterator}

```oof,item
pub trait IntoIterator[T] {
    /// An iterator that owns the elements of `c`.
    Iterator[T] into_iter(Self c)
}
```

A container that a loop can use up: `for x in c` moves `c` into the iterator, which hands out the elements themselves.
If the loop ends early, the remaining elements are destroyed. Outside a loop, write `c->into_iter()`.

## Indexing

These traits give `x[k]` a meaning for types that are not arrays or slices. `Map` and `Deque` of
[`std.collections`](collections.md) implement them. See
[indexing traits](../../language-reference/book/items/traits.html#indexing-traits) in the language reference.

### `Index` {#Index}

```oof,item
pub trait Index[K, V] {
    /// A link to the element at `key`; panics if there is none.
    &V .index(K key)
}
```

A container whose elements `x[k]` reads: `x[k]` stands for `*x.index(k)`. A type can implement the trait for several
key types; the type of `k` decides which implementation is used. `index` panics if there is no element for the key.

### `IndexMut` {#IndexMut}

```oof,item
pub trait IndexMut[K, V]: Index[K, V] {
    /// A mutable link to the element at `key`; panics if there is none.
    &mut V mut.index_mut(K key)
}
```

A container whose elements `x[k]` changes. `x[k] = v`, `x[k] += 1`, `&mut x[k]` and calls of `mut.` methods on `x[k]` use
`*x.index_mut(k)`. A type that implements this trait must also implement `Index` with the same arguments.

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

## Results and errors

### `Result` {#Result}

```oof,item
@linear(T, E) @impl(Fmt)
pub enum Result[T, E](
    /// Success, with the value.
    Ok(T value),
    /// Failure, with the error.
    Err(E error),
)
```

The outcome of an operation that can fail: `Ok` with its value, or `Err` with the error. A function that can fail
returns one: `T f() !E` is another way to write `Result[T, E] f()`. A result is handled at the call or later, with
`catch`, with `!` (pass the error on), with `!!` (panic on an error) or with `match`. It is a copy type if `T` and `E`
are, and linear if one of them is linear. See
[results](../../language-reference/book/types/results.html) in the language reference.

```oof
use std.io

@copy
enum DigitErr(Empty, BadDigit)

u32 digit([]char s) !DigitErr {
    if s.len == 0 { oof::Empty }
    s[0].digit_value(10) else oof::BadDigit
}

u8 main() {
    r := digit("7")       // stored and handled later
    match r {
        Ok(v) => io::println(f"ok: {v}"),
        Err(e) => io::println(f"failed: {e}"),
    }
    d := digit("x") catch e {
        io::println(f"failed: {e}")
        0
    }
    io::println(d)
    0
}
```

```text
ok: 7
failed: BadDigit
0
```

### `Fallible` {#Fallible}

```oof,item
pub trait Fallible[T, E] {
    /// The outcome: the value, or the error.
    Result[T, E] into_result(Self self)
}
```

A type of your own whose values hold the outcome of an operation that can fail. `catch`, `!` and `!!` accept every value
whose type implements this trait; `Result` does. See
[error handling](../../language-reference/book/errors.html#fallible-and-fromerror).

### `FromError` {#FromError}

```oof,item
pub trait FromError[E] {
    /// The value standing for the error `error`.
    Self from_error(E error)
}
```

A type that a function can return an error as. In a function that returns such a type `R`, `x!` returns
`R::from_error(e)` if `x` fails with the error `e`. `Result` implements this trait.

## Functions

The compiler implements these functions itself.

### `replace` {#replace}

```oof,item
T replace[T](&mut T place, T value)
```

Stores `value` in `place` and returns the previous value. This is the way to take a value out of a place that must not
be left empty, such as the target of a link: `rest := replace(&mut node.next, none)`.

### `swap` {#swap}

```oof,item
u0 swap[T](&mut T a, &mut T b)
```

Exchanges the values of `a` and `b`.

### `ignore` {#ignore}

```oof,item
u0 ignore[T](#own T p)
```

Gives up the [owning raw pointer](../../language-reference/book/types/indirection.html#owning-raw-pointers) `p` without
freeing its memory, a deliberate leak. Also written `p->ignore()`.

The *memory predicates* `unlinked(p)`, `owns(p, q)`, `unviewed(p)` and `unlocked` need no `use` either. They ask about
the state of memory in `if` conditions and `assume` statements; see
[assumptions](../../language-reference/book/hbc/assume.html).
