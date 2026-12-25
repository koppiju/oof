# std.cmp

Comparing values: the traits `Eq` and `Ord` behind the operators `==`, `<` and so on, and the methods `max`, `min` and
`clamp`. Implement `Eq` and `Ord` for a type of your own to compare its values with the operators, sort them, or use
them as keys. In most cases the compiler can do it: `@impl(Eq, Ord)`.

```oof
use std.io

@impl(Eq, Ord)
struct Person([char] name, u32 age)

u8 main() {
    io::println(Person("Ann", 40) < Person("Ann", 41))
    io::println(Person("Bob", 1) > Person("Ann", 99))

    mut [[char]] names = ["mia", "Bob", "ann"]
    names.sort()
    io::println(names)

    io::println(f"{3.max(7)} {3.min(7)} {12.clamp(0, 10)}")
    0
}
```

```text
true
true
[Bob, ann, mia]
7 3 10
```

No `use` is needed: `Eq`, `Ord` and `Ordering` are part of the [prelude](prelude.md).

## Which types can be compared

- Numbers, `u1` and `char` have all comparison operators built in. Enums whose variants hold no values and error sets
  have `==` and `!=`.
- Arrays, growable arrays and slices are compared element by element if their elements can be compared. `<` uses the
  lexicographic order: the first difference decides, and a sequence comes before a longer one that starts with it.
- Text is a sequence of `char`, that is, of bytes. So `"Zoe" < "ann"`, because the upper-case ASCII letters come before
  the lower-case ones, and text in UTF-8 is ordered by code point. For an order that ignores the case of ASCII letters,
  compare the results of `s.to_lower()`. `std` has no language-specific order.
- A struct or enum of your own implements `Eq` and `Ord`, either with `@impl(Eq, Ord)` or by hand. The generated
  implementations compare the fields in the order of their declaration; an enum is compared by its variant first.

See [comparison operators](../../language-reference/book/expr/operators.html#comparison-operators) in the language
reference.

## Traits

### `Eq` {#Eq}

```oof,item
pub trait Eq {
    /// Whether `this` and `other` are equal. Must be an equivalence (reflexive, symmetric, transitive) for collections
    /// and searching to work.
    @pure
    u1 .eq(&Self other)
    /// Whether `this` and `other` differ; by default `!this.eq(other)`.
    @pure
    u1 .ne(&Self other)
}
```

Equality. `a == b` calls `a.eq(&b)`, and `a != b` calls `a.ne(&b)`. An implementation defines `eq`; `ne` has a default
implementation. The other value is only linked, never moved.

`eq` must be an equivalence, otherwise searching and collections do not work: every value equals itself, `a == b`
means `b == a`, and `a == b` with `b == c` means `a == c`.

### `Ord` {#Ord}

```oof,item
pub trait Ord {
    /// Whether `this` comes before, equals or comes after `other`. Must be a total order consistent with `Eq`.
    @pure
    Ordering .cmp(&Self other)
    /// Whether `this < other`.
    @pure
    u1 .lt(&Self other)
    /// Whether `this <= other`.
    @pure
    u1 .le(&Self other)
    /// Whether `this > other`.
    @pure
    u1 .gt(&Self other)
    /// Whether `this >= other`.
    @pure
    u1 .ge(&Self other)
}
```

A total order. `<`, `<=`, `>` and `>=` call `lt`, `le`, `gt` and `ge`. An implementation defines `cmp`; the other
methods have default implementations that use it. The order must agree with `Eq`: `cmp` returns `Equal` exactly for
values that are equal.

```oof
use std.io

@copy
struct Version(u32 major, u32 minor)

impl Eq for Version {
    u1 .eq(&Self other) { this.major == other.major && this.minor == other.minor }
}

impl Ord for Version {
    Ordering .cmp(&Self other) {
        if this.major != other.major { return this.major.cmp(&other.major) }
        this.minor.cmp(&other.minor)
    }
}

u8 main() {
    a := Version(1, 4)
    b := Version(1, 10)
    io::println(f"{a < b} {a == b}")
    newest := a.max(b)
    io::println(f"{newest.major}.{newest.minor}")
    0
}
```

```text
true false
1.10
```

### `Ordering` {#Ordering}

```oof,item
@copy
pub enum Ordering(
    /// The first value comes before the second.
    Less,
    /// Both values are equal.
    Equal,
    /// The first value comes after the second.
    Greater,
)
```

The result of `cmp`.

## Methods of ordered copy types

Every [copy type](../../language-reference/book/ownership/copy-move.html) that implements `Ord` has these methods:
integers, `char`, `u1`, and your own `@copy` types with an `Ord` implementation. In generic code they are available for
`T: Ord + Copy`. Receiver and arguments are copied.

Two groups of types have methods of the same name with another meaning: `f32` and `f64` treat NaN specially
([std.math](math.md)), and for a sequence, `s.max()` and `s.min()` are its largest and its smallest element
([std.slice](slice.md)). For types that are not copied, write `if a > b { a } else { b }`, which moves the chosen
value.

### `max` {#ord-max}

```oof,item
@pure pub T .max(T other)
```

The larger of the two values: `3.max(7)` is 7. If they are equal, the result is `other`.

### `min` {#ord-min}

```oof,item
@pure pub T .min(T other)
```

The smaller of the two values: `3.min(7)` is 3. If they are equal, the result is `this`.

### `clamp` {#ord-clamp}

```oof,item
@pure pub T .clamp(T lo, T hi)
```

`this`, limited to the range from `lo` to `hi`: `lo` if it is below, `hi` if it is above. `lo` must not be greater than
`hi`; otherwise the result is one of the two, without an error.
