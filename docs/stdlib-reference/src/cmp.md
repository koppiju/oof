# std.cmp

Comparison: the traits behind the comparison operators, and the methods `max`, `min` and `clamp` of every ordered
copy type.

```oof
use std.cmp::{ Ordering }       // Eq, Ord and Ordering are also available through the prelude
```

`==` and `!=` on a type implementing `Eq` call `eq` and `ne`; `<`, `<=`, `>` and `>=` on a type implementing `Ord`
call `lt`, `le`, `gt` and `ge` ([comparison operators](../../language-reference/book/expr/operators.html#comparison-operators)).
The numbers, `u1` and `char` have these operators built in, and so do enums without payloads and enum sets
(`==`, `!=`). Arrays, growable arrays and slices are
compared element by element, lexicographically for `<` (a prefix comes before the longer sequence); *since 0.0.16*
they implement `Eq` and `Ord` in the same way when their elements do, so text (`[char]`, `[]char`) and bytes satisfy
the bounds `T: Eq` and `T: Ord` and can be fields of a struct declared `@impl(Eq, Ord)`. The trait functions call
the same code as the operators, and these implementations cannot be written by hand.

Text is compared by its bytes: `char` is a byte, so `"Zoe" < "ann"` (upper-case ASCII letters come before
lower-case ones) and text in UTF-8 orders by code point. There is no locale-aware collation in `std`; compare
`s.to_lower()` copies, or write an `Ord` implementation, for another order. These comparisons need no runtime
check: the library loops are proven within bounds, so sorting a list of names or comparing nested arrays adds
nothing to the report. `@impl(Eq)` lets the compiler implement `Eq` for a struct or enum, field by field,
and `@impl(Ord)` (*since 0.0.16*) `Ord`, lexicographically by the fields in declaration order (an enum by its
variant first).

## Items

| Item | Description |
|---|---|
| `@copy pub enum Ordering(Less, Equal, Greater)` | The result of `Ord::cmp`: the first value comes before (`Less`), equals (`Equal`) or comes after (`Greater`) the second. |
| `pub trait Eq` | Equality. An implementation defines `eq`; `ne` has a default. `eq` must be an equivalence (reflexive, symmetric, transitive) for collections and searching to work. |
| `u1 .eq(&Self other)` | Whether `this` and `other` are equal. |
| `u1 .ne(&Self other)` | Whether they differ; by default `!this.eq(other)`. |
| `pub trait Ord` | A total order. An implementation defines `cmp`; the other methods have default implementations based on it. |
| `Ordering .cmp(&Self other)` | Whether `this` comes before, equals or comes after `other`. Must be a total order consistent with `Eq`. |
| `u1 .lt(&Self other)`, `u1 .le(&Self other)`, `u1 .gt(&Self other)`, `u1 .ge(&Self other)` | `this < other`, `<=`, `>`, `>=`. |

The methods of both traits take the other value by link; nothing is moved. None of these functions fails.

## Methods of ordered copy types

*Since 0.0.9 (D208).* A blanket impl `impl T: Ord + Copy` gives every copy type with a total order these methods:
the numbers, `char`, `u1`, and structs and enums that implement `Ord` and are `@copy`. The prelude loads the
module, so no `use` is needed: `3.max(7)`, `c.clamp('a', 'z')`, `v.max(w)`; in generic code they are available on a
`T: Ord + Copy` (and on `T: int`). They are found after the type's own methods and its trait methods, so a type may
declare its own `max`: `f32` and `f64` do ([std.math](math.md), NaN-aware). The receiver and the arguments are
copied. Arrays, growable arrays and slices do not get these methods even where they are ordered copy types: on them,
`s.max()` and `s.min()` are the extreme elements ([std.slice](slice.md)); a generic `T: Ord` function compares text
instead.

| Method | Description |
|---|---|
| `pub T .max(T other)` | The larger of `this` and `other`, `other` if they are equal: `3.max(7)` is 7. |
| `pub T .min(T other)` | The smaller of `this` and `other`, `this` if they are equal: `3.min(7)` is 3. |
| `pub T .clamp(T lo, T hi)` | `this` limited to `lo..=hi`: `lo` if it is below, `hi` if it is above. Expects `lo <= hi`. |

Values of other types (classes, linear types) are compared with the operators: `if a > b { a } else { b }` moves the
chosen one.

## Examples

Text and other sequences:

```oof
use std.io

@impl(Eq, Ord)
struct Person([char] name, u32 age)

u8 main() {
    mut [[char]] names = ["mia", "Bob", "ann"]
    names.sort()
    io::println(f"{names} {"be" < "bee"} {[[1, 2], [3, 4]] == [[1, 2], [3, 4]]} {[1, 2][..] < [1, 3][..]}")
    io::println(f"{Person("Ann", 40) < Person("Ann", 41)} {Person("Bob", 1) > Person("Ann", 99)}")
    0
}
```

```text
[Bob, ann, mia] true true true
true true
```

A user type:

```oof
use std.io

@copy
struct Version(u32 major, u32 minor)

impl Eq for Version {
    u1 .eq(&Self other) { this.major == other.major && this.minor == other.minor }
}

impl Ord for Version {
    Ordering .cmp(&Self other) {
        if this.major != other.major {
            return if this.major < other.major { Ordering::Less } else { Ordering::Greater }
        }
        if this.minor < other.minor {
            Ordering::Less
        } else if this.minor > other.minor {
            Ordering::Greater
        } else {
            Ordering::Equal
        }
    }
}

u8 main() {
    a := Version(1, 4)
    b := Version(1, 10)
    io::println(f"{a < b} {a == b} {3.max(7)} {3.min(7)} {12.clamp(0, 10)}")
    newest := a.max(b)
    io::println(f"{newest.major}.{newest.minor}")
    0
}
```

```text
true false 7 3 10
1.10
```
