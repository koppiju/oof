# std.cmp

Comparison: the traits behind the comparison operators, and `min` and `max`.

```oof
use std.cmp                     // for cmp::min and cmp::max
use std.cmp::{ Ordering }       // Eq, Ord and Ordering are also available through the prelude
```

`==` and `!=` on a type implementing `Eq` call `eq` and `ne`; `<`, `<=`, `>` and `>=` on a type implementing `Ord`
call `lt`, `le`, `gt` and `ge` ([comparison operators](../../language-reference/book/expr/operators.html#comparison-operators)).
The numbers, `u1`, `char` and error sets have these operators built in. Arrays, growable arrays and slices are
compared element by element. `@impl(Eq)` lets the compiler implement `Eq` for a struct or enum, field by field.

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
| `pub T max[T: Ord](T a, T b)` | The larger of two values, `b` if they are equal. Both are moved in; the other one is destroyed. |
| `pub T min[T: Ord](T a, T b)` | The smaller of two values, `a` if they are equal. Both are moved in; the other one is destroyed. |

The methods of both traits take the other value by link; nothing is moved. None of these functions fails.

## Example

```oof
use std.io
use std.cmp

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
    io::println(f"{a < b} {a == b} {cmp::max(3, 7)} {cmp::min(3, 7)}")
    newest := cmp::max(a, b)
    io::println(f"{newest.major}.{newest.minor}")
    0
}
```

```text
true false 7 3
1.10
```

## Planned

`clamp` for `Ord` types.
