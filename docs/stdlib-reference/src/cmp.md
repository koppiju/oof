# std.cmp

Comparison. `==` and `!=` on a type implementing `Eq` call `eq` and `ne`; `<`, `<=`, `>` and `>=` on a type
implementing `Ord` call `lt`, `le`, `gt` and `ge`
([comparison operators](../../language-reference/book/expr/operators.html#comparison-operators)). The primitive types implement both traits
where the operators are built in.

```oof
pub copy enum Ordering { Less, Equal, Greater }

pub trait Eq {
    bool .eq(&Self other)
    bool .ne(&Self other) { !this.eq(other) }
}

pub trait Ord {
    Ordering .cmp(&Self other)
    bool .lt(&Self other) { this.cmp(other) == Ordering::Less }
    bool .le(&Self other) { this.cmp(other) != Ordering::Greater }
    bool .gt(&Self other) { this.cmp(other) == Ordering::Greater }
    bool .ge(&Self other) { this.cmp(other) != Ordering::Less }
}

pub T max[T: Ord](T a, T b)    // the larger value; `b` if they are equal
pub T min[T: Ord](T a, T b)    // the smaller value; `a` if they are equal
```

An implementation of `Ord` must define `cmp` as a total order; the other methods have default implementations.

```oof
use std.cmp

u8 main() {
    m := cmp::max(3, 7)    // 7
    0
}
```
