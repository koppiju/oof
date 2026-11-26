# The prelude

The public names of the prelude are available in every module without `use`
([name resolution](../../language-reference/book/items/modules.html#name-resolution)); a name declared in the module or imported explicitly
takes precedence.

## Traits

```oof
pub trait Copy {}

pub trait Clone {
    Self .clone()
}
```

- `Copy`: the values of the type are duplicated bit by bit on every transfer. Copy types implement it automatically;
  see [Copy, move and clone](../../language-reference/book/ownership/copy-move.html).
- `Clone`: `x.clone()` makes an independent duplicate, including the resources the value owns. The compiler
  implements it on request with `@impl(Clone)` ([compiler-implemented traits](../../language-reference/book/items/traits.html)).
- `Eq`, `Ord` and `Ordering` are re-exported from [std.cmp](cmp.md).

## Functions

```oof
T replace[T](&mut T place, T value)    // stores `value` in `place` and returns the previous value
u0 swap[T](&mut T a, &mut T b)         // exchanges the values of `a` and `b`
```

Both are intrinsics. They are the way to move a value out of a place the compiler cannot leave moved-out, such as the
target of a link: `old := replace(&mut node.next, none)`
([explicit moves and swaps](../../language-reference/book/ownership/copy-move.html#explicit-moves-and-swaps)).
