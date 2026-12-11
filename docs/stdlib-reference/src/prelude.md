# The prelude

The public names of the prelude are available in every module without `use`
([name resolution](../../language-reference/book/items/modules.html#name-resolution)); a name declared in the module or imported explicitly
takes precedence.

## Traits

```oof
pub trait Copy {}

pub trait Affine {}

pub trait Clone {
    Self .clone()
}
```

- `Copy`: the values of the type are duplicated bit by bit on every transfer. Copy types implement it automatically;
  see [Copy, move and clone](../../language-reference/book/ownership/copy-move.html).
- `Affine` (*since 0.0.5*): values of the type may be destroyed implicitly everywhere. Copy types, structs and
  enums declared without `@linear`, and types with an `@implicit pub` destructor implement it; it cannot be implemented by hand. Use it as a bound
  (`T: Affine`) for generic code that lets values go out of scope; see [Traits](../../language-reference/book/items/traits.html#affine).
- `Clone`: `x.clone()` makes an independent duplicate, including the resources the value owns. The compiler
  implements it on request with `@impl(Clone)` ([compiler-implemented traits](../../language-reference/book/items/traits.html)).
- `Eq`, `Ord` and `Ordering` are re-exported from [std.cmp](cmp.md).
- `Fmt` and `Formatter` are re-exported from [std.fmt](fmt.md) (*since 0.0.7*).

## Functions

```oof
T replace[T](&mut T place, T value)    // stores `value` in `place` and returns the previous value
u0 swap[T](&mut T a, &mut T b)         // exchanges the values of `a` and `b`
u0 ignore[T](#own T p)                 // gives up the owning raw pointer `p` without freeing its memory
```

`ignore` (*since 0.0.7*) consumes an [owning raw pointer](../../language-reference/book/types/indirection.html#owning-raw-pointers)
as a deliberate leak; it is also called as `p->ignore()`.

`replace` and `swap` are intrinsics. They are the way to move a value out of a place the compiler cannot leave moved-out, such as the
target of a link: `old := replace(&mut node.next, none)`
([explicit moves and swaps](../../language-reference/book/ownership/copy-move.html#explicit-moves-and-swaps)).
