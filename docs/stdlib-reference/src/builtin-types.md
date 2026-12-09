# Built-in types

Operations the compiler provides on built-in types; they need no import.

## Arrays and slices: `[T; N]`, `[]T`, `[]mut T`

| Operation | Result |
|---|---|
| `a.len` | the number of elements (`usize`) |
| `a[i]` | element `i`, bounds-checked unless proven in range |
| `a[i..j]`, `a[i..]`, `a[..j]`, `a[..]` | a slice of the elements `i` to `j - 1` |
| `x in a`, `x !in a` | whether an element `== x` exists (a linear scan; *since 0.0.7*, see [Membership](../../language-reference/book/expr/operators.html#membership)) |

See [Arrays and slices](../../language-reference/book/types/arrays.html).

## Growable arrays: `[T]`

| Operation | Result |
|---|---|
| `new [T]` | an empty growable array |
| `new [a, b, c]`, `new [e; n]` | a growable array holding the elements |
| `v.push(x)` | appends `x` (moves it into the array); may relocate the buffer |
| `v.pop()` | removes the last element and returns it, `?T`: `none` if the array is empty |
| `v.len`, `v[i]`, slicing | as for arrays |
| `for x in v`, `for &x in v`, `for &mut x in v` | copies (copy elements) or consumes `v`; links to the elements (since 0.0.6, see [`for`](../../language-reference/book/expr/control-flow.html#for)) |

Growing the buffer may move its elements, so `push` is rejected or checked while links into the array exist
([address stability](../../language-reference/book/hbc/address-stability.html)).

## Promises: `Promise[T]`

The value of a `context { .. }` block ([concurrency](../../language-reference/book/concurrency.html)). A promise is linear: it must be consumed
by exactly one of

```oof
pub T  Promise::join(Promise[T] p)      // waits for the context and returns its value
pub u0 Promise::cancel(Promise[T] p)    // requests cancellation, waits for the context to stop, discards the value
```

called as `p->join()` and `p->cancel()` (the move-call operator, *since 0.0.6*; `Promise::join(p)` is the same call).
