# Results

*Since 0.0.9-preview (D228).* `Result[T, E]` is the outcome of an operation that can fail: `Ok` with a value of
type `T`, or `Err` with an error of type `E`. It is an enum of the prelude:

```oof
pub enum Result[T, E](Ok(T value), Err(E error))
```

A function that can fail returns a result. The [error clause](../errors.md) is a shorter way to write the same
signature: `T f() !E` and `Result[T, E] f()` are one signature, also in [function types](functions.md) and
[trait impls](../items/traits.md), so a function written in one form fits a pointer type or trait function
written in the other.

```oof
Result[u32, ParseErr] digit(char c) {
    if c < '0' || c > '9' { oof::BadDigit }
    (c as u8 - '0' as u8) as u32               // the value of a success
}

fn u32 (char) !ParseErr f = digit              // the same type
u32 d = digit('7')!                            // handled like any call that can fail
```

Rules:

1. `E` is an error type as after `!` (see [Error types](../errors.md#error-types)).
2. A function returning `Result[T, E]` cannot have an error clause as well.
3. Diagnostics show the outcome of a call as `Result[T, E]` and signatures in the `T f() !E` form.

## Results as values

A result is an ordinary value: it can be stored, passed, returned, put into collections and matched.

```oof
r := digit(c)                                  // Result[u32, ParseErr]: nothing is handled yet
Result[u32, ParseErr | RangeErr] w = digit(c)  // stored with a larger error type
match r {
    Ok(v)  => use(v),
    Err(e) => io::println(f"failed: {e}"),
}
u32 v = r!                                     // `catch`, `!` and `!!` handle any result, not only calls
Result[u32, ParseErr] five = 5                 // a value where a result is expected is `Ok(5)`
Result[u32, ParseErr] none = Err(ParseErr::Empty)
```

1. A call's outcome is stored where a result is expected: in a variable declared without a type (`r := f()`), in a
   variable, parameter or field of a `Result` type, and wherever else a value of that type is expected. Where a plain
   `T` is expected, the call must be handled (`u32 v = f()` is an error that says so).
2. A value of type `T` converts to `Result[T, E]` as `Ok`. There is no implicit conversion of an error to a result
   (`Err(e)` is written, since `T` and `E` may be the same type).
3. `Result[T, S]` converts implicitly to `Result[T, S']` if `S ⊆ S'` ([enum sets](../items/enums.md#enum-sets)).
4. A fallible function may return a stored result as its outcome: `T f() !E` returning a `Result[T, S]` with
   `S ⊆ E` (its final expression or `return r`) returns its value or fails with its error, which is recorded in
   the [error trace](../errors.md#error-traces) as forwarded.
5. Losing a result is an error: a statement `r;` or `discard r` that drops it unhandled is rejected, like an
   unhandled call.
6. A result is copied if `T` and `E` are copy types, and linear if one of them is linear (it must then be consumed
   by a handler or a `match`); otherwise it is moved and destroyed like an enum.
7. Stored results are laid out like any enum (a tag and the payload of the variant). The outcome of a call keeps
   its compact form (see [Error types](../errors.md#error-types)); converting it into a stored result, and back
   where it is handled or returned, costs a branch.
8. `Result[T, E]` implements [`Fmt`](../../stdlib-reference/book/fmt.html) if `T` and `E` do (*since 0.0.9-preview*,
   D241): `{r}` writes `Ok(5)` or `Err(BadDigit)`, with the value and the error formatted as they are on their own.

## Matching a call

A call of a fallible function can be matched directly: in `if p = f()`, `while p = f()` and `match f() { .. }`, the
call is taken as its `Result[T, E]` value, exactly as if it were stored first (`r := f()` and then matched), when
the patterns are `Result` patterns (*since 0.0.9-preview*, D228):

```oof
while Ok(t) = next_token(&mut ts) { tokens.push(t) }     // stops at the first error
if Err(e) = save(doc) { io::println(f"not saved: {e}") }
match digit(c) {
    Ok(v)  => use(v),                          // v: u32
    Err(e) => io::println(f"failed: {e}"),     // e: ParseErr
}
```

1. The patterns are `Result` patterns if one of them is an `Ok(..)` or `Err(..)` pattern (bare or written
   `Result::Ok(..)`, also inside `|`) and all others are such patterns, bindings or `_`. `Ok` and `Err` are resolved
   from the type of the result, like the variants of any enum.
2. With any other pattern (`some(x)`, `none`, a literal, a variant of another enum) the pattern matches the value of
   the call, so the call must be handled: `if some(x) = f()!`. The error for an unhandled call there points at the
   pattern and proposes the `Ok(..)` form or a handler. A call matched only by bindings or `_` must be handled too.
3. The result is a temporary of the condition or `match`: its payloads are moved into the bindings or destroyed when
   the block ends, exactly as for a stored result.

## Results and optionals

A result may hold an optional and an optional may hold a result.
[`catch` and `else`](../expr/operators.md#chains-of-else-and-catch) share one precedence level, associate to the
left and each remove one layer, so both layers are handled by writing the operators outside in (*since
0.0.9-preview*, D241). The value given to either is the innermost value: it is
converted to the layer it replaces, to `some(v)` or `Ok(v)`.

```oof
Result[?u32, ParseErr] r = find(key)           // fails, or gives a value that may be missing
u32 a = r catch 0 else 0                       // catch: ?u32 (`0` is `some(0)`), else: u32
?Result[u32, ParseErr] o = cached(key)         // missing, or an outcome
u32 b = o else 0 catch 1                       // else: Result[u32, ParseErr] (`0` is `Ok(0)`), catch: u32
io::println(f"{r} {o else Err(ParseErr::Empty)}")   // e.g. `Ok(some(3)) Err(Empty)`
```
