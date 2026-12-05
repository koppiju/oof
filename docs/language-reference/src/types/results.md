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

1. `E` is an error type as after `!`: an error set, an enum without payloads or an enum set. `Result[T, empty]`
   cannot fail.
2. A function returning `Result[T, E]` cannot have an error clause as well.
3. Every call is handled where it is made, with `catch`, `!` or `!!` (see [Error handling](../errors.md)).
   Results are not values yet: `Result[T, E]` can only be the return type of a function or function type, and a
   result cannot be stored, passed or matched. This is planned (D228).
4. Diagnostics show the outcome of a call as `Result[T, E]` and signatures in the `T f() !E` form.
