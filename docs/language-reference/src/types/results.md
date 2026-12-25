# Results

A result is the outcome of an operation that can fail: `Ok` with a value, or `Err` with an error. The type
`Result[T, E]` is an enum that every module knows:

```oof,item
pub enum Result[T, E](Ok(T value), Err(E error))
```

Most of the time a program does not mention results: a function declares its errors with `!E`, and the caller handles
them right at the call with `catch`, `!` or `!!` ([Error handling](../errors.md)). A result is useful when the outcome
is needed later: to store it, to collect it, or to look at both cases with `match`.

```oof
use std.io

enum ParseErr(BadDigit)

u32 digit(char c) !ParseErr {
    if c < '0' || c > '9' { oof::BadDigit }
    (c as u8 - '0' as u8) as u32
}

u8 main() {
    [Result[u32, ParseErr]] outcomes = [digit('4'), digit('x')]
    for r in outcomes {
        match r {
            Ok(v) => io::println(f"digit {v}"),
            Err(e) => io::println(f"failed: {e}"),
        }
    }
    0
}
```

```text
digit 4
failed: BadDigit
```

`T f() !E` and `Result[T, E] f()` are two ways to write the same function type. Both forms can be used in declarations,
[function types](functions.md) and [traits](../items/traits.md).

## Results as values

```oof,error
# use std.io
enum ParseErr(BadDigit, Empty)

u32 digit(char c) !ParseErr {
    if c < '0' || c > '9' { oof::BadDigit }
    (c as u8 - '0' as u8) as u32
}

# u8 main() {
r := digit('7')                                // stored: nothing is handled yet
u32 a = digit('7')            // error: a plain value is expected, so handle the call
u32 b = r catch 0              // `catch`, `!` and `!!` handle stored results as well
Result[u32, ParseErr] five = 5                 // a plain value becomes `Ok(5)`
Result[u32, ParseErr] failed = Err(ParseErr::Empty)
#     io::println(f"{a} {b} {five} {failed}")
#     0
# }
```

1. **Storing.** The outcome of a call is stored if the variable has no declared type, or if a `Result` is expected.
   Where a plain value is expected, the call must be handled.
2. **Conversions.** A value of type `T` converts to `Ok`. An error does not convert to `Err` by itself, since `T` and
   `E` may be the same type. A result converts to one with [more errors](../items/enums.md#enum-sets) (`Result[T, A]` to
   `Result[T, A | B]`).
3. **Returning.** A function with errors may return a stored result as its own outcome, if it can have all of its
   errors.
4. **No result gets lost.** Dropping a result without handling it is an error, also with `discard`.
5. **Copying.** A result is a copy type if `T` and `E` are. If one of them is
   [linear](../ownership/lifecycle.md#destructors), the result must be used up too.
6. **Formatting.** `{r}` writes `Ok(5)` or `Err(Empty)`, if `T` and `E` can be formatted.

## Matching a call

`if`, `while` and `match` can look at the outcome of a call directly, without a variable:

```oof
# use std.io
enum ParseErr(BadDigit)

u32 digit(char c) !ParseErr {
    if c < '0' || c > '9' { oof::BadDigit }
    (c as u8 - '0' as u8) as u32
}

# u8 main() {
if Err(e) = digit('x') { io::println(f"failed: {e}") }

text := "12b4"
mut i := 0usize
while Ok(d) = digit(text[i]) {            // stops at the first error
    io::println(f"{d}")
    i += 1
}
#     0
# }
```

```text
failed: BadDigit
1
2
```

This applies if one of the patterns is `Ok(..)` or `Err(..)`. With any other pattern, the call must be handled first:
`if some(x) = find(k)! { .. }`.

## Results and optionals

A value can have both layers: it may fail, and it may be missing. `catch` removes the layer of errors and `else` the
layer of `none`. They are written in the order of the layers, from the outside in:

```oof
use std.io

enum LookupErr(Offline)

?u32 lookup(u32 key, u1 online) !LookupErr {
    if !online { oof::Offline }
    if key == 1 { some(10) } else { none }
}

u8 main() {
    a := lookup(1, true) catch 0 else 0     // `catch` gives a `?u32`, `else` a `u32`
    b := lookup(2, true) catch 0 else 5
    c := lookup(1, false) catch 7 else 0
    io::println(f"{a} {b} {c}")
    0
}
```

```text
10 5 7
```

The fallback is always a plain value: in `catch 7`, the `7` stands for `some(7)`. See
[Chains of `else` and `catch`](../expr/operators.md#chains-of-else-and-catch).
