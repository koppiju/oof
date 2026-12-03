# Error handling

oof distinguishes two kinds of failure:

- **Errors** are expected failures that the caller is meant to handle, such as a missing file or malformed input.
  A function declares the errors it can return with an [error set](items/errsets.md) clause, and every caller must
  handle them explicitly. Errors are ordinary return values: returning an error is as cheap as returning a value,
  and destroys the function's locals the same way.
- **Panics** are failures the program cannot reasonably continue from: violated assumptions, failed runtime checks,
  and errors that the program chose not to handle. A panic prints a message and aborts the process immediately.

## Fallible functions

A function with an error set clause `!E` is *fallible*:

```oof
errset MathErr ( DIV_ZERO, OVERFLOW )

u32 div(u32 a, u32 b) !MathErr {
    if b == 0 { oof::DIV_ZERO }
    a / b
}
```

A call of a fallible function `T f(...) !E` completes in one of two ways: it *succeeds* and yields a value of type
`T`, or it *fails* and yields an error id of `E`. The two outcomes are not combined into one value that can be
stored or passed around. The caller must decide what happens on failure at the call itself, with one of
[`catch`](#catch), [`!`](#forwarding-errors), or [`!!`](#aborting-on-errors):

```oof
u32 a = div(x, y) catch { 0 }       // handle: use 0 on failure
u32 b = div(x, y)!                  // forward the error to our caller
u32 c = div(x, y)!!                 // panic on failure
u32 d = div(x, y)                   // error: unhandled errors of `MathErr` from call to `div`
```

A function can return both an optional and an error: `?Record find([]char key) !IoErr`. The error is handled
first, and the result is a `?Record`.

This requirement applies to every kind of call to a fallible function: calls of functions, methods, associated
functions, and calls through [function pointers](#function-pointers).

## Throwing errors

```text
oof_expr  = "oof" "::" path [ "!!" ]          // path: an error id, `E` or `Set::E`
          | "oof" expression [ "!!" ] ;
```

`oof::E` *throws* the error id `E`: the current function fails with `E`.

1. `E` must be an id of the current function's error set. An unqualified name is looked up among the ids of that
   set. If the set contains several ids of that name, the id must be qualified: `oof::IoErr::NOT_FOUND`.
2. A function without an error set clause cannot throw: `oof::E` there is a compile error. Use `oof::E!!` to
   panic instead.
3. Throwing behaves like `return`. The function's live locals and parameters are destroyed in the same order as on
   a `return`, and control returns to the caller, which receives the error.
4. `oof e` throws the error held by the expression `e`, whose type must be an error set type `S` with `S` a subset
   of the function's error set. This form rethrows a [bound error](#binding-the-error).
5. Like `return`, a throw cannot leave a [`context` block](concurrency.md): `oof::E` and `oof e` inside a context
   block are compile errors (`oof::E!!` is allowed).

An `oof` expression is a [diverging expression](expr/index.md#diverging-expressions). It is usually written as a
statement (`oof::E`), but it can also stand where a value is expected: `u32 n = opt ?? oof::MISSING`. Like the
operand of `return`, the operand of `oof e` extends as far to the right as possible. A `!!` that directly follows
the operand belongs to the `oof` expression and is not applied to the operand as a postfix operator.

```oof
errset ParseErr ( EMPTY, BAD_DIGIT )

u32 parse([]char s) !ParseErr {
    if s.len == 0 { oof::EMPTY }
    mut u32 v = 0
    for i in 0..s.len {
        u8 c = s[i] as u8
        if c < '0' as u8 || c > '9' as u8 { oof::ParseErr::BAD_DIGIT }
        v = v * 10 + (c - '0' as u8) as u32
    }
    v
}
```

## `catch`

```text
catch_expr = postfix "catch" [ identifier ] block ;      // a postfix operator, see Operators
```

`call catch b` evaluates the fallible call. If the call succeeds, its value is the value of the `catch` expression.
If it fails, the block `b` is evaluated instead, and its value becomes the value of the `catch` expression.

1. The left operand must be a call of a fallible function. `catch` applied to anything else is a compile error.
2. The type of the `catch` expression is determined as for `if c { v } else { b }`, where `v` is the call's
   success value (see [Control flow](expr/control-flow.md)). The block either produces a value that unifies with
   the call's result type, or it diverges: `return`, `break`, `continue`, `oof` (throw or panic), or a panic.
3. `catch` binds tighter than every binary operator. In `a + f() catch { 0 }`, the `catch` applies to `f()`, and
   the sum is `a + (f() catch { 0 })`.

```oof
u32 r = div(x, y) catch { 0 }                 // fallback value
u32 s = div(x, y) catch { return 1 }         // leave the function
?u32 t = div(x, y) catch { none }             // the result type is ?u32
u0 log_all([]u32 xs) {
    for x in xs {
        u32 q = div(100, x) catch { continue }    // x: u32
        io::println(f"{q}")
    }
}
```

### Binding the error

`catch e { ... }` binds the error id to the name `e` inside the block. `e` is an immutable local of the callee's
error set type (see [Error sets as types](items/errsets.md#error-sets-as-types)). It can be compared, matched,
passed on, and rethrown:

```oof
errset AppErr = IoErr | ParseErr

Config load_or_default([]char path) !AppErr {
    [char] text = read_file(path) catch e {
        match e {
            IoErr::NOT_FOUND => return Config::default(),
            _                => oof e,       // rethrow all other I/O errors
        }
    }
    parse_config(&text)!
}
```

### Printing errors

*Since 0.0.7 (D154).* Every error set implements [`Fmt`](../../stdlib-reference/book/fmt.html), so a caught error can
always be printed: `{e}` writes its id, `{e:#}` the id qualified by the error set that declares it. This holds for
combined sets too; the qualification names the declaring set, not the union the error was caught as:

```oof
errset ParseErr ( EMPTY, BAD_DIGIT )
errset RangeErr ( TOO_BIG )
errset NumErr = ParseErr | RangeErr

u32 v = parse(input) catch e {                  // e: NumErr
    io::println(f"failed: {e} ({e:#})")         // failed: TOO_BIG (RangeErr::TOO_BIG)
    0
}
```

An error id is padded like a string (`{e:>12}`), can be passed where a `Fmt` bound is required, and `e.to_str()` is
its id as a `[char]`. The ids of `oof::NAME!!` (below) are no values; they appear in the panic message only.

### Matching errors

A [`match`](expr/match.md) on a value of an error set type `E` has arms whose patterns are error ids of `E`.
They are written as paths, `IoErr::DENIED`, because a single identifier in a pattern always introduces a binding.
The path may also go through a union that contains the id (`AppErr::DENIED`) if the name is unambiguous there.
Several ids can share an arm with `|`. The arms must cover every id of `E`, or end with a
wildcard arm `_`. Since `all` contains every error of the program, matching on a value of type `all` always needs
`_`.

```oof
[]char describe(IoErr e) {
    match e {
        IoErr::NOT_FOUND                     => "no such file",
        IoErr::DENIED | IoErr::BROKEN_PIPE   => "access failed",
    }
}
```

## Forwarding errors

`call!` forwards the error of a failed call: the current function immediately fails with the same error id, as if
it had executed `oof e` with the caller's error `e`. On success, `call!` yields the call's value.

1. The operand must be a call of a fallible function with error set `S`.
2. The current function must have an error set clause `!T` with `S ⊆ T` (see
   [Set semantics](items/errsets.md#set-semantics)). Otherwise forwarding is a compile error, because the error
   could escape undeclared.
3. As with any throw, the current function's live locals are destroyed before control returns. The temporaries of
   the current expression are destroyed too, including the values of operands that were already evaluated.
4. Like a throw, forwarding cannot leave a `context` block.

```oof
errset ReadErr = IoErr | ParseErr

u32 read_number([]char path) !ReadErr {
    [char] text = read_file(path)!      // IoErr ⊆ ReadErr
    parse(&text)!                        // ParseErr ⊆ ReadErr
}

u32 broken([]char path) !ParseErr {
    [char] text = read_file(path)!      // error: `IoErr` is not a subset of `ParseErr`
    parse(&text)!
}
```

`!` is a postfix operator with the same precedence as calls and field access. Note that `f()!=x` is lexed as
`f() != x`. Write `f()! == x` to compare a forwarded result.

## Aborting on errors

`call!!` panics if the call fails. On success it yields the call's value. The panic message names the error id and
the location of the `!!`. `!!` is how fallible functions are called where failure would be a bug, and how `main`,
which cannot have an error set, deals with errors it does not handle otherwise:

```oof
u8 main() {
    c := load_or_default("app.conf")!!
    run(&c)
    0
}
```

`!!` applies only to calls of fallible functions. [Optionals](types/optionals.md#inspecting-optionals) are unwrapped
with `?!` (*since 0.0.2*): if a function returns `?T` and can fail, `f()!!` handles the error and yields `?T`, and
`f()!!?!` also unwraps the optional.

## Panics

A *panic* stops the program. There is no unwinding: when a panic occurs, the runtime

1. writes a message to the standard error stream, consisting of the line `panic: <reason>`, the source location
   (`file:line:column`) of the operation that panicked, and, for failed memory-safety checks, the id of the check in
   the [instrumentation report](hbc/report.md),
2. aborts the process. On POSIX systems it raises `SIGABRT`, so the exit status indicates abnormal termination.

No destructor runs, no global or thread-local variable is destroyed, and buffered output that has not been flushed
may be lost. Panics cannot be caught.

Panics are caused by:

| Cause | Reason in the message |
|---|---|
| `oof::E!!` / `oof e!!` | `error Set::E` |
| `call!!` on a failed call | `unhandled error Set::E from call to f` (`f` is `a function pointer` for calls through function pointers) |
| `opt?!` on `none` | `unwrapped none` |
| integer overflow, division by zero, shift out of range | `integer overflow`, `division by zero`, `shift amount out of range` (see [Primitive types](types/primitive.md#integer-arithmetic)) |
| array or slice index out of range | `index i out of range for length n`, with the index and the length (*since 0.0.12, preview*: `runtime check B0001 in main failed: index 9 out of range for length 2`) |
| failed runtime memory-safety check | the kind of check (see [Runtime checks](hbc/runtime-checks.md)) |
| standard library functions | as documented for the function |

### `oof::E!!`

`oof::E!!` panics with error `E`. Unlike a throw:

1. `E` can be any error id visible in the current module, in any error set (qualified: `oof::MathErr::DIV_ZERO!!`).
   An unqualified name is looked up in the current function's error set. *Since 0.0.7 (D144)*, an unqualified name
   that the function's set does not contain (or in a function without an error set) need not be declared at all:
   `oof::THIS_SHOULD_NOT_HAPPEN!!` panics with that name, `panic: error THIS_SHOULD_NOT_HAPPEN`. The name only
   documents why the program stops; without `!!` an undeclared name stays a compile error.
2. It does not require an error set clause, and it does not make the function fallible.
3. Editors complete after `oof::` the ids of the function's error set; in a function without an error set, the ids of
   every error set visible there.

```oof
f32 hard_div(f32 a, f32 b) {
    if b == 0.0 { oof::MathErr::DIV_ZERO!! }
    a / b
}
```

## Where errors cannot occur

The following functions must not have an error set clause. A failure inside them must be handled there, or must
panic:

- `main`,
- the intrinsic functions `init`, `clone`, and `drop` (the compiler calls them implicitly, so there is no call
  site at which an error could be handled),
- functions in `extern` blocks,
- `@test` functions.

## Function pointers

The type of a pointer to a fallible function includes its error set: `fn u32 (u32, u32) !MathErr`. A function with
error set `S` converts to a function pointer type with error set `T` if `S ⊆ T`. A function without an error set
converts to any fallible pointer type with otherwise equal signature. Calls through a fallible function pointer must
be handled like direct calls. `!all` is the error set of a pointer that may refer to functions with arbitrary error
sets.

```oof
fn u32 (u32, u32) !MathErr op = div
u32 r = op(6, 3)!!
```

## Errors and traits

A required trait function may declare an error set. Implementations may declare a subset of it, including none
(see [Trait impls](items/traits.md#trait-impls)). Calls through the trait are checked against the error set
declared in the trait.

## Summary

| Construct | Meaning |
|---|---|
| `errset E ( A, B )` | declares error ids `E::A`, `E::B` |
| `errset U = E \| F` | union of error sets |
| `T f() !E { ... }` | `f` returns a `T` or fails with an id of `E` |
| `oof::A` | fail the current function with `A` |
| `oof e` | fail with the error held by `e` |
| `oof::E::A!!` | panic with `E::A` |
| `f() catch { v }` | on failure, evaluate the block instead |
| `f() catch e { ... }` | the same, with the error bound to `e` |
| `f()!` | on failure, fail the current function with the same error |
| `f()!!` | on failure, panic |
