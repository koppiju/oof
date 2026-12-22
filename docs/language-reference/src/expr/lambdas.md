# Lambdas

A *lambda* is an anonymous function written as an expression. Its value is a function pointer.

*Since 0.0.2* lambdas are written with an arrow. (0.0.1 wrote them `fn R (params) { .. }`; that form was only parsed,
never type-checked, and is now a syntax error: `fn` only appears in [function types](../types/functions.md).)

```text
lambda        = "(" [ lambda_param { "," lambda_param } [ "," ] ] ")" "=>" expression ;
lambda_param  = [ "mut" ] [ type ] identifier ;
```

```oof
fn u32 (u32, u32) add = (a, b) => a + b
mul := (u32 a, u32 b) => a * b                 // fn u32 (u32, u32)
hello := () => io::println("hello")            // fn u0 ()
sort(&mut items, (a, b) => a.key < b.key)      // types from the parameter of sort
```

- **Parameters** are written like function parameters, `[mut] T name`, but the type may be left out when the lambda
  has an *expected function type* `fn R (A1, …, An)`: a typed declaration, a call argument, a field, a return value
  or a branch of an expression that has such a type (also through `?fn R (…)`). Parameter `i` then has type `Ai`; the
  number of parameters must be `n`. Without an expected type every parameter needs a type.
- **Return type.** A lambda has no written return type. It is `R` of the expected type, or else the type of the body,
  which is converted to the type of the first `return` operand in the body if there is one. A body of type `u0`
  (or one that never completes) gives `u0`.
- **Body.** The body is any expression; a body with statements is a block: `(u32 a) => { log(a); a * 2 }`. As in
  every function, `return` returns from the lambda.
- The value of the lambda expression has the function pointer type `fn R (A1, …, An)` (see
  [Function types](../types/functions.md)).

```oof
u32 apply(u32 x, fn u32 (u32) f) { f(x) }

r := apply(2, (x) => x * 3)                    // 6: x has type u32
sign := (i64 x) => {                           // fn i64 (i64)
    if x < 0 { return -1 }
    if x == 0 { return 0 }
    1
}
```

**Parsing.** In operand position, a `(` whose matching `)` is followed by `=>` starts a lambda; otherwise it is a
parenthesised expression. `(a, b) { … }` without an arrow is not a lambda. The body extends as far to the right as an
expression does: `f((a) => a + 1, 2)` passes the lambda `(a) => a + 1` and `2`. In a `match` arm, `=>` follows the
pattern, so `p => (x) => x + 1` is an arm whose value is a lambda; the `=>` after a guard ends the guard
(`p if (a || b) => ..` is not a lambda; a lambda inside a guard must be inside parentheses or brackets, e.g. as a call
argument).

## No captures

A lambda does not capture anything. Its body may refer to items (functions, types, global variables, constants)
and to its own parameters and local variables, but not to local variables, parameters or `this` of the enclosing
function. `break` and `continue` cannot refer to loops outside the lambda. *Since 0.0.9-preview (D228)*, a
lambda can fail: where a function type `fn T (..) !E` is expected, it fails with `E` (`!` and `oof` inside it as in a
function declared `!E`); without an expected function type, its error type is inferred: the union of the enum sets
and enums without payloads it forwards and raises, or the one other error type they all are. *Since 0.0.20
(preview)*, it is the [error union](../errors.md#error-unions) of everything it forwards and raises (before,
several different types other than enums were an error that asked for an expected type). Where the expected function type cannot fail, errors inside the lambda
must be handled there (`catch`, `!!`).

```oof
checked := (char c) => {                // fn u32 (char) !ParseErr | RangeErr
    v := digit(c)!                      // ParseErr
    if v > 5 { oof RangeErr::TooBig }
    v
}
```

```oof
u32 base = 10
f := (u32 x) => x + base             // error: a lambda cannot capture `base` from the enclosing code
```

Consequently a lambda is equivalent to a private function item declared at module level with a compiler-chosen name;
evaluating a lambda expression does not allocate and has no effect. Data that a callback needs must be passed to it
explicitly, for example as a link parameter.

A lambda is not a constant expression; a global initialized with one gets it at run time, before `main` (*since
0.0.6*, see [Run-time initializers](../items/globals.md#run-time-initializers)). In
a call of a generic function, an argument's expected type is known only once the type arguments it mentions are
inferred from the arguments before it; a lambda whose parameter types are still open there needs explicit parameter
types (or explicit type arguments, `map[u32, u32](..)`).

## Function pointers

Function pointer types are written `fn R (A1, …, An)` (`R` may be omitted for `u0`). A function pointer is obtained by
naming a function, an associated function, a method (`T::m`, whose first parameter is the receiver link) or by a
lambda. Function pointers are copy types; they cannot be null — use `?fn R (…)` for an optional callback.

Two function pointer types are equal if their parameter types, return types and their `unsafe` marking are equal.
A pointer of type `fn R (…)` converts implicitly to `unsafe fn R (…)`, not vice versa. Lambdas cannot be declared
`unsafe` and cannot be generic. Generic functions can be used as function pointers only when instantiated:
`max[u32]`.

Calling a function pointer is a call to an unknown callee for hybrid borrow checking; see
[Function types](../types/functions.md) and [The instrumentation report](../hbc/report.md).
