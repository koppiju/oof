# Lambdas

A *lambda* is an anonymous function written as an expression. Its value is a function pointer.

```text
lambda = "fn" [ type ] [ "(" [ params ] ")" ] block ;      // params: see Functions
```

- The return type is optional and defaults to `u0`. The parameter list is optional and defaults to no parameters.
- The body is a block; as for every function, its final expression (if any) is the return value, and `return`
  returns from the lambda.
- The value of the lambda expression has the function pointer type `fn R (A1, …, An)`, where `R` is the return type
  and `A1 … An` are the parameter types (see [Function types](../types/functions.md)).

```oof
fn u0 () hello  = fn { io::println("hello") }
fn u32 () eleven = fn u32 { 11 }
fn u32 (u32, u32) add = fn u32 (u32 a, u32 b) { a + b }

r := add(2, 3)
sort(&mut items, fn bool (&Item a, &Item b) { a.key < b.key })
```

## Arrow lambdas (planned, 0.0.2)

From version 0.0.2 on, lambdas are written with an arrow, and this form replaces the `fn` form above (oof keeps
one way to write a lambda):

```text
lambda        = "(" [ lambda_param { "," lambda_param } ] ")" "=>" expression ;
lambda_param  = [ "mut" ] [ type ] identifier ;
```

- The body is any expression; a body with statements is a block: `(u32 a) => { log(a); a * 2 }`.
- A parameter type may be left out when the lambda has an expected function type (a declaration, an argument, a
  field or a return value of type `fn R (A1, …, An)`); the types are then taken from it. Without an expected type,
  every parameter needs a type.
- There is no return type in the lambda itself: it is `R` of the expected type, or else the type of the body (and
  of all `return` operands).
- The rules of this page (no captures, not generic, not `unsafe`) are unchanged. `fn` then only appears in function
  types.

```oof
fn u32 (u32, u32) add = (a, b) => a + b
mul := (u32 a, u32 b) => a * b                 // fn u32 (u32, u32)
hello := () => io::println("hello")            // fn u0 ()
sort(&mut items, (a, b) => a.key < b.key)      // types from the parameter of sort
```

A parenthesised expression followed by `=>` is always a lambda; `(a, b) { … }` without an arrow is not a lambda.

## No captures

A lambda does not capture anything. Its body may refer to items (functions, types, global variables, constants)
and to its own parameters and local variables, but not to local variables, parameters or `this` of the enclosing
function. `break` and `continue` cannot refer to loops outside the lambda.

```oof
u32 base = 10
f := fn u32 (u32 x) { x + base }     // error: base is a local variable of the enclosing function
```

Consequently a lambda is equivalent to a private function item declared at module level with a compiler-chosen name;
evaluating a lambda expression does not allocate and has no effect. Data that a callback needs must be passed to it
explicitly, for example as a link parameter.

## Function pointers

Function pointer types are written `fn R (A1, …, An)` (`R` may be omitted for `u0`). A function pointer is obtained by
naming a function, an associated function, a method (`T::m`, whose first parameter is the receiver link) or by a
lambda. Function pointers are copy types; they cannot be null — use `?fn R (…)` for an optional callback.

Two function pointer types are equal if their parameter types, return types and their `unsafe` marking are equal.
A pointer of type `fn R (…)` converts implicitly to `unsafe fn R (…)`, not vice versa. Lambdas cannot be declared
`unsafe` and cannot be generic. Generic functions can be used as function pointers only when instantiated:
`max::[u32]`.

Calling a function pointer is a call to an unknown callee for hybrid borrow checking; see
[Function types](../types/functions.md) and [The instrumentation report](../hbc/report.md).
