# Functions

```text
function_decl = [ "unsafe" ] type identifier [ generic_params ]
                "(" [ params ] ")" [ error_clause ] body ;
body          = block | "=>" expression ;   // since 0.0.22, preview
params        = param { "," param } [ "," ] ;
param         = [ "mut" ] type identifier [ ":" condition ] ;
error_clause  = "!" type ;     // the error type: usually an enum or an enum set, `!A | B` (D228)
```

Attributes and `pub` precede the declaration as for every [item](index.md). The declaration starts with the
return type, followed by the name and the parameter list:

```oof
u32 add(u32 a, u32 b) {
    a + b
}

pub f64 mean([]f64 xs) {
    mut sum := 0.0
    for x in xs { sum += x }    // x: f64, a copy of each element
    sum / (xs.len as f64)
}
```

The same form, with a `.` or `mut.` before the name, declares methods inside `impl` blocks. Without a body, it
declares required trait functions and foreign functions. See [Traits](traits.md) and [`extern`](extern.md).
Generic functions are described in [Generics](../types/generics.md).

## Bodies with one expression

*Since 0.0.22, preview* (D-2026-12-22c). A body that is a single expression may be written `=> e` instead of
`{ e }`, also after a postcondition or a measure and for methods; it is exactly that block, and it ends at the end
of the line (or at `;`):

```oof
f32 div(f32 a, f32 b) => a / b
u32 inc(u32 x) ensure inc > x => x + 1

impl Point {
    u32 .sum() => this.x + this.y
}
```

The same form is available for the branches of `if` and the bodies of loops (see
[Control flow](../expr/control-flow.md#bodies-with-one-expression)).

## Parameters

1. Parameter names are unique within a parameter list. A parameter type must not be `u0`.
2. Arguments are passed by value: each argument is [transferred](../ownership/copy-move.md#transfers) into its
   parameter. Copy types are copied, and move types are moved into the callee. To pass a link, the parameter
   has a link type (`&T`, `&mut T`) and the caller passes a link.
3. Parameters are local variables of the function body. They are immutable unless declared `mut`. `mut` on a
   parameter is not part of the function's type: it only allows the body to reassign or mutate its own copy.
4. The callee is responsible for destroying parameters of move types that it does not move elsewhere.

```oof
u0 consume(*Buffer b) { }         // b is destroyed at the end of consume
u0 fill([]mut u8 dst, u8 v) {
    for i in 0..dst.len { dst[i] = v }
}
u32 countdown(mut u32 n) {
    while n > 0 { n -= 1 }
    n
}
```

## Preconditions

*Since 0.0.8* (D86). A parameter may carry a condition after its name, `T name: condition`:

```oof
f32 div(f32 a, f32 b: b != 0) { a / b }
u32 at([]u32 xs, usize i: i < xs.len) { xs[i] }     // no bounds check: `i < xs.len` is a fact
```

Every call must establish the condition statically — by a test before the call, by facts the compiler knows, or by
`assume` (a reported runtime check); there is no implicit runtime check. Inside the function the condition is a
fact: `xs[i]` above needs no bounds check, `a / b` no check for division by zero. The condition may use the
function's parameters (also later ones, `this` in methods) and globals. It is part of the function's type. The
details are in [Conditions](../conditions.md).

## Return values

1. A function returns a value of its return type. The return type `u0` means that the function returns no value.
   Several values are returned as a [tuple](../types/tuples.md) (*since 0.0.9*): `(u32, u1) divmod(u32 a, u32 b)`,
   unpacked by the caller, `q, exact := divmod(7, 2)`.
2. The body is a [block expression](../expr/blocks.md). If the block ends with an expression that is not
   terminated by `;`, that expression is the return value. `return e` returns `e` early. In a function returning
   `u0`, `return` without an operand returns and falling off the end of the body returns too.
3. In a function whose return type is not `u0`, every path through the body must end in a `return`, end in the
   block's final expression, or end in a [diverging expression](../expr/index.md#diverging-expressions) (a throw,
   a panic such as `oof::E!!`, a `loop` that is never left, or a call of a standard library function that never
   returns).
4. The returned value is transferred to the caller. A link may be returned only if it does not point into the
   function's own locals or parameters. Returning one — directly, or inside an optional, a struct, an enum or an
   array that is returned — is a compile error, never a runtime check (*since 0.0.7*): the link would dangle on
   every path that returns it. The error names the local, where the link is created and where it is returned. (A
   link stored through a parameter, `h.r = some(&local)`, is checked at run time instead: it may be cleared before
   the function returns.) See [Lifetime protection](../hbc/lifetime.md).

   ```oof
   &Point max() {
       p := Point(23, 45)
       &p                  // error: `max` returns a link to the local variable `p`, which is destroyed when
   }                       // `max` returns; return `Point` itself, take `&mut Point` or allocate with `new`
   ```

```oof
i32 sign(i32 x) {
    if x < 0 { return -1 }
    if x > 0 { 1 } else { 0 }
}

u32 broken(u1 c) {
    if c { return 1 }
}                       // error: missing return value on the path where `c` is false
```

## Error clause

A function that can fail declares the type of the errors it returns after the parameter list, usually an enum or
an [enum set](enums.md#enum-sets) of several enums; the function may then fail with any of their variants:

```oof
@copy
enum MathErr(DIV_ZERO, Overflow)

u32 div(u32 a, u32 b) !MathErr {
    if b == 0 { oof::DIV_ZERO }
    a / b
}

Config load([]char path) !IoErr | ParseErr { /* ... */ }
```

A function without an error clause cannot return errors. It can still panic. Every call of
a function with an error clause must handle the error at the call site. `T f() !E` is the same signature as
`Result[T, E] f()` ([Results](../types/results.md)). The details are in [Error handling](../errors.md).

The functions `main`, `init`, `drop`, and `clone`, and the functions in an `extern` block, must not have an error
set clause.

## Overloading

Several functions in the same scope can have the same name if their *parameter type lists* differ. The scope is a
module, or one type's set of associated functions and methods. The parameter type list is the sequence of parameter
types. Parameter names, `mut` on parameters, the return type, and the error clause are not part of it.

```oof
u0 print(u32 v)     { /* ... */ }
u0 print([]char s) { /* ... */ }
u0 print(f64 v)     { /* ... */ }
u32 print(u32 v)    { 0 }     // error: `print(u32)` is already declared
```

### Rules

1. Overloads must all have the same visibility, and all must be `unsafe` or none must.
2. Methods and associated functions of one type overload each other only within their kind. A method and an
   associated function of a type with the same name are a compile error.
3. A `use` of an overloaded name imports all public overloads. A module must not both declare a function `f` and
   import a different function named `f` (see [Modules](modules.md#collisions)). Overload sets of different modules
   are never merged.
4. Two functions with the same name and the same parameter type list are always an error, with one exception: a
   function of a trait impl that redefines a provided function of the trait ([Traits](traits.md#override)), which
   must be marked `override`. A constructor `init` with the field types as parameters is an error, because it would
   clash with the field-wise constructor ([Structs](structs.md#user-defined-constructors)).

### Overload resolution

A call to an overloaded name selects the single best viable overload. Each argument's implicit conversion is
ranked, and a candidate wins if it is at least as good for every argument and better for one. The rules are in
[Calls](../expr/calls.md#overload-resolution). If no overload is viable, or none is uniquely best, the call is a
compile error.

```oof
print(5u32)         // print(u32): exact
print(5.0)          // print(f64): an untyped float literal takes its default type f64
print(5)            // print(u32): an integer literal prefers an integer type (since 0.0.16; before: ambiguous)
```

A function name used as a value (to obtain a [function pointer](../types/functions.md)) selects the overload
through the expected function pointer type. Without an expected type, using an overloaded name as a value is a
compile error.

## Discarding results

The value of a call whose return type is not `u0` must be used. An expression statement `f(x);` that discards
such a value is a compile error (and without the `;` it is an [unused value](../expr/index.md#statements) unless it
is the last statement of its block), unless one of the following applies:

- the call is prefixed with `discard` (`discard f(x)`), which evaluates the call and destroys the result
  immediately, or
- the function is marked `@implicit_discardable`; then `f(x);` destroys the result at the end of the statement.

The same rule applies to every expression statement whose type is not `u0`, for example `a + b;`. `discard` does
not handle errors. A call to a fallible function must still be handled: `discard f()!`.

```oof
@implicit_discardable
usize push_back(&mut [u32] v, u32 x) { v.push(x); v.len }

u0 example(&mut [u32] v) {
    push_back(v, 1);       // ok: @implicit_discardable (the `;` discards the result)
    add(1, 2);             // error: unused result of type `u32`; use `discard`
    discard add(1, 2)      // ok
}
```

`@implicit_discardable` is not allowed on functions returning `u0`, nor on constructors `Self init(..)` (*since
0.0.7*): a constructor's whole purpose is the value it returns. The name says what the attribute changes:
every result can be discarded explicitly with `discard`; the attribute only lets `;` discard it implicitly.
(Before 0.0.2 the attribute was called `@discardable`.)

## Unsafe functions

A function marked `unsafe` can only be called in an *unsafe context*. Its type is `unsafe fn R (...)`.
An unsafe context is the operand of an `unsafe` expression, `unsafe e`. The operand is usually a call or a block
(see [Unsafe code and FFI](../unsafe.md)):

```oof
unsafe u8 peek(#u8 p) { unsafe *p }

u8 first([]u8 s) {
    p := s as #u8              // creating a raw pointer is safe
    unsafe peek(p)              // calling peek is not
}

u8 bad(#u8 p) { peek(p) }      // error: call to unsafe function `peek` requires an unsafe context
```

The body of an unsafe function is *not* automatically an unsafe context. Unsafe operations inside it need their
own `unsafe` expression. `unsafe` on a function documents an obligation of the *caller*: the function's safety
conditions, which the compiler cannot check, must hold at each call. Functions declared in an
[`extern`](extern.md) block are implicitly `unsafe`.

Merely having raw pointer parameters or a raw pointer return type does not make a function unsafe.

## `main`

```text
main_decl = "u8" "main" "(" ")" block ;
```

A program has exactly one function `main`. It is declared in the root module, takes no parameters, and returns
`u8`. Its return value is the exit status of the process.

1. `main` must not be `pub`, `unsafe`, or generic, and must not have an error clause. Errors must be handled
   inside `main`, for example with `!!`, which panics.
2. Before `main` runs, the program's global variables are initialized (see [Global variables](globals.md)).
3. When `main` returns, its locals are destroyed, then the main thread's `@tls` variables. Then the process exits
   with the returned status.
4. Command-line arguments and the environment are accessed through the standard library (`std.env`).
5. A library (a root module compiled without an executable) must not declare `main`.

```oof
use std.io

u8 main() {
    Config c = load("app.conf")!!   // a load error panics
    io::println("started")
    0
}
```

## Test functions

*Since 0.0.12 (preview).* A function marked `@test` is a test. It is a function of a module (not of an `impl`
block, a trait or an `extern` block), returns `u0`, has no type parameters and no error clause, and is neither
`pub` nor `unsafe`. A test passes if it returns and fails if it panics. A test may take parameters (*since 0.2.7,
preview*): see [parameterized tests](#parameterized-tests).

```oof
u32 div(u32 a, u32 b) !MathErr { .. }

@test
u0 div_by_zero_fails() {
    u32 r = div(1, 0) catch { 7 }
    if r != 7 { oof::WRONG_RESULT!! }
}
```

Test functions are type-checked with the program, but they belong to it only when it is built for testing:
[`oofc test`](../../../compiler-reference/book/commands.html#oofc-test) (and [`poof test`](../../../poof-reference/book/commands.html)) builds the program with them
and runs each test in a process of its own, so that a panicking test does not stop the others, and reports every
result. No code may call a test or take its address. A module built for testing needs no `main`.

### Parameterized tests

*Since 0.2.7 (preview).* A test with parameters is a property: the test runner chooses its inputs and runs it once
per *case*. The preconditions of the parameters ([conditions](../conditions.md)) are its input space: the runner
tries only inputs they admit.

```oof
u64 fib(u32 n) { .. }               // the n-th Fibonacci number

@test
u0 fib_grows(u32 n: n <= 100000) {
    assume fib(n) <= fib(n + 1)
}
```

- **Inputs.** A parameter is an integer, `u1`, `char` or an enum without payloads. Its precondition may compare it
  with literals and the other parameters, with `+ - * / %`, `&&`, `||` and `!` (the runner evaluates it on the
  inputs alone); anything else is an error at the parameter. A test has at most 16 inputs.
- **Which cases run** is the argument of `@test`:

  | Attribute | Cases |
  |---|---|
  | `@test` | every input if the parameters have at most 1024 combinations; otherwise the boundary values (the bounds, the values next to them, -1, 0 and 1) and then a seeded sample, 1024 in all |
  | `@test(exhaustive)` | every input the preconditions admit (at most 2^20 combinations) |
  | `@test(sample = N, seed = S)` | the boundary values and a sample of the seed `S`, `N` in all (every input if there are at most `N`); without `seed`, the seed of `@test` |

  The cases depend on nothing but the inputs' types, the preconditions and the attribute: every run tries the same
  ones, in the same order.
- **Each case starts afresh.** It runs in a process of its own that initializes the globals, so a case never sees
  what another one changed; its standard output is discarded (the rerun of a failing case shows it).
- **Globals as inputs.** `limit = test::any()` ([`std.test`](../../../stdlib-reference/book/test.html)) makes the
  mutable global `limit` an input like a parameter: the runner chooses its value for every case, restricted by the
  global's type and [condition](../conditions.md). It is written as a statement of the test's body itself, once per
  global; other globals keep their initial values, and a test gives a global a fixed value with a plain assignment.
  `test::any()` anywhere else is an error.
- **`assume` and `ensure`.** `assume c` is checked at run time in every case: a false one fails the case. `ensure c`
  is never checked at run time: the compiler must prove it for every input the preconditions admit (under
  `oofc test` its conditions analysis, including the solver tier, tries). In a test an unproven `ensure` is not a
  compile error but a failure of the test ("not proven"), never a pass.

A failing case is *shrunk*: each input in turn moves towards the lower bound of its range, by bisection between a
passing and a failing value, so that the counterexample sits at the boundary where the property starts to fail. The
runner shows it with the command that reruns exactly that case:

```text
test fib_grows ... FAILED

---- fib_grows ----
counterexample: n = 93 (shrunk from n = 4711)
rerun it: oofc test src/main.oof fib_grows --case n=93
panic: integer overflow
  at src/main.oof:4:15
```

The cases of one test share a time budget (10 s; `--budget` of
[`oofc test`](../../../compiler-reference/book/commands.html#oofc-test)): a sample that runs out of time passes with
the cases that ran (the result says so), while `@test(exhaustive)` fails unless every input ran. A test without
parameters and without `test::any()` runs once, exactly as before.

### Systems under test

*Since 0.2.7 (preview).* `sut = <path>` in `@test(..)` names the *system under test* of a test: a function, a
method, a type or a module, or a list of them. It goes with the other arguments: `@test(sut = stack::push)`,
`@test(sut = [stack::Stack, stack::twice], exhaustive)`, `@test(sample = 100, sut = stack)`.

```oof
// stack.oof
pub struct Stack(pub [u32] items, u32 pushes)

impl Stack {
    pub u0 mut.push(u32 x) { .. }    // counts the pushes in the private field
}

// main.oof
use .stack

@test(sut = stack::Stack)
u0 counts_pushes() {
    mut s := stack::Stack(new [u32], 0)  // the field-wise constructor is private: `pushes` is not `pub`
    s.push(4)
    assume s.pushes == 1             // a private field
}
```

- **Private items.** Inside the test, the private items of the modules of its systems under test are usable as if
  they were public: functions, types, fields and constructors. Nothing else changes: conditions of fields and
  parameters and the invariants of types still hold, and the compiler proves or checks them as everywhere. Tests
  exist only in builds for testing, so the program itself never gains access. Other tests (and a test whose system
  under test lies in another module) see only what is public. The error about a private field, function or
  constructor in a test names the `sut` that makes it visible (`@test(sut = stack::Stack)`).
- **Paths.** A path is written as in the code of the test's module, but it may name a private item. A path that
  names no function, type or module is an error that says what it names instead; `sut` may be given once, as a list
  if there are several.
- **Selection.** `oofc test main.oof --sut stack::push` (and `poof test --sut stack::push`) runs only the tests
  whose systems under test cover the item: the item itself, its type for a method, or its module. In the editor,
  hover on a function lists its tests (`tests: 2 (counts_pushes, pushes_twice)`).
