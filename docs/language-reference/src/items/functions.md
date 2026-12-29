# Functions

A function has a return type, a name, parameters and a body:

```oof
use std.io

f64 mean([]f64 xs) {
    mut sum := 0.0
    for x in xs { sum += x }
    sum / (xs.len as f64)                        // the last expression is the result
}

u8 main() {
    io::println(f"{mean([1.0, 2.0, 6.0])}")
    0
}
```

```text
3
```

```ebnf
function_decl = [ "unsafe" ] type identifier [ generic_params ]
                "(" [ params ] ")" [ error_clause ] body ;
body          = block | "=>" expression ;
params        = param { "," param } [ "," ] ;
param         = [ "mut" ] type identifier [ ":" condition ] [ "=" expression ] ;
error_clause  = "!" type ;
```

Methods are functions of a type; they are described under [Traits and implementations](traits.md#impl-blocks). Functions
with type parameters are described under [Generics](../types/generics.md).

## Bodies with one expression

If the body is one expression, it can be written after `=>` instead of in braces. This is only a shorter notation:

```oof
@copy
struct Point(u32 x, u32 y)

impl Point {
    pub u32 .sum() => this.x + this.y
}

pub u32 square(u32 x) => x * x
```

`if` and loops have [the same short form](../expr/control-flow.md#bodies-with-one-expression).

## Parameters

Arguments are passed by value: the parameter is a new variable of the function. Values of copy types are copied, all
others are moved into the function ([Transfers](../ownership/copy-move.md#transfers)). To let a function work on the
caller's value, pass a link:

```oof
use std.io

u32 countdown(mut u32 n) {             // `mut`: the function may change its own copy
    mut steps := 0u32
    while n > 0 { n /= 2; steps += 1 }
    steps
}

u0 consume([u8] data) { discard data }      // `data` is moved in, and destroyed here

u0 fill([]mut u8 data, u8 value) {            // a slice: works on the caller's array
    for i in 0..data.len { data[i] = value }
}

u8 main() {
    n := 5u32
    mut buffer := [0u8, 0, 0]
    fill(&mut buffer, 7)
    io::println(f"{countdown(n)} {n} {buffer}")
    consume(new [1u8, 2])
    0
}
```

```text
3 5 [7, 7, 7]
```

- A parameter cannot be reassigned or changed, unless it is declared `mut`. This concerns only the function itself, not
  its callers.
- The function destroys the values that were moved into it, unless it moves them on.
- The names of the parameters are different, and no parameter has the type `u0`.
- A call may name its arguments, as in `fill(data: &mut buffer, value: 7)`. See
  [Calls](../expr/calls.md#arguments).

## Default values

A parameter can have a default value, written after `=`. A call may then leave the argument out:

```oof
use std.io

u0 rule(u32 width = 20, char c = '-') {
    for _ in 0..width { io::print(c) }
    io::println("")
}

u8 main() {
    rule()
    rule(5)
    rule(c: '=')             // leaves out `width`
    0
}
```

```text
--------------------
-----
====================
```

1. A call that leaves an argument out computes the default value at that moment, as if the expression stood in the
   call. Two calls get two values, so a default value like `new [1, 2]` is never shared between calls.
2. The names in a default value are those that are visible where the function is declared. They may be private to its
   module, even if the call is in another module.
3. A default value cannot use `this` or the other parameters. If it depends on them, make the parameter optional and choose
   the value in the body:

   ```oof,error
   u32 area(u32 width, u32 height = width) { width * height }       // error: uses `width`

   u32 area_of(u32 width, ?u32 height = none) {                     // fine
       h := height else width
       width * h
   }
   ```

4. The default value converts to the type of the parameter like an argument: `?u32 height = 5` is fine.
5. Parameters with and without default values may be mixed. An argument that follows one that is left out is given by
   name.
6. If the parameter has a [precondition](#preconditions), the default value comes after it: `u32 n: n > 0 = 1`. It is
   checked at the call like a written argument. A constant that does not satisfy the condition is an error at the
   declaration.
7. A default value cannot leave the function that calls: `return` and the error operator `!` are errors in it.
8. A default value cannot call its own function in a way that leaves the same argument out, since it would never end.
9. Default values belong to the function, not to its type. A call through a function pointer or a lambda gives all
   arguments, and so does a call in a [condition](../conditions.md).

The fields of [structs](structs.md#default-values) and [enum variants](enums.md#construction) can have default values,
too. The default values of a trait function are [declared in the trait](traits.md#default-values).

## Preconditions

A parameter can carry a condition, written after its name. Every caller must make sure that it holds, and the function
can rely on it:

```oof
use std.io

// no bounds check: `i < xs.len` is known
u32 at([]u32 xs, usize i: i < xs.len) { xs[i] }

u8 main() {
    [u32] xs = [4, 5, 6]
    io::println(f"{at(xs, 2)}")
    0
}
```

```text
6
```

The compiler proves the condition at each call. A call where it certainly does not hold is an error. If it can neither
be proven nor refuted, the program checks it at that call, and the [report](../hbc/report.md) lists the check. The
condition may use all parameters of the function, `this`, and globals. The details are in
[Conditions](../conditions.md#preconditions).

## Return values

- The return type `u0` means that the function returns nothing.
- If the body ends with an expression without `;`, this is the result. `return e` returns earlier.
- Every path must end in a result, a `return`, or something that never goes on, such as a panic or an endless `loop`
  ([Diverging expressions](../expr/index.md#diverging-expressions)).
- Several values are returned as a [tuple](../types/tuples.md).

```oof,error
i32 sign(i32 x) {
    if x < 0 { return -1 }
    if x > 0 { 1 } else { 0 }
}

pub (u32, u32) divide(u32 a, u32 b) { (a / b, a % b) }       // q, r := divide(7, 2)

// error: no result if `x` is not positive
pub u32 broken(i32 x) { if sign(x) > 0 { return 1 } }
```

A function cannot return a link to one of its own variables, because they end with the function. This is always a
compile error:

```oof,error
@copy
struct Point(i32 x, i32 y)

pub &Point origin() {
    p := Point(0, 0)
    &p                               // error: `p` is destroyed when `origin` returns
}
```

Return the value itself instead, let the caller pass in a `&mut Point`, or put the value on the heap with `new`. See
[Lifetime protection](../hbc/lifetime.md).

## Error clause

A function that can fail names the type of its errors after the parameters:

```oof
use std.io

enum MathErr(DivisionByZero)

u32 div(u32 a, u32 b) !MathErr {
    if b == 0 { oof::DivisionByZero }            // fails
    a / b
}

u8 main() {
    io::println(f"{div(7, 2) catch 0} {div(7, 0) catch 0}")
    0
}
```

```text
3 0
```

Every call must handle the error. [Error handling](../errors.md) describes how. `main`, destructors, `clone` and
`extern` functions cannot have an error clause.

## Overloading

Several functions may have the same name if their parameter types differ. The arguments decide which one is called:

```oof
use std.io

u0 show(u32 v)     { io::println(f"a number: {v}") }
u0 show([]char s)  { io::println(f"a text: {s}") }

u8 main() {
    show(5)
    show("five")
    0
}
```

```text
a number: 5
a text: five
```

1. Only the parameter types count. Two functions that differ just in the names of the parameters, `mut`, the return
   type or the error clause are an error.
2. All functions of the same name are `pub` or none is, and all are `unsafe` or none is.
3. The functions of a type are overloaded in the same way, but a method and an associated function cannot have the same
   name.
4. Importing a name imports all its public overloads. A module cannot add overloads of its own to an imported name
   ([Collisions](modules.md#collisions)).

### Overload resolution

If several functions fit, the one whose arguments need the least conversion is called. If no function is better than all
the others, the call is an error. The exact rules are described under
[Calls](../expr/calls.md#overload-resolution).

If an overloaded function is used as a value, the expected [function type](../types/functions.md) selects it:
`fn u0 (u32) f = show`.

## Discarding results

Ignoring a result is usually a mistake, so it must be said explicitly:

```oof,error
use std.io

u32 count() { 3 }

@implicit_discardable
usize add(&mut [u32] v, u32 x) { v.push(x); v.len }

u8 main() {
    mut v := new [u32]
    count();                                // error: the result is not used
    discard count()                         // fine
    add(&mut v, 1)                          // fine: `add` is `@implicit_discardable`
    io::println(f"{v.len}")
    0
}
```

- `discard e` evaluates `e` and destroys the result.
- A function marked `@implicit_discardable` may be called where no value is needed: as a statement, or at the end of a block
  without a value. Its result is destroyed, also after its error is handled: `f()!`. The attribute is for functions whose result is only an extra. It is not possible on
  constructors.
- `discard` does not handle errors: write `discard f()!`.

## Unsafe functions

A function marked `unsafe` relies on something that the compiler cannot check, such as a pointer that must be valid.
Its callers take over the responsibility, and say so with `unsafe`:

```oof,error
unsafe u8 peek(#u8 p) { unsafe *p }

pub u8 first([]u8 s: s.len > 0) {
    unsafe peek(s as #u8)                        // fine: `s` has a first element
}

pub u8 careless(#u8 p) { peek(p) }      // error: `peek` must be called with `unsafe`
```

In the body of an unsafe function, unsafe operations need their own `unsafe` as well. Functions in an
[`extern`](extern.md) block are always unsafe. See [Unsafe code and FFI](../unsafe.md).

## `main`

The program starts in the function `main` of the root module. It takes no parameters and returns the exit status of the
process, a `u8`:

```oof
use std.io

u8 main() {
    io::println("started")
    0
}
```

```text
started
```

1. `main` is not `pub`, `unsafe` or generic. It has no error clause, so it handles all errors itself; `!!` ends the
   program with a panic.
2. The [global variables](globals.md#program-initialization-and-end) are initialized before `main` starts and destroyed
   after it returns.
3. The arguments of the command line are found in `std.process`.
4. A library has no `main`.

## Test functions

A function marked `@test` is a test. It passes if it returns, and fails if it panics or ends the program:

```oof,test
u32 square(u32 x) => x * x

@test
u0 squares_small_numbers() {
    assume square(3) == 9
    assume square(0) == 0
}
```

```text
test squares_small_numbers ... ok
```

[`assume c`](../hbc/assume.md) is checked when the test runs, and panics if `c` is false.
[`oofc test`](../../../compiler-reference/book/commands.html#oofc-test) and
[`poof test`](../../../poof-reference/book/commands.html) build the program with its tests and run each test in a process
of its own. In an ordinary build, tests are checked for errors but are not part of the program.

A test is a function of a module, returns `u0`, and is not `pub`, `unsafe` or generic. It has no error clause. No other
code can call it. A module with tests needs no `main`.

### Parameterized tests

A test with parameters states something that holds for *all* inputs. `oofc test` chooses the inputs and runs the test
once for each of them. Such a run is called a *case*. The [preconditions](#preconditions) of the parameters say which
inputs are allowed:

```oof,test
u64 fib(u32 n) {                                 // the n-th Fibonacci number
    mut a := 0u64
    mut b := 1u64
    for _ in 0..n {
        next := a + b
        a = b
        b = next
    }
    a
}

@test
u0 fib_grows(u32 n: n <= 90) {
    assume fib(n) <= fib(n + 1)
}
```

With `n <= 100000`, the test fails. The runner then looks for a smaller input that fails as well, and shows how to run
exactly this case again:

```console
test fib_grows ... FAILED

---- fib_grows ----
counterexample: n = 92
rerun it: oofc test main.oof fib_grows --case n=92
panic: integer overflow
  at main.oof:5:17
```

- **Inputs.** A parameter is an integer, a `u1`, a `char` or an enum without payloads. Preconditions compare parameters
  and numbers, with `+ - * / %`, `&&`, `||` and `!`. There are at most 16 parameters.
- **Which cases run** depends on the attribute:

  | Attribute | Cases |
  |---|---|
  | `@test` | all inputs if there are at most 1024; otherwise 1024 of them |
  | `@test(exhaustive)` | all inputs, at most 1,048,576 |
  | `@test(sample = N, seed = S)` | `N` cases, with a sample chosen by the number `S`, which may be left out |

  A sample begins with the smallest and largest values, their neighbours, -1, 0 and 1. The rest is chosen at random, but
  is the same in every run.
- **Each case starts fresh**, in a process of its own with newly initialized globals. What it prints is shown only for a
  failing case that is run again.
- **Time.** The cases of a test have 10 seconds together (option `--budget`). A sample that takes longer passes with the
  cases that ran, and the output says so. An exhaustive test that takes longer fails.
- **`assume` and `ensure`.** `assume c` is checked in every case. [`ensure c`](../conditions.md#loop-invariants-and-ensure)
  is not run at all: the compiler must prove it for all inputs, and the test fails if it cannot.

A global variable can be an input too. `limit = test::any()` lets the runner choose the value of `limit`:

```oof,test
use std.test

@tls mut u32 limit = 5

u32 clamp(u32 x) => if x > limit { limit } else { x }

@test
u0 clamps(u32 x) {
    limit = test::any()
    y := clamp(x)
    assume y <= limit
}
```

This is written as a statement of the test itself, once for each global. See
[`std.test`](../../../stdlib-reference/book/test.html).

### Systems under test

Usually a test sees only what is public in other modules. `sut` ("system under test") names what the test is about, and
gives it access to the private parts of that module.

The file `stack.oof`:

```oof,file=stack.oof
pub struct Stack([u32] items, u32 pushes)

impl Stack {
    pub Self init() { Self(new [u32], 0) }
    pub u0 mut.push(u32 x) { this.items.push(x); this.pushes += 1 }
}
```

The file `main.oof`:

```oof,test
use .stack

@test(sut = stack::Stack)
u0 counts_pushes() {
    mut s := stack::Stack()
    s.push(4)
    assume s.pushes == 1                         // `pushes` is private
}
```

- `sut` names a function, a method, a type or a module, or a list of them in brackets. It can be combined with the other
  arguments: `@test(sut = [stack::Stack], sample = 100)`.
- The test may use everything that is private in the modules of these items. The conditions of fields and parameters
  still hold.
- `oofc test main.oof --sut stack::Stack` runs only the tests whose `sut` covers this item.
