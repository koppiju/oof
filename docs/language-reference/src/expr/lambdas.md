# Lambdas

A *lambda* is an anonymous function written as an expression. Its value is a function pointer, unless it captures
variables of the enclosing function ([Captures](#captures)).

*Since 0.0.2* lambdas are written with an arrow. (0.0.1 wrote them `fn R (params) { .. }`; that form was only parsed,
never type-checked, and is now a syntax error: `fn` only appears in [function types](../types/functions.md).)

```text
lambda        = "(" [ lambda_param { "," lambda_param } [ "," ] ] ")" "=>" expression
              | identifier "=>" expression ;     // one untyped parameter, since 0.0.22 (preview)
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
  [Function types](../types/functions.md)); a closure has that type too, but can only be used as described in
  [Captures](#captures).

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

**One parameter without parentheses** (*since 0.0.22, preview*, D-2026-12-22h). `x => e` is the lambda `(x) => e`:
one parameter, without a type and without `mut` (several or typed parameters keep the parentheses):

```oof
r := apply(2, x => x * 3)                      // the same as `(x) => x * 3`
squares := for v in xs => apply(v, x => x * x)
```

Where `=>` already has a meaning it is not a lambda: after the pattern or guard of a `match` arm, and after the head
of `if`, `while` and `for` and the clauses of a function, where `=>` starts a [one-expression
body](control-flow.md#bodies-with-one-expression) (`for v in xs => v` collects `v`). Inside brackets these rules
end, so `if f(x => x) => 1` passes a lambda to `f`. A bare lambda is a closure like any other (below):
`each(&xs, x => total += x)` adds to `total`, and `apply(x => twice(y => x + y, 1), 5)` passes an inner lambda that
captures `x`. Chained arrows nest to the right: `x => y => x + y` is `(x) => ((y) => x + y)`, since the body extends as
far as an expression does. Such a curried chain returns the inner closure, which captures `x`, so it is rejected (a
closure cannot be returned); without an expected type its parameters cannot be inferred in the first place.

## Captures

*Since 0.0.14 (preview, D169).* A lambda may use the local variables, parameters and `this` of the enclosing
function. Such a lambda is a *closure*; it *captures* what it uses:

| use in the lambda | capture |
|---|---|
| read, or linked with `&` | by link `&x` |
| written (also a copy value such as a counter), or linked with `&mut` | by mutable link `&mut x` |
| moved (a value of a move type used as a value) | by move |
| read, if `x` is immutable and holds a number, `bool`, `char`, link or function pointer | by copy |

A closure uses the variables themselves, not snapshots: `count += 1` in a closure changes `count`, and a closure
that reads `level` sees the value `level` has when the closure runs. Its body may refer to items as well.
`break` and `continue` cannot refer to loops outside the lambda, and `return` returns from the lambda. A `sync`
variable cannot be captured (pass a link `&sync T` as a parameter instead), and a condition (`ensure`, `assume`, a
loop invariant) in a lambda reads only the lambda's own variables.

```oof
u0 each([]u32 xs, fn u0 (u32) f) {
    for x in xs { f(x) }
}

mut sum := 0u32
limit := 2u32
each(&items, (x) => if x > limit { sum += x })   // captures `&mut sum` and a copy of `limit`
inc := () => sum += 1
inc()
inc()
```

**Captures are taken at each call.** The links (and copies) a closure captures are made anew every time it is
called, and end when the call returns: calling `inc()` is the same as calling a function with `&mut sum`. So a
closure is no obstacle to using its variables between its calls, and hybrid borrow checking treats a call of a closure
exactly like a call that passes those links (see [Links and views](../hbc/links-views.md)). A closure that moves a
value moves it at its call; calling it a second time is a use of a moved value.

**Closures do not escape.** Since a closure links to the variables of the function that writes it, it can only be used
while they exist. A closure can be

- bound to an immutable variable, `f := (..) => ..`, and called through it, `f(..)`;
- passed as an argument to a parameter of function type of a function that does not let it escape: a parameter of
  function type is *non-escaping* if the function only calls it and passes it on to non-escaping parameters (also
  inside closures of its own). This is inferred, not declared: the compiler checks it for every function a closure is
  passed to;
- captured by another closure (which then captures what it captures).

Everything else is an error that labels the closure, what it captures and where it escapes (and the calls that
passed it there): returning it, storing it in a field, an array, a tuple, an optional, a global or a `mut` variable,
linking or assigning a variable that holds it (also in a lambda, which would capture that variable by link), using it
as the value of a block or branch, passing it to a function pointer or to a function without an oof body, using it in
a `thread::spawn` block that does not contain it (write the lambda inside the block, which then captures the
variables itself), and passing a closure that moves a captured value to a function (it might call it twice). A
closure that captures such a closure may call it: the value is then moved at the call of the outer closure.

```oof
fn u32 () make(u32 k) {
    () => k                    // error: a closure cannot be returned: it would outlive the variables it captures
}
```

**No run-time cost.** A closure is never a value at run time: it has no environment object, allocates nothing and
adds no runtime check of its own. A call of a closure is a direct call of a function made of the lambda, with the
captures passed after its arguments. A function a closure is passed to is compiled once more for that closure (an
*instance*, named like `each[main::lambda#1]` in the [report](../hbc/report.md)): the closure's captures are extra
parameters of the instance, and the instance calls the lambda's function directly. All calls passing the same
closure share the instance, also recursive ones. A recursive function that wraps its function parameter in a new
closure at every call would need an instance per level; nesting closures more than 8 deep is an error, and so is a
program that would need more than 512 instances. A closure takes the values of the closures it uses at every call
too, so a closure may take at most 256 captured values, those of the closures it uses included: closures that each
call several closures, which each call several others, multiply them with every level. A function whose calls all
pass closures is only compiled as its instances.

Lambdas without captures are unchanged: a lambda that uses nothing of the enclosing function is equivalent to a
private function item declared at module level with a compiler-chosen name, its value is a function pointer and it can
be stored, returned and passed anywhere. Data that such a callback needs is passed to it explicitly.

*Since 0.0.9-preview (D228)*, a lambda can fail: where a function type `fn T (..) !E` is expected, it fails with `E`
(`!` and `oof` inside it as in a function declared `!E`); without an expected function type, its error type is
inferred: the union of the enum sets and enums without payloads it forwards and raises, or the one other error type
they all are. *Since 0.0.20 (preview)*, it is the [error union](../errors.md#error-unions) of everything it forwards
and raises (before, several different types other than enums were an error that asked for an expected type). Where
the expected function type cannot fail, errors inside the lambda must be handled there (`catch`, `!!`).

```oof
checked := (char c) => {                // fn u32 (char) !ParseErr | RangeErr
    v := digit(c)!                      // ParseErr
    if v > 5 { oof RangeErr::TooBig }
    v
}
```

Before 0.0.14 a lambda could not capture anything (using a variable of the enclosing function was an error).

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
