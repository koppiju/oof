# Lambdas

A lambda is a function without a name, written where it is needed. Typically, it is passed to another function that
calls it:

```oof
use std.io

u32 count_if([]u32 numbers, fn u1 (u32) test) {
    mut n := 0u32
    for x in numbers { if test(x) { n += 1 } }
    n
}

u8 main() {
    numbers := [3u32, 8, 12, 5]
    limit := 4u32
    io::println(f"{count_if(numbers, x => x > 10)}")
    io::println(f"{count_if(numbers, x => x > limit)}")  // uses a variable of `main`
    0
}
```

```text
1
3
```

```ebnf
lambda        = "(" [ lambda_param { "," lambda_param } [ "," ] ] ")" "=>" expression
              | identifier "=>" expression ;
lambda_param  = [ "mut" ] [ type ] identifier ;
```

## Writing lambdas

```oof
# use std.io
u32 apply(u32 x, fn u32 (u32) f) { f(x) }

# u8 main() {
fn u32 (u32, u32) add = (a, b) => a + b        // the types come from the declaration
multiply := (u32 a, u32 b) => a * b  // here nothing is expected, so they are written
hello := () => io::println("hello")
sign := (i64 x) => {                             // a block as the body
    if x < 0 { return -1 }                       // returns from the lambda
    if x == 0 { return 0 }
    1
}
hello()
io::println(f"{add(2, 3)} {multiply(2, 3)} {sign(-7)} {apply(2, x => x * 3)}")
#     0
# }
```

```text
hello
5 6 -1 6
```

- **Parameter types** can be left out where a [function type](../types/functions.md) is expected. A single parameter
  without a type needs no parentheses.
- **The result type** is never written. It is the expected one, or that of the body.
- **The body** goes as far to the right as possible: `f(a => a + 1, 2)` passes two arguments, a lambda and `2`.
- **In a call of a generic function**, the parameter types come from the value the method is called on and from the
  other arguments, also from those after the lambda. The body then determines the type parameters in the result, such as
  `K` in `min[K: Ord](fn K (&T) key)`: `words.min(w => w.len)`. If a type stays open, the error shows how to write it.
- **After a pattern** or the head of an `if`, `while` or `for`, `=>` has [another
  meaning](control-flow.md#bodies-with-one-expression). Inside of parentheses or brackets it always starts the body of
  a lambda.
- A lambda cannot be `unsafe` or generic.

## Captures

A lambda may use the variables of the function around it. It is then called a *closure*, and it *captures* these
variables. A closure works with the variables themselves, not with copies made when it was written:

```oof
use std.io

u0 each([]u32 numbers, fn u0 (u32) f) {
    for x in numbers { f(x) }
}

u8 main() {
    mut sum := 0u32
    each([1, 2, 3], x => sum += x)       // changes `sum`
    io::println(f"{sum}")

    double := () => sum *= 2
    double()
    sum += 1                             // `sum` can be used between the calls
    double()
    io::println(f"{sum}")
    0
}
```

```text
6
26
```

What a closure does with a variable decides how it captures it:

| Use in the closure | Captured |
|---|---|
| reading | through a link `&x` |
| changing | through a link `&mut x`; `x` must be `mut` |
| changing something behind a link that is stored in `x`, or copying a `&mut` link out of `x` | through a link `&mut x`; `x` need not be `mut` |
| moving a value of a move type | by moving it, when the closure is called |

The links are made at each call and end with it. So a call of the closure `double()` is checked like a call
`double(&mut sum)` of an ordinary function. A closure that moves a value away can only be called once. It cannot be
passed to a function.

A closure cannot use `break` or `continue` for a loop outside of it, and it cannot capture a
[`sync` variable](../concurrency.md#shared-variables); give it a link as a parameter instead.

**Closures cannot outlive the function.** Since they use its variables, they can only be used while these exist. A
closure can be

- stored in a variable that is not `mut`, and called through it,
- passed to a function that only calls it, or passes it on to such a function; the compiler checks this,
- used in another closure.

Everything else is an error, such as returning a closure or storing it in a field, an array or an optional:

```oof,error
fn u32 () make(u32 k) {
    () => k          // error: `k` does not exist any more when the closure is called
}

u8 main() { make(1)() as u8 }
```

A lambda that captures nothing is an ordinary function. It can be stored and returned without restrictions.

**Cost.** A closure needs no memory and no runtime checks of its own. For every closure that is passed to a function,
the compiler makes a copy of that function that calls the closure directly, as it does for [type
arguments](../types/generics.md#monomorphization). In the [instrumentation report](../hbc/report.md), such a copy has
a name like `each[main::lambda#1]`. There are limits for unusual programs: at most 8 closures nested in each other,
512 copies, and 256 captured values in one closure.

## Lambdas that fail

A lambda can give errors to its caller, with `!` and `oof` as in any function. If nothing else is expected, its error
type is inferred from the errors in its body:

```oof
use std.io

enum ParseErr(BadDigit)
enum RangeErr(TooBig)

u32 digit(char c) !ParseErr {
    if c < '0' || c > '9' { oof::BadDigit }
    (c as u8 - '0' as u8) as u32
}

u8 main() {
    small := (char c) => {             // fails with `ParseErr | RangeErr`
        v := digit(c)!
        if v > 5 { oof RangeErr::TooBig }
        v
    }
    for c in "3x9" {
        n := small(c) catch e { io::println(f"{e}"); 0 }
        io::println(f"{n}")
    }
    0
}
```

```text
3
BadDigit
0
TooBig
0
```

If the expected function type has no errors, the lambda must handle them itself.

## Functions as values

Instead of a lambda, the name of a function can be used wherever a function type is expected: `apply(2, square)`, and
also an associated function `Counter::finish` or an instance of a generic function such as `larger[u32]`. For a
method, write a lambda: `(&Counter c) => c.get()`. See [Function types](../types/functions.md).
