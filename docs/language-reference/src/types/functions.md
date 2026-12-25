# Function types

A function can be used like a value: stored in a variable, passed to another function, kept in a table. The type
`fn R (A, B)` stands for functions that take an `A` and a `B` and return an `R`:

```oof
use std.io

i32 add(i32 a, i32 b) { a + b }

i32 apply(fn i32 (i32, i32) op, i32 x, i32 y) { op(x, y) }

u8 main() {
    fn i32 (i32, i32) op = add
    io::println(f"{op(2, 3)}")
    io::println(f"{apply(add, 2, 3)} {apply((a, b) => a * b, 2, 3)}")
    0
}
```

```text
5
5 6
```

A value of such a type is a *function pointer*. It comes from the name of a function, or from a
[lambda](../expr/lambdas.md), a function written as an expression. Function pointers are copy types and never null; an
optional one has the type `?fn R (A)`.

- Without a result type, a function type stands for functions that return nothing: `fn (u32)` is `fn u0 (u32)`. If the
  result is a [tuple](tuples.md), it is written in front of the parameters: `fn (u32, u1) (u32)`.
- Functions that can fail have their errors in the type: `fn u32 (char) !ParseErr`. A call through the pointer must
  handle them ([Error handling](../errors.md)). A function can also be used where a type with more errors is expected
  ([Function pointers](../errors.md#function-pointers)).
- A function marked `unsafe` has the type `unsafe fn R (A)`. It can only be called in an
  [`unsafe` context](../unsafe.md#unsafe-contexts).

**Pointers in fields.** `route.handler(req)` calls a method `handler`. To call a function pointer stored in a field,
put the field in parentheses:

```oof
# use std.io
struct Route([]char path, fn u32 (u32) handler)

# u8 main() {
route := Route("/double", (n) => n * 2)
io::println(f"{(route.handler)(21)}")
#     0
# }
```

```text
42
```

**Runtime checks.** For its [memory checks](../hbc/index.md), the compiler wants to know which functions a pointer can
refer to. It follows the function values through the whole program. If it finds a few functions, a call through the
pointer is analysed like a choice between direct calls. If there are many, or if the pointer comes from C code or from
a conversion that reinterprets memory, nothing is known about the called function, and more checks may remain around
the call.

## Capabilities

A function type can demand that a function never waits, never panics or never allocates memory, with `@nowait`,
`@nopanic` and `@noalloc` in front of `fn`:

```oof,error
@nowait
u0 blink(u8 _pin) { }

u0 log(u8 _pin) { }

# u8 main() {
@nowait fn u0 (u8) handler = blink
@nowait fn u0 (u8) other = log         // error: `log` is not declared `@nowait`
#     handler(1)
#     other(1)
#     0
# }
```

Only functions that declare the capability convert to such a type. A function type also converts to one that demands
less. See [Capabilities](../items/capabilities.md#function-types).

## Preconditions

The parameters of a function type can have names and [preconditions](../conditions.md#function-types). A call through
the pointer must then fulfil them:

```oof
# use std.io
u32 divide(u32 a, u32 b: b != 0) { a / b }

# u8 main() {
fn u32 (u32 a, u32 b: b != 0) op = divide
io::println(f"{op(7, 2)}")
#     0
# }
```

```text
3
```

A function whose conditions are weaker than those of the type fits as well, but not one with stronger conditions. The
names of the parameters are not part of the type.
