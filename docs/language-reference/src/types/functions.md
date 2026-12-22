# Function types

`fn R (A1, ..., An)` is the type of pointers to functions taking parameters of types `A1 … An` and returning `R`.
The return type may be omitted and defaults to `u0`: `fn ()`. A [tuple](tuples.md) return type is written before
the parameters, `fn (u32, u1) (u32)` (*since 0.0.9*): parentheses right after `fn` are the return type only if
parameters in parentheses follow them.

Function pointers are copy types. They are obtained by naming a function or writing a [lambda](../expr/lambdas.md):

```oof
i32 add(i32 a, i32 b) { a + b }

fn i32 (i32, i32) op = add
r := op(2, 3)
fn i32 (i32, i32) sub = (a, b) => a - b     // a lambda (since 0.0.2)
```

`fn` only appears in function types; expressions never start with `fn` (lambdas are written `(params) => body`).

A function pointer stored in a field is called through the field's value: `(route.handler)(req)`. `route.handler(req)`
is a method call; if the type has no method `handler` but a field of that name holding a function pointer, the
error names the field and proposes the parentheses (*since 0.0.12, preview*).

A function that can fail has its error type in its type: `fn R (A) !E`; calling it through a pointer is subject to
the usual [error handling](../errors.md) rules. A function marked `unsafe` has the type `unsafe fn R (...)`; calling
through such a pointer requires an `unsafe` context.

A function pointer carries no captures (a [closure](../expr/lambdas.md#captures) is never a pointer: its calls are
direct calls) and the compiler sees the whole program, so it computes for every call through a pointer
the functions whose address can reach the place the pointer is read from (its *targets*). Where they are known
and few, hybrid borrow checking treats the call as a choice between direct calls of the targets, and their
summaries apply. A variable, parameter or field whose address is taken (`&mut hook`, `&route.before`) can be
written through the link: its targets are the functions stored into it directly together with those stored into
any place of its type that is written through links, in arrays or on the heap. A call whose pointer no function
reaches cannot run at all (*since 0.0.16, preview*): the field it reads is never built with a function and its
address is never taken, or the function with the pointer parameter is never called. Such a call calls nothing,
and no function counts as called through a pointer on its account. Other calls through function
pointers are calls to *unknown callees*: the compiler cannot use a summary, which may cause runtime checks to
remain around the call (see [The instrumentation report](../hbc/report.md)). That is the case if the targets are
many, if the type of the pointer occurs in the signature of an `extern` function or in a conversion that
reinterprets memory, and if one of the targets was converted to the type of the pointer from a type with another
error set.

## Capabilities

*Since 0.0.13 (preview), D170.* A function type may carry the capabilities `@nowait`, `@nopanic` and `@noalloc` as
qualifiers before `fn`: `@nowait fn u0 (u8)`. A function converts to such a type only if it declares the
capabilities, and a function type converts to one with fewer capabilities, never to one with more. A function that
declares a capability calls through a pointer only if the pointer's type has it too. See
[Capabilities](../items/capabilities.md#function-types).

## Preconditions

*Since 0.0.8* (D86). The parameters of a function type may be named and carry
[preconditions](../conditions.md#function-types): `fn u32 (u32 a, u32 b: b != 0)`. A call through such a pointer must
establish the conditions. The names only name the conditions: they are not part of the type. A function (or
lambda) without a precondition converts to a type with one, never the reverse; in general a function converts if
every conjunct of its conditions is one of the target type's.

