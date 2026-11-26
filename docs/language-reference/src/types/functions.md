# Function types

`fn R (A1, ..., An)` is the type of pointers to functions taking parameters of types `A1 … An` and returning `R`.
The return type may be omitted and defaults to `u0`: `fn ()`.

Function pointers are copy types. They are obtained by naming a function or writing a [lambda](../expr/lambdas.md):

```oof
i32 add(i32 a, i32 b) { a + b }

fn i32 (i32, i32) op = add
r := op(2, 3)
fn i32 (i32, i32) sub = (a, b) => a - b     // a lambda (since 0.0.2)
```

`fn` only appears in function types; expressions never start with `fn` (lambdas are written `(params) => body`).

A function that can fail has its error set in its type: `fn R (A) !E`; calling it through a pointer is subject to
the usual [error handling](../errors.md) rules. A function marked `unsafe` has the type `unsafe fn R (...)`; calling
through such a pointer requires an `unsafe` context. Calls through function pointers are calls to *unknown callees*
for the purpose of hybrid borrow checking: the compiler cannot use the callee's summary, which may cause runtime
checks to remain around the call (see [The instrumentation report](../hbc/report.md)).
