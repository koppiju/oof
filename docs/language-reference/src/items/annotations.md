# Annotations in libraries

*Preview (0.0.18, D239): the declarations below are parsed and checked; running generators needs compile-time
evaluation and is planned, so a request does not produce an impl yet.*

`@impl(Clone, Fmt, Eq, Hash, Ord)` lets the compiler implement a trait field by field
([compiler-implemented traits](traits.md#compiler-implemented-traits)). A library can do the same for a trait of its
own: it declares a *generator*, a function that receives the description of a struct or enum and returns the code of
the impl. A program asks for it with the same `@impl(Trait)`.

## Generators

A free function declared `@implements(Trait)` is the generator of `Trait`:

```oof
use std.meta::{Code, Struct}

pub trait Parser { Self parse_args([][]char args) !ArgErr }

@implements(Parser)
Code derive_parser(&Struct s) { .. }
```

```oof
use clap::Parser

@impl(Parser)
struct Opts(u1 verbose, [char] output)
```

Rules (each one is a compile error with the locations involved and a hint):

1. The generator is a free function, not a method, trait member or extern function, and has no type parameters.
2. It takes one parameter, a link to the description of a struct (`&std.meta::Struct`), of an enum (`&Enum`) or of
   either (`&Item`), and returns `std.meta::Code` (no error type).
3. A trait has at most one generator, and the compiler-implemented traits (`Copy`, `Clone`, `Fmt`, `Eq`, `Hash`,
   `Ord`) have none.
4. `@impl(Trait)` names a trait the compiler implements or one with a generator; a generator that takes `&Struct`
   cannot serve an enum and vice versa.
5. `@implements(unsafe Trait)` declares that the generated code may contain `unsafe` code; the instrumentation report
   attributes such code to the annotation that produced it. Without `unsafe`, generated code must be safe.

Generated code is checked like written code: it goes through the type checker and the memory-safety analysis, and
its runtime checks appear in the report. A generator runs sandboxed (no input or output, threads, clock or random
numbers) with a step limit.
