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

## Helper attributes

A generator often needs data from the user: the short name of a command-line flag, a help text. A library declares
*helper attributes* for this, next to its generator:

```oof
pub attr(field) for Parser arg(?char short, [char] help, ?[char] default)
pub attr(struct) for Parser about([char] text)
```

`attr(targets) for Trait name(params)` declares `@name(..)`, data for the generator of `Trait` (`attr` is no keyword:
only at the start of an item and followed by `(` it starts a declaration). The targets say where it may be written:
`struct`, `enum`, `field` (of a struct), `variant` (of an enum), `fn` (a method of an inherent `impl` of the type)
and `param` (a parameter of such a method). The parameters take constants: integers, `u1`, `char`, `f32`, `f64`,
text `[char]`, optionals `?T` and growable arrays `[T]` of these.

```oof
@impl(Parser)
@about("copies files")
struct Opts(
    @arg(short = 'v', help = "print every file") u1 verbose,
    @arg(help = "where to copy to", default = ".") [char] target,
)
```

A helper attribute is found through the traits the type requests with `@impl(..)`, so the program imports nothing
for it. Rules (each one is a compile error that labels the use and the declaration):

1. The declaration names a trait with a generator; its name is no attribute of the language and is declared once
   per trait; its targets and parameter names are distinct.
2. A use needs `@impl(Trait)` on its type (on the struct or enum itself, or the type of the field, variant or
   method); written anywhere else, the attribute has no meaning.
3. It is written only on the declared targets, at most once per place.
4. Arguments are positional or named (`help = "text"`), the named ones after the positional ones; each parameter
   is given at most once, and only the optional ones (`?T`) may be left out. Each argument is a literal of the
   parameter's type: a number, `true`, `'c'`, `"text"`, `none`, `some(..)` or `[..]`; an optional parameter also
   takes its payload directly (`short = 'v'`).
5. Fields, variants and parameters take only helper attributes, no attributes of the language.

The generator reads the checked values (planned with the execution of generators): `f.attr[arg]` is `none` without
the attribute, else a record of its parameters.
