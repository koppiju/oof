# Annotations in libraries

*Preview (0.0.18, D239): generators run at compile time and their code joins the program. The compiler's own
`@impl(Fmt, Eq, Clone, Hash)` are not generators yet.*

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
its runtime checks appear in the report, located at the `@impl(..)` that requested it ([Expansion](#expansion)).

## Templates

A generator returns the code of the impl as a `std.meta::Code` value, usually written as a *template*:

```oof
use std.meta::{Code, Struct}
use std.meta

@implements(Count)
Code derive_count(&Struct s) {
    n := meta::int(s.fields.len as i64)
    code {
        impl Count for $(s.ty.copy()) {
            u32 count() => $n
        }
    }
}
```

`code { .. }` is an expression of type `Code`; its content is oof code with *holes*: `$(e)` splices the `Code` value
`e` in at its place, `$name` is short for `$(name)`. (`code` is no keyword: it starts a template only directly before
`{` on the same line, and not in the head of an `if`, a loop or a `match`, where `code {` is the name `code` before
the body.)

1. The content is checked when the library is compiled: it must be items (impls, functions), members of an impl or
   the statements of a block. A hole on a line of its own stands for any number of these; any other hole stands for
   a name, a type or an expression. A syntax error is reported at its place in the template.
2. Each hole is an expression of type `Code`; it takes the value it splices in (`c.copy()` splices a copy).
   Besides templates, `meta::ident`, `meta::text`, `meta::int` and `Code::empty()` make code of a name, a string
   literal or a number, or no code. A hole cannot stand inside a string or f-string literal: splice the text as a
   literal of its own (`$(meta::text(&s.name))`).
3. The value is the content with the holes' code spliced in: `std.meta::splice(parts, holes)`, which the compiler
   writes for the template, joins the text between the holes and the holes' code.
4. *Hygiene:* names in a template resolve in the module of the generator, not where the code is generated, so a
   template may call the library's private helpers. The user's names enter only through the description (`s.ty`,
   `f.name`, `meta::source(..)`), and those resolve where the user wrote them.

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

The generator reads the values: `f.attr[arg]` on the description of a struct, enum, field or variant is `none` without
the attribute, else the *record* of its arguments, a struct `arg` with one field per parameter that the declaration
declares too (`a.help`, `a.short`):

```oof
@implements(Parser)
Code derive_parser(&Struct s) {
    for f in &s.fields {
        a := f.attr[arg] else { return meta::error(f.span, "every field of a parser needs `@arg(..)`") }
        ..
    }
    ..
}
```

The record's name is a name of the library like any other, so a local variable cannot take it (`arg := ..` is an
error next to `attr(..) for Parser arg(..)`). `meta::error(span, message)` as the generator's result reports an error
in the user's code: at `span` (of the type, a field or a variant), labelling the `@impl(..)`, and nothing is generated.

## Expansion

The compiler runs every generator once per `@impl(Trait)` that requests it, after compile-time evaluation and before
type checking:

1. It describes the requesting type as the user wrote it (`std.meta::Struct` or `Enum`: name, type with parameters,
   fields or variants with their types, the helper attributes with their arguments) and calls the generator on the
   [compile-time interpreter](globals.md#compile-time-evaluation). The generator runs sandboxed: no input or output
   (also no `print`), no `extern` functions, `unsafe` code, threads or shared storage; at most 10 million steps and
   256 MiB. A panic, the step limit or an attempt at input or output is an error at the `@impl(..)` that says why.
2. The code it returns is added to the module of the requesting type. Its names resolve as the hygiene rule says;
   then it is type-checked, checked for memory safety and reported like the user's code. An error in it, or a
   runtime check of the report, is shown at the `@impl(..)` with the generated line as a note.
3. Generators do not see each other's output and run once, so a generator's code can request only the compiler's
   own `@impl(..)`.

In the editor, hovering over the trait in `@impl(Trait)` shows the generated code (the *expansion view*).

A complete library is in the compiler's repository, `compiler/examples/args`: a command-line parser whose
`@impl(Parser)` reads `@arg(short = 'v', help = "..", default = "1")` on each field and generates `parse_args` and
`help()`; its generated code needs no runtime checks.
