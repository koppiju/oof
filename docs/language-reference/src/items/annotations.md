# Annotations in libraries

`@impl(Clone, Fmt)` makes the compiler write an implementation, field by field
([Compiler-implemented traits](traits.md#compiler-implemented-traits)). A library can offer the same for its own traits:
it contains a *generator*, a function that receives the description of a type and returns the code of the
implementation. The compiler runs it while it compiles the program.

As an example, take a library that describes the settings of a program. The file `help.oof`:

```oof,file=help.oof
use std.meta::{ Code, Struct }
use std.meta

pub trait Help {
    [char] help()
}

// declares the attribute `@about("..")` for fields
pub attr(field) for Help about([char] text)

@implements(Help)
Code derive_help(&Struct s) {                    // the generator of `Help`
    mut [char] all = s.name.copy()
    for f in &s.fields {
        a := f.attr[about] else { return meta::error(f.span, "write `@about(..)`") }
        all.append(f"\n  {f.name.plain()}: {a.text}")
    }
    code {
        impl Help for $(s.ty.copy()) {
            [char] help() { $(meta::text(&all)).copy() }
        }
    }
}
```

The file `main.oof`:

```oof
use std.io
use src.help::Help

@impl(Help)
pub struct Settings(
    @about("how many worker threads to start") u32 workers,
    @about("where to write the log") [char] log,
)

u8 main() {
    io::println(Settings::help())
    0
}
```

```text
Settings
  workers: how many worker threads to start
  log: where to write the log
```

Whoever uses the library needs to know only the trait and its attributes. The rest of this page is for authors of
libraries.

## Generators

A function with the attribute `@implements(Trait)` is the generator of `Trait`.

1. It is a function of a module without type parameters.
2. Its first parameter is a link to the description of a struct (`&Struct`), of an enum (`&Enum`), or of either
   (`&Item`). Further parameters are its [settings](#settings). It returns a `Code` and has no error clause. These types are declared in
   [`std.meta`](../../../stdlib-reference/book/meta.html).
3. A trait has at most one generator. `Copy`, `Clone`, `Fmt`, `Eq`, `Ord` and `Hash` cannot have one, because the
   compiler implements them itself.
4. A generator that takes `&Struct` cannot be used for an enum, and the other way round.
5. The generated code must be safe, unless the generator is marked `@implements(unsafe Trait)`. Without this mark, `unsafe`
   in the code of the generator is an error at its declaration. `unsafe` that the user wrote as
   code does not count: in a default value, a condition or a type of the declaration. The text of an attribute is data. If the
   generator makes it code with `meta::source`, `unsafe` in it needs the mark as well. The [report](../hbc/report.md) then names the `@impl` that each piece of unsafe code comes from.

## Templates

The code to return is written as a *template*: `code { .. }` is an expression of the type `Code`. Its content is oof
code with *holes*. The hole `$(e)` is replaced by the code that `e` evaluates to, and `$name` is short for `$(name)`:

```oof
use std.meta::{ Code, Struct }
use std.meta

pub trait FieldCount { u32 field_count() }

@implements(FieldCount)
Code derive_field_count(&Struct s) {
    n := meta::int(s.fields.len as i64)
    code {
        impl FieldCount for $(s.ty.copy()) {
            u32 field_count() => $n
        }
    }
}
```

1. A template contains items, functions of an `impl` block, statements, or elements of a list with a `,` after each: the
   arms of a `match`, fields, parameters or arguments. A hole on a line of its own stands for any number of these. Every
   other hole stands for a name, a type or an expression.
2. The syntax of a template is checked when the library is compiled.
3. A hole uses up its `Code` value. If the value is needed again, splice in a copy: `$(c.copy())`.
4. These functions make small pieces of code:

   | Function | Code |
   |---|---|
   | `meta::ident(name)` | a name |
   | `meta::text(s)` | a string literal |
   | `meta::int(n)` | a number |
   | `meta::source(s)` | code that the user wrote as a text, for example in a helper attribute |
   | `Code::empty()` | nothing |

5. Holes do not work inside string literals and f-strings. Put the whole text in with `meta::text`.
6. The names in a template are looked up in the module of the generator, so a template can use private functions of the
   library. The names in the description of the type, and in the code that `meta::source` adds, are looked up where the
   user wrote them. This code sees only what the user sees: it cannot call private functions of the library, or read,
   write or set private fields of its types, although it is a part of the generated code. The same holds for an expression
   of the template that contains such code: in `take($(meta::source(s)) + 1)`, the sum is not converted by a private
   `@implicit` constructor.
   - The type parameters of the user's type are names of the user. For `struct Own[usize LIM](..)`, `LIM` in a template is
     still the constant `LIM` of the library.
   - The methods of a trait can be called where the trait is in scope: in a template, the traits that the library declares
     or imports, and in the user's code, those of the user's module.
   - An `unsafe` block of a template does not hold for the user's code in it. If that code does something unsafe, the user has
     to write `unsafe { .. }` too.
7. Each piece of code from the user must be one complete name, type or expression. An open quote or bracket, or
   `1; x = 2`, is an error at the user's text. For several statements, the user writes a block: `{ a(); b() }`.
   An expression such as `a + b`, `&a` or a block keeps its value next to operators of the template, as if it were in
   parentheses: `$t.n` with the text `&a` is `(&a).n`. A text without any code is an error.
8. Code from the user is never joined with the text next to it: `opt_$(f.name)` is an error. Make the new name with
   `meta::ident(f"opt_{f.name}")`.
9. Variables and parameters follow the same split. A variable `out` of the template and a name `out` in the user's part are
   different names: the template can use any name, whatever the user's module declares, and a default value `= out()` still
   calls the function of the user. A variable that the template declares with the name of a field, `$(f.name.copy()) := 0`,
   is seen only by the [conditions](#fields-with-conditions) of the fields and the code that `meta::source` adds.

The code of an implementation often grows in a loop, one step for each field. This generator collects the arms of a `match`:

```oof,item
@implements(Named)
Code derive_named(&Enum e) {
    mut arms := Code::empty()
    for v in &e.variants {
        arms = code {
            $arms
            $(e.ty.copy())::$(v.name.copy()) => $(meta::text(v.name.plain())),
        }
    }
    code {
        impl Named for $(e.ty.copy()) {
            []char .name() {
                match *this {
                    $arms
                }
            }
        }
    }
}
```

`code` is not a keyword. It starts a template only directly before `{`.

## Helper attributes

A generator often needs information from the user, such as the text of `@about(..)` above. A library declares such
attributes next to its generator:

```oof,item
pub attr(field) for Parser arg(?char short, [char] help, ?[char] default)
pub attr(struct) for Parser about([char] text)
```

```ebnf
attr_decl  = [ "pub" ] "attr" "(" target { "," target } ")" "for" path { "," path } identifier
             "(" [ attr_param { "," attr_param } ] ")" terminator ;
target     = "struct" | "enum" | "field" | "variant" | "fn" | "param" ;
attr_param = type identifier [ "=" expression ] ;
```

The target says where the attribute may be written: on a struct, on an enum, on a field (of a struct or of a variant,
`Add(@arg(help = "the file") [char] path)`), on a variant, on a method of the type, or on a parameter of such a method.
A program uses the attributes like this:

```oof,item
@impl(Parser)
@about("copies files")
struct Options(
    @arg(short = 'v', help = "print every file") u1 verbose,
    @arg(help = "where to copy to", default = ".") [char] target,
)
```

1. The attribute works only on a type that has `@impl` with this trait, and on the parts of such a type. It needs no
   import. A declaration may name several traits, `attr(field) for Serialize, Deserialize name([char] text)`. Then `@impl`
   with one of them is enough, and the generators of all of them read the attribute.
2. It is written at most once per place.
3. The parameters can have these types: integers, `u1`, `char`, `f32`, `f64`, `[char]`, and optionals `?T` and growable
   arrays `[T]` of them.
4. Arguments are given in order or by name, the named ones last. An optional parameter takes the value directly:
   `short = 'v'`.
5. An argument may be left out if the parameter has a default value (`u1 hidden = false`) or an optional type, which stands
   for `none`.
6. The name of a `u1` parameter alone is short for `true`: `@arg(hidden)` means `@arg(hidden = true)`.
7. Every argument and every default value is a literal: a number such as `3` or `-1.5`, `true`, `'c'`, `"text"`, `none`, `some(..)` or `[..]`.
8. Fields, variants and parameters take helper attributes only.

The generator reads the arguments with `f.attr[arg]`, on the description of a type, a field or a variant. The result is
an optional: `none` if the attribute is not there, otherwise a struct with the parameters as fields (`a.help`,
`a.short`). This struct has the name of the attribute, so nothing else in the module can have this name.

**Errors.** `meta::error(span, message)` as the result reports an error in the code of the user. `f.span` is the place of
the field. The compiler then reports only this error, and not also that the type does not implement the trait.

```oof,file=help.oof
use std.meta::{ Code, Struct }
use std.meta

pub trait Help { [char] help() }

pub attr(field) for Help about([char] text)

@implements(Help)
Code derive_help(&Struct s) {
    for f in &s.fields {
        if f.attr[about] == none { return meta::error(f.span, "write `@about(..)`") }
    }
    Code::empty()
}
```

```oof,error
use src.help::Help

@impl(Help)
pub struct Settings(
    u32 workers                        // error: write `@about(..)`
)
```

## Fields with conditions

A field can have a [condition](../conditions.md#conditions-on-struct-fields), such as `u32 hi: lo <= hi`. Code that builds a value
from data it does not know has to test it first, otherwise the constructor panics. `f.cond` is the condition as
written, or `none`. It names the fields, so it can be used where there is a variable for each field:

```oof,item
test := if some(c) = &f.cond { c.copy() } else { code { true } }
reads = code {
    $reads
    $(f.name.copy()) := input.next()!
    if !($test) { oof ReadErr::Invalid($(meta::text(f.name.plain()))) }
}
```

After these statements, `Self(lo, hi)` needs no check: the compiler knows that the conditions hold.

## Settings

Some choices concern the whole implementation rather than one field. For these, a generator has *settings*: its parameters
after the description of the type. Whoever requests the implementation gives them after the name of the trait:

```oof,file=label.oof
use std.meta::{ Code, Struct }
use std.meta

pub trait Label { [char] label() }

@implements(Label)
Code derive_label(&Struct s, u1 quoted = false, [char] prefix = "") {
    name := if quoted { f"'{s.name}'".to_str() } else { s.name.copy() }
    code {
        impl Label for $(s.ty.copy()) {
            [char] label() { $(meta::text(f"{prefix}{name}")).copy() }
        }
    }
}
```

```oof
use std.io
use src.label::Label

@impl(Label)
pub struct Plain(u32 id)

@impl(Clone, Label(quoted, prefix = "the "))
pub struct Marked(u32 id)

u8 main() {
    io::println(Plain::label())
    io::println(Marked::label())
    0
}
```

```text
Plain
the 'Marked'
```

1. Every setting has a default value, so that `@impl(Label)` alone always works.
2. The types of the settings, their default values and the way to write them are those of the parameters of a
   [helper attribute](#helper-attributes): `quoted` is short for `quoted = true`.
3. A wrong value is reported at the setting. The type may have another name, declared with `use u64 as Size`.
4. Only generators have settings. `@impl(Clone(..))` is an error, because the compiler implements `Clone` itself.

```ebnf
impl_attribute = "@" "impl" "(" impl_trait { "," impl_trait } [ "," ] ")" ;
impl_trait     = path [ "(" [ setting { "," setting } [ "," ] ] ")" ] ;
setting        = [ identifier "=" ] expression | identifier ;
```

## Expansion

The compiler runs a generator once for every `@impl` that asks for it:

1. It describes the type: its name, its type parameters, its fields or variants with their types, default values and
   conditions, the doc comments (`///`) and the helper attributes. It then calls the generator, by the rules of
   [compile-time evaluation](globals.md#compile-time-evaluation): without input and output, `extern` functions, `unsafe`
   code, tasks or shared variables, and with at most 10,000,000 steps and 256 MiB of memory. It sees neither files nor
   the environment, the clock or random numbers, so the same type always gets the same code. If the generator
   panics or breaks one of these limits, that is an error at the `@impl`.
2. The generated code becomes part of the module that contains the type. It is checked like code written by hand. Its
   errors and its [runtime checks](../hbc/runtime-checks.md) are shown at the `@impl`, together with the generated line.
3. Generators do not see what other generators produce. Generated code can use `@impl` only for the traits that the
   compiler implements itself. Any other trait there is an error.

In an editor, the generated code is shown when the pointer rests on the trait in `@impl(..)`.

A larger example is `argparse` in the library collection `estd`: a parser for command lines that is generated from a
struct.
