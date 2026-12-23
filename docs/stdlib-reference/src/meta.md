# std.meta

Descriptions of declarations and pieces of code, for the generators of library annotations (*preview, 0.0.18*; see
the language reference, *Annotations in libraries*). A function declared `@implements(Trait)` takes the description
of a struct (`&Struct`), an enum (`&Enum`) or either (`&Item`) and returns the `Code` of the impl, usually written as
a template `code { .. }`.

```oof
use std.meta::{ Code, Struct }
use std.meta
```

The compiler builds the descriptions from the declaration as the user wrote it and runs the generator at compile time
for every `@impl(Trait)`; a generator only reads them.

## Code

| Item | Description |
|---|---|
| `pub struct Code` | A piece of code: items, members of an impl or statements, or a name, text or number to splice into a template. A hole takes the code it splices in. |
| `pub Code empty()` | No code, e.g. the start of code built in a loop: `Code::empty()`. |
| `pub Code .copy()` | A copy, to splice the same code twice. |
| `pub [char] .text()` | The code as text, with marks around the parts of the described declaration (the compiler reads it). |
| `pub [char] .plain()` | The code as plain text, e.g. a field's name for a message or a string literal. |
| `pub Code splice([[char]] parts, [Code] holes)` | The value of a template: `parts[0]`, `holes[0]`, `parts[1]`, ...; the compiler writes the call for `code { .. }`. |
| `pub Code ident([]char name)` | A name, e.g. of a function the generated code declares. |
| `pub Code text([]char content)` | A string literal with the content `content`. |
| `pub Code int(i64 value)` | An integer literal. |
| `pub Code source([]char code)` | Code whose names resolve in the module of the described type, as the description's codes do. |
| `pub Code error(Span at, []char message)` | An error in the user's code at `at`, as the generator's result: the compiler reports it there and generates nothing. |
| `pub struct Span(pub u32 id)` | A location in the user's code: of the described type, a field or a variant. |

## Descriptions

| Item | Description |
|---|---|
| `pub struct Struct(pub [char] name, pub Code ty, pub [Generic] generics, pub [Field] fields, pub Attrs attrs, pub Span span)` | A struct declared `@impl(Trait)`; `ty` is the type with its parameters, e.g. `Pair[A, B]`. |
| `pub struct Enum(pub [char] name, pub Code ty, pub [Generic] generics, pub [Variant] variants, pub Attrs attrs, pub Span span)` | An enum declared `@impl(Trait)`. |
| `pub enum Item` | A struct (`StructItem(Struct s)`) or an enum (`EnumItem(Enum e)`), for generators that take both. |
| `pub struct Field(pub Code name, pub u32 index, pub Code ty, pub u1 is_pub, pub Attrs attrs, pub Span span)` | A field of a struct or of an enum variant: its name (`_0`, `_1`, .. in a tuple variant), position, type as written, visibility and helper attributes. |
| `pub struct Variant(pub Code name, pub [Field] fields, pub Attrs attrs, pub Span span)` | A variant of an enum with its payload fields. |
| `pub struct Generic(pub Code name, pub [Code] bounds)` | A type parameter of the described type with its bounds as written. |

## Helper attributes

`x.attr[h]` reads the helper attribute `h` on a description `x`: `none` without it, else the record of its arguments.
The types below carry the arguments; generators rarely name them.

| Item | Description |
|---|---|
| `pub struct Attrs(pub [Attr] list)` | The helper attributes written on an item. |
| `pub u1 .has([]char name)` | Whether the attribute `name` is written on the item. |
| `pub T .arg[T: FromValue]([]char name, usize i)` | The argument `i` of the attribute `name`, decoded as a `T`. |
| `pub struct Attr(pub [char] name, pub [Value] args)` | A helper attribute with its arguments, one per parameter. |
| `pub enum Value` | An argument: `Int(i64 value)`, `Float(f64 value)`, `Bool(u1 value)`, `Char(char value)`, `Text([char] text)`, `Missing` (`none` or left out), `List([Value] items)`. |
| `pub trait FromValue` | The parameter types of helper attributes, decoded from a `Value`: the integers, `u1`, `char`, `f32`, `f64`, `?T` and `[T]` (text is a `[char]`). |
