# std.meta

Writing your own annotations for `@impl(..)`. When a type is declared `@impl(Describe)`, the compiler runs a function of
your library, a *generator*: it receives a description of the type and returns the code of the implementation. This
module has the types of these descriptions, and the functions that create code.

```oof
use std.io
use std.meta
use std.meta::{ Code, Struct }

// the names of the fields of a type
trait FieldNames { [char] .field_names() }

@implements(FieldNames)
Code derive_field_names(&Struct s) {
    mut names := new [[char]]
    for f in &s.fields { names.push(f.name.plain()) }
    list := meta::text(names.join(", "))
    code {
        impl FieldNames for $(s.ty.copy()) {
            [char] .field_names() { $list }
        }
    }
}

@impl(FieldNames)
struct Point(i32 x, i32 y)

u8 main() {
    io::println(Point(1, 2).field_names())
    0
}
```

```text
x, y
```

How generators and templates (`code { .. }`) work is explained under
[annotations](../../language-reference/book/items/annotations.html) in the language reference.

## Creating code

### `Code` {#Code}

```oof,item
pub struct Code
```

A piece of code. Most code is written as a template, `code { .. }`, whose holes `$(x)` insert other code. Inserting
code uses it up; insert a copy to use it twice. In an f-string, `{c}` is the code as text, for the message of an
[`error`](#error).

### `Code::empty` {#code-empty}

```oof,item
pub Code empty()
```

No code, to start with when code is put together in a loop.

### `copy` {#code-copy}

```oof,item
pub Code .copy()
```

A copy.

### `ident` {#ident}

```oof,item
pub Code ident([]char name)
```

A name, for example that of a function to declare, or several names separated by commas. It is looked up in the module of
the generator, like the names in a template. Any other text is an error: use [`source`](#source) for code that the user
wrote.

### `text` {#text}

```oof,item
pub Code text([]char content)
```

A string literal with the given content.

### `int` {#int}

```oof,item
pub Code int(i64 value)
```

An integer literal.

### `source` {#source}

```oof,item
pub Code source([]char code)
```

Code given as text, for example by the user in a helper attribute. The names in it are looked up in the module of the
described type, not in that of the generator, and it cannot use private items of the generator's module. The text must be
one complete name, type or expression; several statements are written as a block `{ a(); b() }`.

### `error` {#error}

```oof,item
pub Code error(Span at, []char message)
```

Reports an error at the location `at`, for example at a field of the described type that the generator does not support.
Return it as the result of the generator.

### `Span` {#Span}

```oof,item
@copy
pub struct Span(pub u32 id)
```

A location in the code of the user, for `error`. The descriptions have one in their field `span`.

### `plain` {#code-plain}

```oof,item
pub [char] .plain()
```

The code as text, for example the name of a field for a message.

### `text` {#code-text}

```oof,item
pub [char] .text()
```

The code as text including internal marks of the compiler. Generators use `plain` instead.

### `splice` {#splice}

```oof,item
pub Code splice([[char]] parts, [Code] holes)
```

The value of a template. The compiler writes the calls of this function for `code { .. }`; generators don't need it.

## Descriptions of types

### `Struct` {#Struct}

```oof,item
pub struct Struct(
    pub [char] name,
    /// the type with its parameters, e.g. `Pair[A, B]`
    pub Code ty,
    pub [Generic] generics,
    pub [Field] fields,
    /// its helper attributes (`s.attr[h]`)
    pub Attrs attrs,
    pub Span span,
    /// its doc comment, the text of the `///` lines before it; empty if it has none
    pub [char] doc = "",
)
```

The description of a struct: a generator for structs takes a `&Struct`.

### `Enum` {#Enum}

```oof,item
pub struct Enum(
    pub [char] name,
    pub Code ty,
    pub [Generic] generics,
    pub [Variant] variants,
    /// its helper attributes (`e.attr[h]`)
    pub Attrs attrs,
    pub Span span,
    /// its doc comment, the text of the `///` lines before it; empty if it has none
    pub [char] doc = "",
)
```

The description of an enum: a generator for enums takes an `&Enum`.

### `Item` {#Item}

```oof,item
pub enum Item(
    /// a struct
    StructItem(Struct s),
    /// an enum
    EnumItem(Enum e),
)
```

A struct or an enum. A generator that supports both takes an `&Item` and uses `match`.

### `Field` {#Field}

```oof,item
pub struct Field(
    /// its name (`_0`, `_1`, .. for the payload of a tuple variant)
    pub Code name,
    /// its position, from 0
    pub u32 index,
    /// its type, as written
    pub Code ty,
    pub u1 is_pub,
    /// its helper attributes (`f.attr[h]`)
    pub Attrs attrs,
    pub Span span,
    /// its doc comment, the text of the `///` lines before it; empty if it has none
    pub [char] doc = "",
    /// the value after `=`, as written; `none` if it has none
    pub ?Code default = none,
    /// the condition after `:`, as written, over the names of the fields (`lo <= hi` for `u32 hi: lo <= hi`); `none` if it
    /// has none
    pub ?Code cond = none,
)
```

A field of a struct or of a variant.

`cond` is the condition of the field, such as `lo <= hi` for `u32 hi: lo <= hi`; see
[Fields with conditions](../../language-reference/book/items/annotations.html#fields-with-conditions).

`doc` is the text that editors show for the field, for example for a help text. `default` is code: spliced into a
template, it is computed where the template puts it, and its names are looked up where the user wrote it. This generator
implements a function that creates a value from the defaults alone:

```oof
use std.io
use std.meta
use std.meta::{ Code, Struct }

trait Defaults { Self defaults() }

@implements(Defaults)
Code derive_defaults(&Struct s) {
    mut variables := Code::empty()
    mut values := Code::empty()
    for f in &s.fields {
        if some(value) = &f.default {
            variables = code {
                $variables
                $(f.name.copy()) := $(value.copy())
            }
            values = code {
                $values
                $(f.name.copy()),
            }
        } else {
            return meta::error(f.span, f"`{f.name}` needs a default value")
        }
    }
    code {
        impl Defaults for $(s.ty.copy()) {
            Self defaults() {
                $variables
                Self(
                    $values
                )
            }
        }
    }
}

u32 cores() => 4

@impl(Defaults)
struct Settings(u32 workers = cores() * 2, [char] log = "out.log".copy())

u8 main() {
    s := Settings::defaults()
    io::println(f"{s.workers} {s.log}")
    0
}
```

```text
8 out.log
```

### `Variant` {#Variant}

```oof,item
pub struct Variant(
    pub Code name,
    pub [Field] fields,
    /// its helper attributes (`v.attr[h]`)
    pub Attrs attrs,
    pub Span span,
    /// its doc comment, the text of the `///` lines before it; empty if it has none
    pub [char] doc = "",
)
```

A variant of an enum. `fields` are the values it holds.

### `Generic` {#Generic}

```oof,item
pub struct Generic(
    pub Code name,
    /// its bounds as written, e.g. `Fmt` and `Eq` for `T: Fmt + Eq`
    pub [Code] bounds,
)
```

A type parameter.

## Helper attributes

A library can define attributes that users write on fields, such as `@rename("id")`. `x.attr[rename]` reads the
attribute `rename` of a description `x`: `none` if it is not there, and otherwise its arguments. The following types
are used behind that; most generators don't name them.

### `Attrs` {#Attrs}

```oof,item
pub struct Attrs(pub [Attr] list)
```

The attributes written on an item.

### `has` {#attrs-has}

```oof,item
pub u1 .has([]char name)
```

Whether the attribute `name` is there.

### `arg` {#attrs-arg}

```oof,item
pub T .arg[T: FromValue]([]char name, usize i)
```

Argument number `i` of the attribute `name`, as a value of the type `T`. An argument of another kind gives the zero
value of the type.

### `Attr` {#Attr}

```oof,item
pub struct Attr(pub [char] name, pub [Value] args)
```

One attribute with its arguments.

### `Value` {#Value}

```oof,item
pub enum Value(
    /// an integer
    Int(i64 value),
    /// a floating point number
    Float(f64 value),
    /// `true` or `false`
    Bool(u1 value),
    /// a character
    Char(char value),
    /// a text, `"..."`
    Text([char] text),
    /// `none`: an optional parameter given `none` or left out
    Missing,
    /// a list, `[..]`
    List([Value] items),
)
```

An argument of an attribute.

### `FromValue` {#FromValue}

```oof,item
pub trait FromValue {
    /// The value `v` as a `Self`; a value of another kind decodes as the zero of the type.
    Self from_value(&Value v)
}
```

The types an argument can have: integers, `f32`, `f64`, `u1`, `char`, and optionals and growable arrays of them. Text is a
`[char]`.
