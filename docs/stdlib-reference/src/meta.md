# std.meta

Descriptions of declarations and pieces of code, for the generators of library annotations (*preview, 0.0.18*; see
the language reference, *Annotations in libraries*). A function declared `@implements(Trait)` takes the description
of a struct (`&Struct`), an enum (`&Enum`) or either (`&Item`) and returns the `Code` of the impl, usually written as
a template `code { .. }`.

```oof
use std.meta::{ Code, Struct }
```

The compiler builds the descriptions; a generator only reads them. Running generators is planned; this version
checks generators and their requests.

## Items

| Item | Description |
|---|---|
| `pub enum Code` | A piece of code: items, members of an impl or statements, or a name, text or number to splice into a template. A hole takes the code it splices in. |
| `Template([char] text, [Code] holes, u8 kind)` | A template: its text with the holes replaced by `$0`, `$1`, .., the code spliced into them, and what the text is (`ITEMS`, `MEMBERS` or `BODY`). |
| `Name([char] name)` | A name, e.g. of a field. |
| `Text([char] text)` | A string literal with this content. |
| `Int(i64 value)` | An integer literal. |
| `Empty` | No code, e.g. the start of code built in a loop. |
| `pub u8 ITEMS = 0`, `pub u8 MEMBERS = 1`, `pub u8 BODY = 2` | The kinds of a template: items (impls, functions), members of an impl, statements. |
| `pub struct Field(pub Code name, pub u32 index, pub Code ty, pub u1 is_pub)` | A field of a struct or of an enum variant: its name (`_0`, `_1`, .. in a tuple variant), position, type as written and visibility. |
| `pub struct Variant(pub Code name, pub [Field] fields)` | A variant of an enum with its payload fields. |
| `pub struct Struct(pub [char] name, pub Code ty, pub [Field] fields)` | A struct declared `@impl(Trait)`; `ty` is the type with its parameters, e.g. `Pair[A, B]`. |
| `pub struct Enum(pub [char] name, pub Code ty, pub [Variant] variants)` | An enum declared `@impl(Trait)`. |
| `pub enum Item` | A struct (`StructItem(Struct s)`) or an enum (`EnumItem(Enum e)`), for generators that take both. |
