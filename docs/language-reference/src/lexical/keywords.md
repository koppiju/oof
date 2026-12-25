# Identifiers and keywords

An *identifier* is a name: of a variable, a function, a type, a module.

```ebnf
identifier = ( letter | "_" ) { letter | digit | "_" } ;
letter     = "a" .. "z" | "A" .. "Z" ;
digit      = "0" .. "9" ;
```

Upper and lower case are different: `Total` and `total` are two names. A single `_` is not a name. It stands for a value
that is ignored, in [patterns](../expr/match.md) and when a value is
[taken apart](../expr/blocks.md#unpacking).

## Keywords

These words have a fixed meaning and cannot be used as names:

```ebnf
keyword = "as"       | "assume" | "break"  | "catch"  | "class"    | "context" | "continue" | "discard"
        | "else"     | "ensure" | "enum"   | "ext"    | "extern"   | "false"   | "fn"       | "for"
        | "if"       | "impl"   | "in"     | "lock"   | "loop"     | "match"   | "mut"      | "new"
        | "none"     | "oof"    | "override" | "pub"  | "return"   | "Self"    | "sizeof"   | "some"
        | "static"   | "struct" | "this"   | "trait"  | "true"     | "typeof"  | "unreachable"
        | "unsafe"   | "use"    | "while" ;
```

`class`, `context` and `static` are reserved but have no meaning.

Some words are keywords only in certain places and ordinary names everywhere else:

| Word | Is a keyword | Described in |
|---|---|---|
| `sync` | before a variable in its declaration, and before a type after `&`, `&mut`, `*`, `*mut` | [Shared variables](../concurrency.md#shared-variables) |
| `spawn` | after `thread::` or `.`, when a block or a call follows on the same line | [Spawning threads](../concurrency.md#spawning-threads) |
| `own` | directly after `#` in a type | [Owning raw pointers](../types/indirection.md#owning-raw-pointers) |
| `code` | directly before `{` on the same line | [Annotations in libraries](../items/annotations.md) |
| `attr` | at the start of an item, before `(` | [Annotations in libraries](../items/annotations.md) |

The names of the [primitive types](../types/primitive.md) such as `u32` and `char` are not keywords, but names that every
module already knows. Types, traits and generic parameters cannot take these names:

```oof,error
struct char(u32 code)           // error: `char` is a primitive type
```

## No labels

oof has no labels for loops: `break` and `continue` always mean the innermost loop, and `'outer` is an error. To leave
several loops at once, put them into a function and use `return`.
