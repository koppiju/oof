# Modules and items

An oof program is a set of [modules](modules.md). Each module is one source file and consists of a sequence of
*items*: declarations that may appear only at the top level of a module, never inside a block.

```text
module = { inner_attribute } { item } ;

item   = { attribute } [ "pub" ] item_kind ;

item_kind = use_decl            // modules.md
          | extend_decl         // extend.md
          | struct_decl         // structs.md
          | class_decl          // classes.md
          | enum_decl           // enums.md
          | errset_decl         // errsets.md
          | function_decl       // functions.md
          | static_decl         // globals.md
          | trait_decl          // traits.md
          | impl_decl           // traits.md
          | extern_block ;      // extern.md
```

`pub` is not permitted on `impl` and `extern` blocks. Inside them, `pub` is written on the individual members
(see [Visibility](visibility.md)).

## Order independence

Items of a module can be declared in any order. Every item is visible in the whole module, including in items
written before it. Modules can import each other cyclically:

```oof
u32 twice(u32 x) { add(x, x) }   // add is declared below
u32 add(u32 a, u32 b) { a + b }
```

The only order-dependent construct is the initializer of a [global variable](globals.md). An initializer may refer
to other globals, but the references must not form a cycle.

## Names

Each module has a single namespace for its items. Types, functions, globals, traits, error sets, and the names
bound by `use` and `extend` share it. Two items of a module with the same name are a compile error, except for
function overloads (see [Functions](functions.md#overloading)).

```oof
struct Point { u32 x, u32 y }
u32 Point() { 0 }          // error: `Point` is already declared in this module
```

The names of primitive types (`u32`, `bool`, ...) are predeclared in every module and cannot be redeclared.

Items of another module are referred to with a *path*. A path is a sequence of names separated by `::`.
It starts with a name bound in the current module (an item, or a module bound by `use`):

```text
path = ( identifier | "Self" ) { "::" identifier } ;
```

| Path | Denotes |
|---|---|
| `io::println` | item `println` of the module bound as `io` |
| `Point::origin` | associated function `origin` of type `Point` |
| `Color::Red` | variant `Red` of enum `Color` |
| `IoErr::NOT_FOUND` | error `NOT_FOUND` of error set `IoErr` |
| `geo::Point::origin` | combinations of the above |

Modules are never named by a `.`-separated path outside of `use` and `extend` declarations.

## Attributes

An attribute modifies the item or member that follows it.

```text
attribute       = "@" attr_name [ attr_args ] ;
inner_attribute = "@" "!" attr_name [ attr_args ] ;
attr_name       = identifier | keyword ;                // keywords are allowed: @static
attr_args       = "(" [ expression { "," expression } [ "," ] ] ")" ;
```

The arguments of an attribute are syntactically expressions; each attribute accepts only specific arguments
(for example `@static(bounds)`).

An attribute applies to the next item, impl member, extern member, or `extend` entry. An *inner* attribute
`@!name` applies to the whole module and may only appear at the start of a module, before its first item. An
attribute in an invalid position, an unknown attribute, or the same attribute written twice is a compile error.

| Attribute | Applies to | Meaning | Described in |
|---|---|---|---|
| `@impl(Trait, ...)` | struct, class | the compiler implements the traits (currently `Clone`) | [Traits](traits.md#compiler-implemented-traits) |
| `@pub_init` | struct, class | makes the field-wise constructor public | [Visibility](visibility.md#construction-and-pub_init) |
| `@discardable` | function, method | result may be ignored | [Functions](functions.md#discarding-results) |
| `@implicit` | `init` constructor, `extend` entry | enables implicit conversions | [Structs](structs.md#constructors), [`extend`](extend.md) |
| `@explicit` | `drop`, `extend` entry | explicit destruction / explicit conversions | [Object lifecycle](../ownership/lifecycle.md), [`extend`](extend.md) |
| `@tls` | global variable | one instance per thread | [Global variables](globals.md) |
| `@test` | function | marks a test | [Functions](functions.md#test-functions) |
| `@static` | function, impl, module (`@!static`) | forbids runtime memory-safety checks | [Static mode](../hbc/static-mode.md) |

```oof
@pub_init
pub struct Rgb { pub u8 r, pub u8 g, pub u8 b }

@impl(Clone) @pub_init
pub class Image { pub u32 width, pub u32 height, *[Rgb] pixels }
```

The attributes `@copy` and `@clone` of earlier versions no longer exist: a `struct` is always a copy type, a
`class` never is, and `@impl(Clone)` replaces `@clone`.
