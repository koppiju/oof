# Modules and items

An oof program is a set of [modules](modules.md). Each module is one source file and consists of a sequence of
*items*: declarations that may appear only at the top level of a module, never inside a block.

```text
module = { inner_attribute } { item } ;

item   = { attribute } [ "pub" ] item_kind ;

item_kind = use_decl            // modules.md
          | ext_decl         // ext.md
          | struct_decl         // structs.md
          | enum_decl           // enums.md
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

Each module has a single namespace for its items. Types, functions, globals, traits, and the names
bound by `use` and `ext` share it. Two items of a module with the same name are a compile error, except for
function overloads (see [Functions](functions.md#overloading)).

```oof
@copy
struct Point(u32 x, u32 y)
u32 Point() { 0 }          // error: `Point` is already declared in this module
```

The names of primitive types (`u32`, `u1`, ...) are predeclared in every module and cannot be redeclared.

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
| `geo::Point::origin` | combinations of the above |

Modules are never named by a `.`-separated path outside of `use` and `ext` declarations.

## Attributes

An attribute modifies the item or member that follows it.

```text
attribute       = "@" attr_name [ attr_args ] ;
inner_attribute = "@" "!" attr_name [ attr_args ] ;
attr_name       = identifier | keyword ;                // keywords are allowed: @static
attr_args       = "(" [ expression { "," expression } [ "," ] ] ")" ;
```

The arguments of an attribute are syntactically expressions; each attribute accepts only specific arguments
(for example `@static(bounds, arith)`).

An attribute applies to the next item, impl member, extern member, or `ext` entry. An *inner* attribute
`@!name` applies to the whole module and may only appear at the start of a module, before its first item. An
attribute in an invalid position, an unknown attribute, or the same attribute written twice is a compile error (*since
0.0.7* the compiler checks the name and the position of every attribute against its table of attributes, the one
editors complete from, and suggests the closest name for a misspelled one).

| Attribute | Applies to | Meaning | Described in |
|---|---|---|---|
| `@copy` | struct, enum | a copy type (*since 0.0.7*; before, the prefix `copy struct`) | [Structs](structs.md) |
| `@linear` | struct, enum | a linear type: values must be consumed explicitly (*since 0.0.7*) | [Structs](structs.md#linear-structs) |
| `@impl(Trait, ...)` | struct, enum (*since 0.0.7*) | the compiler implements the traits (`Clone`, `Fmt`, `Eq`, `Hash`, `Ord` *since 0.0.16*), a generator the traits it implements (*preview*) | [Traits](traits.md#compiler-implemented-traits) |
| `@implements(Trait)` | free function | the function generates the impl of `Trait` for every type declared `@impl(Trait)` (*preview, 0.0.18*), run at compile time | [Annotations in libraries](annotations.md#generators) |
| `@name(..)` declared `attr(..) for Trait name(..)` | struct, enum, field, variant, method, parameter of a type declared `@impl(Trait)` | data for the generator of `Trait` (*preview, 0.0.18*) | [Annotations in libraries](annotations.md#helper-attributes) |
| `@implicit_discardable` | function, method | result may be ignored | [Functions](functions.md#discarding-results) |
| `@implicit` | `drop` | the destructor runs implicitly (*since 0.0.5*; destructors are explicit otherwise) | [Object lifecycle](../ownership/lifecycle.md#destructors) |
| `@implicit` | constructor `init` (*since 0.0.14*), `ext` entry | enables implicit conversions | [Structs](structs.md#implicit-constructors), [`ext`](ext.md) |
| `@explicit` | `ext` entry | explicit conversions | [`ext`](ext.md) |
| `@entry_hook` | function of a `sal` module | runs before `main` in programs that use the module (*since 0.0.8*) | [liboof](../stdlib/index.md#entry-hooks) |
| `@export("oofrt_x")` | function of an `rt` module | C calls it by the symbol; compiled even if no oof code calls it (*preview, 0.0.21*) | [liboof](../stdlib/index.md#the-runtime-in-oof) |
| `@noescape` | function of an `extern` block | uses its pointer arguments only during the call (*since 0.0.8*) | [`extern`](extern.md#noescape) |
| `@tls` | global variable | one instance per thread | [Global variables](globals.md) |
| `@const` | global variable | the value is computed at compile time, or the program is rejected with the reason (*since 0.0.17, preview*) | [Compile-time evaluation](globals.md#compile-time-evaluation) |
| `@test` | function | marks a test, run by `oofc test` (*since 0.0.12, preview*) | [Functions](functions.md#test-functions) |
| `@allow(name, ..)` | function, struct, enum, global variable, impl, module (`@!allow`) | silences the named warnings in the item (*since 0.0.12, preview*) | [Warnings](../../../compiler-reference/book/warnings.html) |
| `@static` | function, impl, module (`@!static`) | forbids runtime memory-safety checks; the arguments `bounds`, `arith`, `stack` and `all` add further categories of checks | [Static mode](../hbc/static-mode.md) |
| `@strict` | function, impl, module (`@!strict`) | forbids the runtime memory-safety checks the compiler would insert, but allows those the program writes with `assume`; takes the same arguments as `@static` | [Strict mode](../hbc/static-mode.md#strict-mode) |
| `@nowait`, `@nopanic`, `@noalloc` | function, method, `extern` function; before `fn` in a function type | the function never blocks, panics or allocates, nor does anything it calls (*since 0.0.13 (preview)*) | [Capabilities](capabilities.md) |
| `@intrinsic("name")` | body-less function in a `cix` module (*since 0.0.8*) | the compiler implements the function | [Compiler intrinsics](../stdlib/cix.md#declarations) |

```oof
@impl(Clone)
pub struct Image(pub u32 width, pub u32 height, [u8] pixels)

@implicit_discardable
pub u32 resize(&mut Image img, u32 width) { img.width = width; width }
```

The attribute `@clone` of earlier versions no longer exists: `@impl(Clone)` replaces it. `@copy` (removed in 0.0.5
for the prefix `copy struct`) is the way to declare a copy type again since 0.0.7 (D146). `@explicit` on destructors was removed in 0.0.5: destructors are
explicit unless they are `@implicit`. `@pub_init` was removed in 0.0.2: the field-wise
constructor is public exactly if the type and all its fields are `pub` ([Visibility](visibility.md#construction)).
