# Modules and items

A program is a set of source files, called [modules](modules.md). A module is a list of **items**: functions, types,
global variables, imports and so on. Items stand at the top level of a module, never inside a function.

```oof
use std.io                                       // an import

u32 LIMIT = 3                                    // a global variable

@copy
struct Point(i32 x, i32 y)                       // a type

impl Point {                                     // functions of the type
    i32 .distance() { abs(this.x) + abs(this.y) }
}

i32 abs(i32 n) { if n < 0 { -n } else { n } }    // a function

u8 main() {                                      // where the program starts
    p := Point(-3, 4)
    for _ in 0..LIMIT { io::print(".") }
    io::println(f" {p.distance()}")
    0
}
```

```text
... 7
```

| Item | Example | Page |
|---|---|---|
| import | `use std.io` | [Modules and `use`](modules.md) |
| type with fields | `struct Point(i32 x, i32 y)` | [Structs](structs.md) |
| type with variants | `enum Color(Red, Green)` | [Enums](enums.md) |
| function | `u32 twice(u32 x) { 2 * x }` | [Functions](functions.md) |
| global variable | `u32 LIMIT = 3` | [Global variables](globals.md) |
| trait: functions that several types share | `trait Shape { f64 .area() }` | [Traits](traits.md) |
| functions of a type | `impl Point { .. }` | [Traits and implementations](traits.md) |
| distinct copy of a type | `ext u64 as Meters` | [`ext`](ext.md) |
| functions written in C | `extern "C" { .. }` | [`extern`](extern.md) |

```ebnf
module    = { inner_attribute } { item } ;
item      = { attribute } [ "pub" ] item_kind ;
item_kind = use_decl | ext_decl | struct_decl | enum_decl | function_decl | global_decl
          | trait_decl | impl_decl | extern_block ;
```

By default an item can only be used in its own module. `pub` makes it usable in others (see
[Visibility](visibility.md)). On `impl` and `extern` blocks, `pub` is written on the functions inside instead.

## Order independence

The order of the items does not matter. A function may use another one that is declared below it, and two modules may
import each other:

```oof
u32 twice(u32 x) { add(x, x) }          // `add` is declared below
u32 add(u32 a, u32 b) { a + b }
```

Global variables may refer to each other in any order too, but not in a circle, and those that are computed when the
program starts are computed [in a defined order](globals.md#initialization-order).

## Names

All items of a module share one set of names, together with the names that `use` and `ext` bring in. Two items with
the same name are an error. The only exception are functions with different parameter types
([Overloading](functions.md#overloading)).

```oof,error
@copy
struct Point(u32 x, u32 y)
u32 Point() { 0 }                       // error: `Point` is already declared
```

The names of the primitive types (`u32`, `u1`, ...) cannot be declared again.

An item of another module is named by a **path**: names separated by `::`, starting with a name that the current
module knows.

| Path | What it names |
|---|---|
| `io::println` | the function `println` of the module imported as `io` |
| `Point::origin` | the function `origin` of the type `Point` |
| `Color::Red` | the variant `Red` of the enum `Color` |
| `geo::Point::origin` | a combination of these |

```ebnf
path = ( identifier | "Self" ) { "::" identifier } ;
```

The notation with dots, such as `std.io`, names a module file. It is used in `use` and `ext` declarations only.

## Attributes

An attribute, written `@name` or `@name(..)`, changes the item or function that follows it:

```oof
@impl(Clone)
pub struct Image(pub u32 width, pub u32 height, [u8] pixels)

@implicit_discardable
pub u32 resize(&mut Image img, u32 width) { img.width = width; width }
```

```ebnf
attribute       = "@" attr_name [ attr_args ] ;
inner_attribute = "@" "!" attr_name [ attr_args ] ;
attr_name       = identifier | keyword ;
attr_args       = "(" [ expression { "," expression } [ "," ] ] ")" ;
```

An inner attribute, `@!name`, applies to the whole module. It stands at the start of the file, before the first item.
An unknown attribute, one in a place where it has no meaning, and one written twice are errors.

**Types**

| Attribute | Meaning |
|---|---|
| `@copy` | makes sure that values are copied, not moved ([Copy](../ownership/copy-move.md#copy)) |
| `@affine` | values are moved, even if all fields could be copied ([Copy](../ownership/copy-move.md#copy)) |
| `@linear` | values must be used up explicitly ([Linear structs](structs.md#linear-structs)) |
| `@impl(Trait, ..)` | the compiler writes the implementation of the traits ([Traits](traits.md#compiler-implemented-traits)) |

**Functions**

| Attribute | Meaning |
|---|---|
| `@implicit_discardable` | the result may be ignored ([Discarding results](functions.md#discarding-results)) |
| `@implicit` | on a destructor `drop`: it runs by itself ([Destructors](../ownership/lifecycle.md#destructors)); on a constructor `init`: it converts values implicitly ([Implicit constructors](structs.md#implicit-constructors)) |
| `@test` | a test, run by `oofc test` ([Test functions](functions.md#test-functions)) |
| `@nowait`, `@nopanic`, `@noalloc`, `@pure`, `@halts` | the function never waits, panics, allocates, has side effects, or runs forever ([Capabilities](capabilities.md)) |
| `@diverges` | the function may run forever ([Termination](capabilities.md#termination-halts-and-diverges)) |
| `@noescape` | a foreign function does not keep its pointer arguments ([`extern`](extern.md#noescape)) |
| `@implements(Trait)` | the function generates implementations of a trait ([Annotations in libraries](annotations.md#generators)) |

**Global variables**

| Attribute | Meaning |
|---|---|
| `@tls` | every thread has its own variable ([`@tls`](globals.md#tls)) |
| `@const` | the value must be computed while compiling ([Compile-time evaluation](globals.md#compile-time-evaluation)) |

**Several kinds of items**

| Attribute | On | Meaning |
|---|---|---|
| `@static`, `@strict` | functions, `impl` blocks, modules | runtime checks that remain are errors, all or those of the named categories ([Static mode](../hbc/static-mode.md)) |
| `@allow(name, ..)` | all items, modules | turns off the named [warnings](../../../compiler-reference/book/warnings.html) |
| `@implicit`, `@explicit` | `ext` entries | how values convert ([`ext`](ext.md#conversions)) |

Libraries can declare attributes of their own ([Helper attributes](annotations.md#helper-attributes)). Three more
attributes are for the modules of the library that ships with the compiler: `@intrinsic`
([Compiler intrinsics](../stdlib/cix.md#declarations)), `@entry_hook` and `@export`
([The library](../stdlib/index.md)).
