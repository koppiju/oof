# Modules and `use`

## Modules

A *module* is one source file with the extension `.oof`. Its name is the file name without the extension. That
name must be a valid identifier and must not be a keyword. Directories group modules, but a directory is not itself
a module.

A program is built from a *root module*: the file named on the compiler command line. The *source root* `src` is the
directory that contains the root module. The program consists of the root module and every module reachable from
it through `use` and `ext` declarations.

A module is identified by its file. If one file is reached through several paths (for example once relative and
once through `src`), it is the same module, and it is compiled once.

## Module paths

`use` and `ext` declarations name modules with *module paths*. Module paths use `.` as separator:

```text
module_path = root "." identifier { "." identifier }
            | "." identifier { "." identifier } ;
root        = "src" | "std" | "estd" | "sal" | "cix" | "dep" ;
```

The first component selects the directory in which the path is resolved:

| Path starts with | Resolved relative to |
|---|---|
| `.` | the directory containing the current module |
| `src` | the source root (the directory of the root module) |
| `std` | the standard library, embedded in the compiler ([liboof](../stdlib/index.md)) |
| `estd` | the extended standard library, embedded in the compiler (*preview*, [liboof](../stdlib/index.md#the-extended-standard-library)) |
| `sal` | the system abstraction layer of the target's port (*since 0.0.8*) |
| `cix` | the compiler intrinsics (*since 0.0.8*) |
| `dep` | reserved for the dependencies of a package; an error until `poof` manages packages (*since 0.0.8*) |

Every following component except the last names a subdirectory, and the last component names a file. `.oof` is
appended to it:

| Declaration in `src/net/http.oof` | Resolves to |
|---|---|
| `use .header` | `src/net/header.oof` |
| `use .util.base64` | `src/net/util/base64.oof` |
| `use src.app.config` | `src/app/config.oof` |
| `use std.io` | `liboof/std/io.oof` of the compiler |
| `use estd.tui` | `liboof/estd/tui.oof` of the compiler |
| `use sal.fs` | `liboof/sal/posix/fs.oof` of the compiler (port `posix`) |

There is no way to name a parent directory relative to the current module; use a `src` path instead. The roots
have this meaning only as the first component of a module path. Elsewhere they are ordinary identifiers.

It is a compile error if the file does not exist, or if a module imports itself.

## `use` declarations

```text
use_decl     = "use" module_path [ "as" identifier ] terminator
             | "use" module_path "::" import_tail terminator
             | "use" named_type terminator ;                   // a type alias
named_type   = type "as" identifier [ generic_params ] ;
import_tail  = import_entry
             | "{" import_entry { "," import_entry } [ "," ] "}"
             | "*" ;
import_entry = identifier [ "as" identifier ] ;
```

Like every item, a `use` declaration may be preceded by `pub` ([re-exports](#re-exports)) and ends with `;` or at
the end of the line (`terminator`, see [Statement termination](../expr/blocks.md#statement-termination)).

A `use` declaration *binds* names in the current module. The names it binds can be used anywhere in the module,
like the names of the module's own items.

### Importing a module

`use P` binds the module at path `P` under the last component of `P`. `use P as n` binds it under `n`.
The module's items are then referred to with a `::` path:

```oof
use std.io
use std.time as clock

u8 main() {
    io::println("hello")
    t := clock::now()
    0
}
```

### Importing items

`use P::x` binds the public item `x` of module `P` under its own name. `use P::x as y` binds it under `y`.
A brace list imports several items. Each entry of a brace list is a single identifier. Paths inside braces are
not allowed:

```oof
use std.io::println                           // println, and io
use std.io::{ println as say, readln }       // say, readln, and io
use src.geo::{ shapes::Circle }              // error: paths are not allowed inside braces
```

Besides the named items, an item import also binds the module itself under the last component of `P`, as if
`use P` had been written. This *implicit module binding* is weaker than all other bindings:

- An explicit binding of the same name (an item of the module, or a name bound explicitly by `use` or `ext`)
  takes precedence. The implicit binding is then not made.
- If two implicit module bindings for the same name refer to different modules, neither is made. Using the name
  is then an error.

```oof
use src.a.util::f     // binds f, and util (implicitly) → src/a/util.oof
use src.b.util::g     // binds g, and util (implicitly) → src/b/util.oof
// `util` is not bound: f and g can still be used, `util::h` is an error
```

The imported entity can be any public item: a type, function (with all of its public overloads), global variable,
trait, or a name that the module re-exports. Enum variants, associated functions, and methods
are not items and cannot be imported individually. They are always named through their type: `Color::Red`.

### Wildcard imports

`use P::*` binds every public item of `P` under its own name, and also binds `P` implicitly as above. A
wildcard-imported name is weaker than every explicit binding: an item of the current module or an explicitly
imported name with the same name hides it. If two wildcard imports provide different items with the same name, the
name is ambiguous. Using an ambiguous name is a compile error. Merely importing it is not.

```oof
use std.math::*           // PI, TAU, E, SQRT_2, ...
f64 E = 2.7               // hides math's E in this module; math::E is still reachable
```

### Type aliases

*Since 0.0.7.* `use T as Name`, where `T` is any type that is not a module path, declares a *type alias*: `Name`
is another name for `T`. The alias and its type are the same type and can be used interchangeably. An alias does not
create a new type: to create one, use [`ext`](ext.md).

```oof
use [char] as Text
use fn u0 (&mut Event) as Callback
pub use [[f64]] as Matrix          // exported like any item

Text t = new ['h', 'i']
[char] same = t                    // the same type
```

A declaration names a module if its path starts with `.`, `src.` or `std.`; anything else is a type. `use io::File
as F` is therefore an alias for the type `File` of the module bound as `io`, which has the same effect as importing
it as `F`.

**Generic aliases.** Names in brackets after the alias name are its type parameters. They are used in the type
like the parameters of a generic struct, with optional bounds (`Name[T: Ord]`):

```oof
use [T] as List[T]
use List[List[f64]] as Grid
use fn B (A) as Map[A, B]
use (A, B) as Pair[A, B]           // a tuple type (since 0.0.9)

List[u64] v = new [1, 2]           // [u64]
```

The rules for aliases:

1. An alias is an item. Its name follows the [collision rules](#collisions) and, like every item name, cannot be
   reused by a local variable or parameter (names are never shadowed). It cannot be the name of a primitive type.
2. `pub use T as Name` makes the alias public; importers use it like any item (`use src.geo::{ Matrix }`).
3. A type parameter must be a name that does not denote anything visible in the module (as in
   [impl headers](traits.md)), and it must occur in the type. A generic alias must be given all its type arguments.
4. An alias can name other aliases, also ones declared later in the module. An alias that refers to itself, directly
   or through other aliases, is an error: a recursive type needs a struct or enum.
5. If the type is a struct or enum, the alias also names its members: `use Color as Hue` allows `Hue::Red`, and
   `use Vec[u32] as Ints` allows `Ints::new()`.
6. Diagnostics and hover show a type under the name of an alias visible in the module where the type is shown
   (aliases without parameters first, then by name), so that messages use the names of the code. Hover on an alias
   shows its declaration and, if it is not visible there, the type it expands to.

### Collisions

Two explicit bindings of the same name in one module are a compile error. This applies to item declarations,
`use` entries, and `ext` entries alike. An exception is importing the *same* item twice, which is allowed and
has no effect. Rename one of the colliding names with `as`:

```oof
use std.io::write
use .log::write                   // error: `write` is already bound
use .log::{ write as log_write }  // ok
```

## Re-exports

A `pub use` declaration makes the names it binds explicitly part of the current module's public interface.
Importers of the current module can then use them as if they were declared there. The implicit module binding of
an item import is never re-exported.

```oof
// src/geo.oof
pub use .geo_impl.point::{ Point, distance }
pub use std.math           // re-exports the module binding `math`

// src/main.oof
use src.geo::{ Point, math }
r := math::PI
```

A re-exported name refers to the original item. `geo::Point` and `point::Point` are the same type. Only public
items can be re-exported. It is a compile error to `pub use` a name that would be inaccessible to importers of the
original module.

## Name resolution

A name used in an expression or type is looked up in this order:

1. local variables and parameters of enclosing blocks, innermost first (see [Blocks](../expr/blocks.md)),
2. generic parameters of the enclosing items,
3. items of the current module and names bound explicitly by `use` or `ext`,
4. implicit module bindings,
5. wildcard-imported names,
6. the *prelude*: the primitive types, the intrinsic traits `Copy` and `Clone`, the comparison traits `Eq` and
   `Ord` with the enum `Ordering` (from `std.cmp`), `Result` with the traits `Fallible` and `FromError` (*since
   0.0.9-preview*), and the functions `replace` and `swap`.

The first step that yields the name decides. For a path `a::b::c`, only `a` is looked up this way. Each following
component is looked up inside the entity named so far: inside a module, its public items (all items if it is the
current module); inside a type, its variants, associated functions, and methods; inside a named [enum
set](enums.md#enum-sets), the variants of its enums.
