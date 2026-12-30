# Modules and `use`

A larger program is divided into several files. Each file is a *module*, and `use` makes the public items of one
module available in another.

The file `geometry.oof`:

```oof,file=geometry.oof
@copy
pub struct Point(pub f64 x, pub f64 y)

pub f64 distance(Point a, Point b) {
    dx := a.x - b.x
    dy := a.y - b.y
    (dx * dx + dy * dy).sqrt()
}
```

The file `main.oof` next to it:

```oof
use std.io                                       // a module of the standard library
use src.geometry::{ Point, distance }            // two items of our own module

u8 main() {
    io::println(f"{distance(Point(0.0, 0.0), Point(3.0, 4.0))}")
    0
}
```

```text
5
```

## Modules

- A module is a file with the extension `.oof`. The file name without the extension is the name of the module, so it
  must be an identifier and no keyword.
- Directories group modules. A directory is not a module itself.
- The file that is given to the compiler is the *root module*. Its directory is the *source root*, written `src` in
  paths.
- The program consists of the root module and all modules that it reaches through `use` and `ext`.
- Each file is one module and is compiled once, however many modules import it.

## Module paths

A module path names a file. Its parts are separated by dots:

```ebnf
module_path = root "." identifier { "." identifier }
            | "." identifier { "." identifier } ;
root        = "src" | "std" | "sal" | "cix" | "dep" ;
```

The first part says where to look, the parts in the middle are directories, and the last one is the file:

| Path starts with | Looks in |
|---|---|
| `src` | the source root, that is, the directory of the root module |
| `.` | the directory of the current module |
| `std` | the [standard library](../stdlib/index.md) |
| `dep` | the libraries the program depends on ([Dependencies](#dependencies)) |
| `sal` | the layer of the library that talks to the operating system ([`sal`](../stdlib/sal.md)) |
| `cix` | functions that the compiler itself provides ([`cix`](../stdlib/cix.md)) |

For example, in the file `src/net/http.oof`:

| Declaration | File |
|---|---|
| `use .header` | `src/net/header.oof` |
| `use .util.base64` | `src/net/util/base64.oof` |
| `use src.app.config` | `src/app/config.oof` |
| `use dep.tui.widgets` | `src/widgets.oof` of the library `tui` |

There is no path to the parent directory; use a path that starts with `src` instead. The words in the table have their
meaning only at the start of a module path; elsewhere they are ordinary names.

## `use` declarations

```ebnf
use_decl     = "use" module_path [ "as" identifier ] terminator
             | "use" module_path "::" import_tail terminator
             | "use" named_type terminator ;                   (* a type alias *)
named_type   = type "as" identifier [ generic_params ] ;
import_tail  = import_entry
             | "{" import_entry { "," import_entry } [ "," ] "}"
             | "*" ;
import_entry = identifier { "::" identifier } [ "as" identifier ] ;
```

A `use` declaration makes names known in the whole module, as if the module had declared them itself. It ends at the
end of the line or with `;`.

### Importing a module

`use std.io` makes the module known as `io`, its last part. Its items are then named with `::`. With `as`, the module
gets another name:

```oof
use std.io
use std.time as clock

u8 main() {
    start := clock::Instant::now()
    io::println("hello")
    if start.elapsed().as_secs() < 60 { 0 } else { 1 }
}
```

### Importing items

`use std.io::println` makes the item known by its own name, so that it can be written without the module. Several items
are listed in braces, and each can get another name:

```oof
use std.io::{ println, readln as ask }

u8 main() {
    name := ask("Your name? ")
    println(f"Hello, {name}")
    0
}
```

```text
Your name? Hello, Ada
```

- Types, functions, traits, global variables and re-exported names can be imported. Importing a function imports all
  its [overloads](functions.md#overloading) that are public.
- Variants of an enum and functions of a type cannot be imported by themselves. They are named through their type,
  such as `Color::Red`.
- Importing an item does not import the module. If both are needed, write both declarations.
- A path of several names is only allowed for a type that is
  [declared inside a struct](structs.md#types-declared-inside-a-struct): `use src.lexer::LexerErr::Kind`.

### Wildcard imports

`use std.math::*` imports all public items of a module, but not the name of the module. These names are weaker than all
others: if the module declares or imports the same name itself, that one is meant.

```oof
use std.io
use std.math::*

f64 E = 2.7                                   // hides `E` of `std.math`

u8 main() {
    io::println(f"{E} {PI > 3.14}")
    0
}
```

```text
2.7 true
```

If two wildcard imports bring different items with the same name, using that name is an error. Not using it is fine.

### Collisions

A name can have only one meaning in a module. If a module `log.oof` has a function `write`,

```oof,file=log.oof
pub u0 write([]char s) { discard s }
```

then importing it collides with a function of the same name:

```oof,error
use src.log::write                      // error: this module declares `write` itself
u0 write(u32 n) { discard n }
```

`as` solves this: `use src.log::write as write_log`. Importing the same item twice has no effect.

### Type aliases

`use T as Name` gives a type another name. This is useful for long types:

```oof
use std.io
use [[f64]] as Matrix
use fn u32 (u32) as Operation

u32 apply_twice(Operation f, u32 x) { f(f(x)) }

u8 main() {
    Matrix m = [[1.0, 0.0], [0.0, 1.0]]
    [[f64]] same = m                          // the same type
    io::println(f"{same.len} {apply_twice((x) => x * 3, 2)}")
    0
}
```

```text
2 18
```

The alias and its type are the same type. To make a new type that cannot be mixed up with the old one, use
[`ext`](ext.md).

An alias may have type parameters, in brackets after its name:

```oof
use [T] as List[T]
use List[List[f64]] as Grid
use (A, B) as Pair[A, B]

pub Pair[usize, usize] size(&Grid g) {
    (g.len, if g.len == 0 { 0 } else { g[0].len })
}
```

1. If the path after `use` starts with `.` or with one of the words `src`, `std`, `sal`, `cix` and `dep` and a dot, it
   names a module. Everything else is a type.
2. An alias is an item: its name must be free, and `pub use T as Name` exports it.
3. A type parameter must be a new name and must occur in the type. A generic alias is always given all its arguments.
4. An alias may use other aliases, but not itself, not even through others. A recursive type needs a struct or an
   enum.
5. An alias can stand wherever the name of its type can, also in calls, patterns and paths. After `use Color as Hue`
   there is `Hue::Red`, after `use Pair[u32] as Two` the call `Two(1, 2)` makes a `Pair[u32]`, and after
   `use u32 as Word` there is `Word::MAX`.
6. Messages of the compiler show a type by the name of the alias if the module knows one.

## Re-exports

`pub use` imports names and exports them again. This way a module can offer a tidy front for several others.

The file `shapes/circle.oof`:

```oof,file=shapes/circle.oof
pub struct Circle(pub f64 radius)
```

The file `shapes.oof`:

```oof,file=shapes.oof
pub use src.shapes.circle::Circle
pub use std.math                         // a whole module can be re-exported as well
```

The file `main.oof`:

```oof
use std.io
use src.shapes::{ Circle, math }

u8 main() {
    c := Circle(1.0)
    io::println(f"{math::PI * c.radius > 3.1}")
    0
}
```

```text
true
```

A re-exported name means the original item: `shapes::Circle` and `circle::Circle` are the same type. Only public
items can be re-exported.

## Dependencies

A program can use *libraries*: packages of modules in a directory of their own, usually fetched from a git repository
by the build tool `poof` ([`poof add`](../../../poof-reference/book/dependencies.html)). In paths, a library is named
`dep` and its name:

```oof,item
use dep.tui                        // the root module of the library, tui/src/lib.oof
use dep.tui.widgets::{ Block }     // its module tui/src/widgets.oof
```

A library is a directory with a `poof.toml` that says `kind = "lib"`, and its modules in `src/`:

```console
tui/
  poof.toml         [package] name = "tui", kind = "lib"
  src/lib.oof       dep.tui
  src/widgets.oof   dep.tui.widgets
  src/style/x.oof   dep.tui.style.x
```

- In a library, the modules name each other as in a program: with `.` or with `src`, which means the library's own
  directory `src/`.
- Every package uses only the dependencies that its own `poof.toml` lists, not those of its dependencies.
- The code of a library is compiled and checked together with the program. Its runtime checks appear in the
  [report](../hbc/report.md); its tests do not run with those of the program.

`poof` tells the compiler where the libraries are. Without `poof`, the option `--dep tui=<dir>` of `oofc` does
([options](../../../compiler-reference/book/options.html)).

## Name resolution

When a name is used, the compiler looks for its meaning in this order and takes the first one it finds:

1. local variables and parameters, from the innermost [block](../expr/blocks.md) outwards,
2. type parameters of the surrounding function or type,
3. items of the module, and names imported by `use` and `ext`,
4. names from wildcard imports,
5. the *prelude*: names that every module knows without importing them. These are the primitive types, `Result`, the
   functions `replace` and `swap`, and the traits `Copy`, `Affine`, `Clone`, `Eq`, `Ord` (with its enum `Ordering`),
   `Fmt`, `Read`, `Write`, `Fallible`, `FromError`, `Index`, `IndexMut` and those of
   [iterators](../expr/control-flow.md#iterators).

In a path such as `a::b::c`, only `a` is looked up this way. Each further name is looked up in what the path names so
far: in a module its public items, in a type its functions, constants and variants.
