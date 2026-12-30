# `ext`

`ext` makes a new type out of an existing one. The new type is stored in the same way and has the same functions, but it
cannot be mixed up with the old one. In this program, metres and seconds are both numbers, and adding them is an error:

```oof
use std.io

ext u64 as Meters
ext u64 as Seconds

impl Fmt for Meters {
    u0 .fmt(&mut Formatter out) { out.write(f"{*this as u64} m") }
}

u8 main() {
    Meters way = 100
    Seconds time = 9
    io::println(f"{way + way} in {time}")        // `way + time` is an error
    0
}
```

```text
200 m in 9
```

It has two uses:

- values of a common type, such as numbers or text, get a type of their own, and
- a type of another module gets more functions, or an implementation of a trait, which would otherwise not be allowed
  ([the orphan rule](traits.md#the-orphan-rule)).

If you want only a shorter name for the same type, use a [type alias](modules.md#type-aliases).

```ebnf
ext_decl  = { attribute } [ "pub" ] "ext" module_path "::" ext_tail terminator
          | { attribute } [ "pub" ] "ext" type "as" identifier [ generic_params ] terminator ;
ext_tail  = ext_entry
          | "{" ext_entry { "," ext_entry } [ "," ] "}" ;
ext_entry = { attribute } identifier [ "as" identifier ] ;
```

A value of the new type is made by calling its name with a value of the original type: `Meters(100)`.

## Rules

1. `ext T as Name` makes the type `Name` from any type `T`.
2. `ext std.time::Instant as Stamp` makes it from a public struct or enum of another module. Several can be listed in
   braces: `ext std.time::{ Instant as Stamp, Duration }`. Without `as`, the new type has the old name. The module is not
   imported by this.
3. The new name must be free in the module ([Collisions](modules.md#collisions)). `pub ext` makes the new type public.
4. The new type can have type parameters: `ext [T] as Stack[T]`. Each of them must occur in the type.
5. The type cannot contain the new type: `ext ?*Rope as Rope` is an error. A recursive type needs a struct or an enum.

```oof
use std.io

struct Node(u32 value)

ext [T] as Stack[T]                              // Stack[u32], Stack[char], ..
ext *mut Node as Handle                          // an owner of its own type

impl Stack[T] {
    pub Self empty() { Self(new [T]) }
    pub u0 mut.put(T x) { this.push(x) }         // `push` of the growable array
}

u8 main() {
    mut s := Stack[u32]::empty()
    s.put(4)
    s.put(5)
    h := Handle(new Node(1))
    h.value += 1
    io::println(f"{s.len} {s[1]} {h.value}")
    0
}
```

```text
2 5 2
```

## The new type

Let `N` be the new type and `S` the type it is made from.

1. **Different types.** `N` and `S` are different, and so are two new types made from the same `S`.
2. **Same content.** A value of `N` has the size, the fields and the elements of `S`. Private fields stay private to the
   module of `S`. If `S` is an enum, `N` has the same variants: after `ext Color as Hue` there is `Hue::Red`.
3. **Same kind.** `N` is copied, moved or linear exactly as `S` is, and has its destructor.
4. **Same functions.** The methods and constructors of `S` work for `N`, and `N` implements every trait that `S`
   implements. In the signatures of these functions, `Self` still means `S`: `Stamp::now()` gives an `Instant`.
5. **More functions.** The module can write `impl` blocks for `N`. If it implements a trait that `S` implements too,
   as `Fmt` above, its own implementation is used for `N`. That holds wherever `N` is a part of a type (an element of
   an array, a field of a struct declared `@impl(Fmt)`). A constructor `init` is not possible; use an associated
   function. Neither is a destructor `drop`: a value of `N` ends with the destructor of `S`.
6. **No way back.** An implementation of a trait for `N` replaces that of `S`, even if it has bounds that some type
   arguments do not satisfy: `N` does not implement the trait for these. A method call, an operator, an f-string, a loop
   or a derived implementation that needs the trait is an error then. It never uses the implementation of `S`.
7. **Operators.** If `S` is a primitive type, its operators work on two values of `N` and give an `N`; comparisons
   give a `u1`. Literals can be used as values of `N`.

```oof,error
trait Show { u0 .show() }
trait Short { }
impl Short for u8 { }

struct Pair[T: Copy](T a, T b)
impl Show for Pair[T: Copy] { u0 .show() { } }

ext Pair[T] as Point[T: Copy]
impl Show for Point[T: Copy + Short] { u0 .show() { } }

pub u0 examples() {
    Point(1u8, 2u8).show()                       // the implementation for `Point`
    Point(1u32, 2u32).show()                     // error: `u32` does not implement `Short`
}
```

## Conversions

Whether a value of `N` can be converted to `S` and back depends on the attribute:

| Declaration | Conversion between `S` and `N` |
|---|---|
| `ext S as N` | with `N(x)` or `as`, only in the module that declares `N` |
| `@explicit ext S as N` | with `N(x)` or `as`, everywhere |
| `@implicit ext S as N` | by itself, wherever the other type is expected |

An attribute on an entry in braces overrides the one before `ext`.

```oof,error
@explicit ext u64 as Meters

pub u0 examples() {
    m := Meters(5)
    u64 raw = m as u64                           // fine
    n := Meters(raw)                             // fine, the same as `raw as Meters`
    u64 bad = m                                  // error: write `m as u64`
    discard (n, bad)
}
```

With `@implicit`, every value that converts implicitly to `S` also converts to `N`:

```oof
use std.io

@implicit ext []char as Name

u0 greet(Name n) { io::println(f"hello, {n}") }

u8 main() {
    [char] typed = "Bob"
    greet("Ada")                             // a string literal is a `[]char`
    greet(typed)                             // a growable array converts to `[]char`
    0
}
```

```text
hello, Ada
hello, Bob
```

`N(x)` converts one value `x` of the type `S`:

```oof
use std.io
use std.fs

@explicit ext u64 as Meters
@explicit ext [T] as Stack[T]

Meters LAP = Meters(400)

u8 main() {
    [u32] numbers = [1, 2, 3]
    s := Stack(numbers)                      // a `Stack[u32]`
    io::println(f"{LAP as u64} {s.len} {fs::Path("photos").join("dog.jpg")}")
    0
}
```

```text
400 3 photos/dog.jpg
```

- The argument is checked like that of a function with a parameter of the type `S`: a literal takes this type, and a
  `[char]` converts to a `[]char`.
- The type arguments of a generic type are inferred, or written as in `Stack[u32](..)`.
- If `S` is a struct or an enum, `N(..)` takes the arguments of the constructors of `S` instead: after
  `ext src.shapes::Point as Dot`, `Dot(1, 2)` makes a point. Convert a value of `S` with `p as Dot`.

For all conversions:

- A conversion does not change the value and costs nothing. If the type is not a copy type, the value is moved.
- Only values are converted, not links: a `&N` is not a `&S`. Convert the value first and link to the result.

Without an attribute, the module that declares the type decides how its values are made. Others can use only literals and
the functions that the module offers. The file `length.oof`:

```oof,file=length.oof
pub ext u64 as Meters

impl Meters {
    pub Self kilometers(u64 n) { Meters(n * 1000) }
    pub u64 .count() { *this as u64 }
}
```

The file `main.oof`:

```oof
use std.io
use src.length::Meters

u8 main() {
    io::println(f"{Meters::kilometers(3).count()}")
    0
}
```

```text
3000
```
