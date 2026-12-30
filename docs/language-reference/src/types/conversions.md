# Conversions

A value of one type can become a value of another one in two ways: *implicitly*, by just writing it where the other type
is expected, or *explicitly* with `as`. Implicit conversions never lose information.

```oof
# use std.io
# u8 main() {
u8 small = 200
u32 large = small               // implicit: every `u8` is also a `u32`
u8 low = 300u32 as u8           // explicit: keeps the lowest 8 bits
f64 ratio = large as f64 / 3.0
io::println(f"{large} {low} {ratio:.2}")
#     0
# }
```

```text
200 44 66.67
```

## Implicit conversions

A type is *expected* where it is known what is needed: in a declaration with a type, an assignment, an argument, a
result, a field, an element of an array with a known type, or an operand whose other operand fixes the type. There,
exactly these conversions apply. At most one is applied to a value; they are not chained.

**Numbers**

| From | To |
|---|---|
| `u8`, `u16`, `u32` | every larger unsigned or signed integer type |
| `i8`, `i16`, `i32` | every larger signed integer type |
| `u8`, `u16`, `i8`, `i16` | `f32`, `f64` |
| `u32`, `i32` | `f64` |
| `f32` | `f64` |
| an integer literal without a suffix | every integer or floating point type that holds the value exactly |
| a floating point literal without a suffix | `f32`, `f64` |

A `u32` does not convert to an `f32`, and a 64-bit integer to no floating point type, because the value may have to be
rounded.

**Pointers**

| From | To | Note |
|---|---|---|
| `&mut T` | `&T` | |
| `*mut T` | `*T` | [freezes](indirection.md#frozen-values) the object |
| `*T`, `*mut T` | `&T` | a link to the object |
| `*mut T` that is not frozen | `&mut T` | |
| `#own T`, `#mut T` | `#mut T`, `#T` | a copy of the address, never to a stronger pointer |
| `&mut sync T` | `&sync T` | [shared storage](../concurrency.md#shared-variables) |

The same conversions of links and owners apply inside an optional: `?*mut T` to `?*T`, `?&mut T` to `?&T`, `?*T` to
`?&T`. Inside of other types they do not: a `[*mut T]` is not a `[*T]`.

**Sequences and text**

| From | To | Note |
|---|---|---|
| `[T; N]`, `[T]`, and links to them | `[]T` | a slice of [all elements](#whole-arrays-as-slices) |
| `&mut [T; N]`, `&mut [T]` | `[]mut T` | |
| `[]mut T` | `[]T` | |
| `[T; N]`, and links to one with elements that can be copied | `[T]` | a [new growable array](#growable-arrays) |
| a string literal | `[]char`, `[char]` | |
| an f-string | `[char]`, `[]char`, `&[char]` | the text, see [Formatting](../expr/format.md) |

**Values in other values**

| From | To | Note |
|---|---|---|
| `T` | `?T` | `some(..)` |
| `T` | `Result[T, E]` | `Ok(..)`, see [Results](results.md) |
| an enum, an enum set | a larger [enum set](../items/enums.md#enum-sets) or [union enum](../items/enums.md#union-enums) | |
| an `@implicit` [`ext`](../items/ext.md) type | the type it is made of, and back | |
| a tuple with names, `(T x, U y)` | the tuple without names, `(T, U)`, and back | see [Names](tuples.md#names) |
| `P` | a type with an [`@implicit` constructor](#implicit-constructors) for `P` | calls the constructor |

If a link or slice is made of a value that is stored nowhere, such as the result of a call, the value is kept in a
[temporary](../expr/index.md#places-and-values).

### Whole arrays as slices

A function that takes a slice can be given a whole array. If the function only reads the elements, just write the
array. If it may change them, write `&mut`, so that the call shows it:

```oof,error
u32 total([]u32 xs) { mut s := 0u32; for x in xs { s += x }; s }
u0 clear([]mut u32 xs) { for i in 0..xs.len { xs[i] = 0 } }

u8 main() {
    mut [u32; 4] week = [3, 1, 4, 1]
    a := total(week)             // the same as `total(&week)`
    b := total(week[1..])        // a part of it
    clear(&mut week)
    clear(week)                  // error: write `&mut week`
    (a + b) as u8
}
```

### Growable arrays

Where a growable array `[T]` is expected, an array, a string literal or an f-string becomes a new growable array. Its
elements are moved there, or copied if they come from a link:

```oof
use std.io
use std.collections::{ Map }

[char] label(u32 n) { f"item {n}" }        // the text of the f-string is returned

u8 main() {
    mut names := Map[u32, [char]]()
    discard names.insert(0, "Ada")         // copies the literal into a new `[char]`
    [u8] bytes = [1, 2, 3]
    io::println(f"{label(7)} {names.get(&0)?!} {bytes}")
    0
}
```

```text
item 7 Ada [1, 2, 3]
```

- A slice `[]T` or a link `&[T]` does *not* convert, because it can have any length, and copying it may be expensive.
  Copy it with `s.to_array()`, or `s.copy()` for text.
- `x := "abc"` does not convert, since no type is expected: `x` is a link to the literal.
- If several functions of the same name fit, one that takes a slice is preferred.
- The conversion allocates memory, so it is an error in a [`@noalloc`](../items/capabilities.md) function.

## Implicit constructors

A type of your own can say which values convert to it. For this, it marks a
[constructor](../items/structs.md#constructors) with one parameter `@implicit`:

```oof
use std.io

@copy
struct Celsius(f64 degrees)

impl Celsius {
    @implicit
    pub Self init(f64 degrees) { Self(degrees) }
}

u0 heat_to(Celsius target) { io::println(f"heating to {target.degrees}") }

u8 main() {
    Celsius room = 21.5              // calls `Celsius(21.5)`
    heat_to(room)
    heat_to(23.0)
    0
}
```

```text
heating to 21.5
heating to 23
```

The collections of the library use this: `Set[T]` has an implicit constructor for a `[T]`, which makes
[collection literals](arrays.md#collection-literals) possible.

| Where | Converts? | Example |
|---|---|---|
| declaration with a type, assignment | yes | `Celsius c = 21.5` |
| argument, field, result | yes | `heat_to(23.0)` |
| element of an array with a known type | yes | `[Celsius; 2] two = [1.0, 2.0]` |
| branch of an `if` or `match` with a known type | yes | `Celsius c = if hot { 30.0 } else { 18.0 }` |
| declaration without a type | no | `x := 21.5` is an `f64` |
| operand of an operator | no | write `c == Celsius(21.5)` |
| inferring type arguments | no | |

The rules:

1. An implicit constructor is an `init` of a struct or enum with exactly one parameter. It has no type parameters of
   its own, cannot fail, is not `unsafe` and has no precondition, because the reader does not see the call.
2. The value must already have the type of the parameter. An `f32` does not first become an `f64` and then a
   `Celsius`. Only literals and [collecting loops](../expr/control-flow.md#collecting-loops) take the type of the
   parameter directly.
3. The constructor must be visible: without `pub`, it converts only in its own module.
4. There must be only one way. If several constructors fit, it is an error, and you call the one you mean: `T(x)`. One
   exception: an integer literal prefers a constructor for integers to one for floating point numbers, and a string
   literal one for `[]char` to one for `[char]`.
5. The value is moved into the constructor, or copied, as in a written call.

## Unifying branches

The branches of an `if` or `match` and the elements of an array must have one type. If a type is expected, each of
them is converted to it. Otherwise, the first one decides, to whose type all the others convert. String literals of
different lengths meet in `[]char`: `if c { "yes" } else { "no" }`.

## Explicit conversions

`e as T` does everything that an implicit conversion does, and in addition:

| From | To | Result |
|---|---|---|
| integer | integer | the lowest bits; a smaller type cuts the value off |
| floating point number | integer | rounded toward zero; the largest or smallest value if it does not fit, 0 for `NaN` |
| integer | floating point number | rounded to the nearest number |
| `char` | `u8`, and back | the byte |
| `u1` | integer | 0 or 1 |
| enum without payloads | integer | its number |
| `&T`, `&mut T` | `#T`, `#mut T` | the address |
| `&[T; N]` | `#T` | the address of the first element: `"text" as #char` |
| raw pointer | raw pointer of any type, `usize` | the same address |
| tuple | a tuple with the same element types and other names | [names the elements](tuples.md#names) by their position |
| [`ext`](../items/ext.md) type | the type it is made of, and back | allowed where the `ext` type permits it |

```oof
# use std.io
# u8 main() {
big := 300
io::println(f"{big as u8} {-1i32 as u32}")
io::println(f"{3.9 as i32} {-3.9 as i32} {1e10 as i32}")
io::println(f"{'a' as u8} {97u8 as char} {true as u8}")
#     0
# }
```

```text
44 4294967295
3 -3 2147483647
97 a 1
```

`as` never fails. That is why there is no conversion from an integer to an enum: the number may stand for no variant.
Use a `match` instead.
