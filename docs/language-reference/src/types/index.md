# Types

Every value has a type that is known when the program is compiled. The type decides how the value is stored, what can
be done with it, and what happens when it is assigned to another variable.

```oof
# use std.io
struct Point(i32 x, i32 y)

# u8 main() {
u32 count = 3                         // a number
[i32; 3] sizes = [1, 2, 3]            // an array of three numbers
Point corner = Point(1, 2)            // a struct
(u32, u1) result = (4, true)          // a tuple
?u32 maybe = none                     // a number that may be missing
&Point link = &corner                 // a link to the struct
*mut Point object = new Point(3, 4)   // the owner of a struct on the heap
#     io::println(f"{count} {sizes} {result} {maybe} {link.x} {object.y}")
#     0
# }
```

| Kind | Types | Described in |
|---|---|---|
| primitive | `u0`, `u1`, `char`, integers, floating point numbers, `never` | [Primitive types](primitive.md) |
| sequence | arrays `[T; N]`, growable arrays `[T]`, slices `[]T` | [Arrays and slices](arrays.md) |
| struct, tuple | `Point`, `(A, B)` | [Structs](../items/structs.md), [Tuples](tuples.md) |
| enumeration | `enum` types, results `Result[T, E]` | [Enums](../items/enums.md), [Results](results.md) |
| optional | `?T` | [Optionals](optionals.md) |
| pointer | owners `*T`, links `&T`, raw pointers `#T` | [Owners, links and raw pointers](indirection.md) |
| function | `fn R (A, B)` | [Function types](functions.md) |

Types can have type parameters, such as `Map[K, V]` ([Generics](generics.md)). When a value of one type is accepted
where another one is needed is described under [Conversions](conversions.md).

## Writing types

```ebnf
type           = path [ type_args [ "::" path ] ]   // a named type, with type arguments if it is generic
               | "Self"                              // the type of the surrounding `impl`
               | "[" type ";" const_expr "]"         // array
               | "[" type "]"                        // growable array
               | "[" "]" [ "mut" ] type              // slice
               | "?" type                            // optional
               | "*" [ "mut" ] type                  // owner
               | "&" [ "mut" ] type                  // link
               | "#" [ "mut" | "own" ] type          // raw pointer
               | "(" type "," type { "," type } [ "," ] ")"                    // tuple
               | "(" type identifier "," type identifier { "," type identifier } [ "," ] ")"    // tuple with names
               | [ "unsafe" ] "fn" [ type ] "(" [ type { "," type } [ "," ] ] ")" [ error_clause ]
               | "sync" type ;                       // shared storage, after `*`, `&` or `mut` only
type_args      = "[" type { "," type } [ "," ] "]" ;
```

The parts of a type are written from the outside in: `?&[u8; 4]` is an optional link to an array of four `u8`. `(T)` is
the same as `T`. The `error_clause` of a function type is described under
[Error handling](../errors.md#function-pointers), `sync` under [Shared variables](../concurrency.md#shared-variables).

## Copy types and move types

What does `b := a` do to `a`? That depends on the type:

- A value of a **copy type** is copied, and `a` stays usable. These are small values such as numbers.
- A value of a **move type** moves to `b`, and `a` cannot be used any more. These are values that are responsible for
  something, such as a heap object: with two copies, nobody would know which one has to free it.

```oof,error
# use std.io
# u8 main() {
n := 5
m := n                       // copies
io::println(f"{n} {m}")

names := new ["Ada", "Alan"]
others := names              // moves
io::println(f"{others}")
io::println(f"{names}")      // error: `names` has moved to `others`
#     0
# }
```

| Copy types | Move types |
|---|---|
| all primitive types | owners `*T` |
| links, slices, function pointers | growable arrays `[T]` |
| raw pointers `#T`, `#mut T` | owning raw pointers `#own T` |
| structs and enums whose fields can all be copied | structs and enums with another field or a destructor, and those declared `@affine` or `@linear` |
| arrays, optionals, tuples and results of copy types | arrays, optionals, tuples and results of move types |

[Copy, move and clone](../ownership/copy-move.md) describes both in detail.

## Type equality

Two types are equal if they are built in the same way from equal parts. Structs and enums are different types if they
are declared separately, even if their fields are the same.
