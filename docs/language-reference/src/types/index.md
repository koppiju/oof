# Types

Every value and every place in oof has a type that is known at compile time.

```text
type           = path [ type_args ]                 // named type (incl. primitive types), optional type arguments
               | "Self"
               | "[" type ";" const_expr "]"         // array
               | "?" type                            // optional
               | "*" type                            // owner
               | "*" "[" type "]"                    // growable array (owned buffer)
               | "&" [ "mut" ] type                  // link
               | "&" [ "mut" ] "[" type "]"          // slice link
               | "#" [ "mut" | "own" ] type          // raw pointer (`#own T`: owning, since 0.0.7)
               | [ "unsafe" ] "fn" [ type ] "(" [ type { "," type } [ "," ] ] ")" [ error_clause ]
                                                    // function pointer
               | "(" type "," type { "," type } [ "," ] ")"   // tuple (since 0.0.9); `(T)` is `T`
               | "smu" type ;                       // shared-mutable storage, see Concurrency
type_args      = "[" type { "," type } [ "," ] "]" ;
primitive_type = "u0" | "u1" | "char" | "u8" | "u16" | "u32" | "u64" | "usize"
               | "i8" | "i16" | "i32" | "i64" | "isize" | "f32" | "f64" | "never" ;
```

The names of the primitive types are predeclared identifiers, not keywords (see
[Identifiers and keywords](../lexical/keywords.md)); syntactically they are paths. `[T]` on its own is not a type:
a sequence of elements is either a slice `[]T` or a growable array `[T]`. The token `&&` in a type stands for
two `&`: `&&T` is `&(&T)`. `error_clause` is defined in [Functions](../items/functions.md); the return type of a
function pointer type may be omitted and is then `u0` ([Function types](functions.md)).

Types are grouped into the following kinds:

| Kind | Types | Described in |
|---|---|---|
| primitive | `u0`, `u1`, `char`, integers, floats | [Primitive types](primitive.md) |
| aggregate | structs, arrays `[T; N]`, tuples `(A, B)` | [Structs](../items/structs.md), [Arrays and slices](arrays.md), [Tuples](tuples.md) |
| enumeration | `enum` types | [Enums](../items/enums.md) |
| optional | `?T` | [Optionals](optionals.md) |
| indirection | owners `*T`, links `&T`, slices `[]T`, buffers `[T]`, raw pointers `#T` | [Owners, links and raw pointers](indirection.md) |
| function | `fn R (A, B)` | [Function types](functions.md) |

## Copy types and move types

Every type is either a *copy type* or a *move type*. Values of copy types are duplicated bit by bit when they are
assigned, passed or returned; the source stays usable. Values of move types are moved: the source becomes unusable
(or `none`, for optionals; see [Copy, move and clone](../ownership/copy-move.md)).

The copy types are: all primitive types except `u0`, links `&T` / `&mut T` and slice links, raw pointers, function
pointers, arrays and optionals of copy types, and the structs and enums declared `@copy` (*since 0.0.5*; before, every
struct and every enum with copy payloads was a copy type).
All other types — in particular owners `*T`, buffers `[T]`, structs and enums declared without `@copy`, and every type containing one — are move types.

## Type equality

Two types are equal if they are built by the same constructors from equal components. Struct and enum types are
nominal: two declarations always denote different types, even if their fields are identical.
