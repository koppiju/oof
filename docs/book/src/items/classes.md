# Classes

A class is a nominal product type like a [struct](structs.md), but with *move semantics*: assigning or passing a
class value moves it, and the source is no longer usable (see [Copy, move and clone](../ownership/copy-move.md)).
A class can therefore own memory and other resources: its fields may be owners, growable arrays, other classes,
promises and other move types, and it may have a destructor.

```text
class_decl = "class" identifier [ generic_params ]
             "(" [ field { "," field } [ "," ] ] ")" ;
```

The field list is written exactly like that of a struct. Class declarations can be preceded by the attribute `@impl`.
Classes are constructed like structs: with the field-wise constructor or a
[user-defined constructor](structs.md#user-defined-constructors) `Self init(..)`, whose visibility rules are in
[Visibility](visibility.md#construction).

```oof
class Node(
    i32       value,
    ?*Node    next,          // an owner: only a class may hold one
)

pub class Person(
    pub [char] name,
    pub u16     age,
    ?&Person    partner,     // private field
)

class Ticket(u32 id)      // a class whose fields are all copy types is still moved
```

## Choosing between struct and class

| | `struct` | `class` |
|---|---|---|
| transfer | copied | moved |
| field types | copy types only | any type except `u0` |
| destructor | not allowed | allowed |
| `Copy` / `Clone` | always both | `Clone` with `@impl(Clone)` or an `impl Clone` |
| type parameters | implicitly bounded by `Copy` | no implicit bound |

A struct is the right choice for plain data (points, colors, small records of numbers and links). Everything that
owns something, or whose values must not be duplicated (a handle, a ticket, a unique id), is a class.

## Rules

1. The rules of [structs](structs.md#rules) on field names, `u0` fields, self-containment and visibility apply
   unchanged. Self-containment through an owner (`?*Node` above) is allowed, because an owner stores only a pointer.
2. Any type except `u0` may be the type of a field.
3. A class is never a copy type. `impl Copy` and `@impl(Copy)` are compile errors.
4. A class can have a destructor, the associated function `u0 drop(Self self)` in an inherent impl
   (see [Object lifecycle](../ownership/lifecycle.md#destructors)).
5. Field access, the field-wise constructor, user-defined and implicit constructors, and the layout are the same as
   for structs (see [Structs](structs.md#layout)).

## Attributes

### `@impl`

`@impl(Trait, ...)` asks the compiler to implement the listed traits for the class (see
[Traits](traits.md#compiler-implemented-traits)). Currently the compiler can implement `Clone`:
`@impl(Clone)` synthesizes a field-wise clone, `Self .clone()` returning `Self(f1.clone(), ..., fn.clone())`. It is
allowed only if every field type is a copy type or implements `Clone`; otherwise the compiler reports each
offending field. An owner `*T` and a growable array `[T]` are `Clone` if `T` is (cloning allocates new storage).

```oof
@impl(Clone)
class Tree(i32 value, ?*Tree left, ?*Tree right, [i32] tags)

class Handle(i32 fd)
@impl(Clone)
class Pair(Handle a, Handle b)   // error: field `a` of type `Handle` does not implement `Clone`
```

A class that declares `@impl(Clone)` cannot also implement `Clone` with an `impl` block.
