# `ext`

`ext` creates a new nominal type in the current module that has the same representation as an existing type.
The new type inherits the functions and trait implementations of the existing one, and it can be given more.
`ext` is the way to add an inherent impl or a foreign trait to a type declared elsewhere (see
[the orphan rule](traits.md#the-orphan-rule)), and to give values of a common type a type of their own
(`ext u64 as Meters`).

The keyword was spelled `extend` before 0.0.7. The old spelling is an error whose quick fix writes `ext`.
*Since 0.0.7*, the type can be any type expression, not only a type of another module or a primitive type.

```text
ext_decl   = "ext" module_path "::" ext_tail terminator
           | "ext" named_type terminator ;              // named_type: see Modules and use
ext_tail   = ext_entry
           | "{" ext_entry { "," ext_entry } [ "," ] "}" ;
ext_entry  = { attribute } identifier [ "as" identifier ] ;
```

The attributes allowed on an `ext` declaration and on its entries are `@implicit` and `@explicit`. An attribute
written before `ext` applies to every entry, and one written on an entry applies only to that entry (it wins over
the one of the declaration). `@implicit` and `@explicit` exclude each other.

```oof
ext std.time::Instant as Stamp                // new type Stamp
pub ext std.io::{ Path, File as Log }         // new types Path and Log, re-exported
@implicit ext std.string::String as Str       // implicitly convertible to and from String
ext u64 as Meters                             // a distinct integer type
@explicit ext [u8] as Bytes                   // a growable array of its own, converted with `as`
ext *mut Node as Handle                       // an owner of its own
ext [T] as Stack[T]                           // generic: Stack[u32], Stack[Point], ..
```

## Rules

1. `ext <type> as Name` makes a new type from any type. A declaration starting with a module path
   (`.`, `src.`, `std.`) extends structs and enums of that module instead: each entry names a public struct or enum
   of the module at `module_path`. Functions, globals, traits, and modules cannot be extended.
2. An entry `X` binds the new type under the name `X`. An entry `X as Y` binds it under `Y`. The new names are items:
   they follow the collision rules of [`use`](modules.md#collisions), cannot be the names of primitive types and
   cannot be reused by local variables or parameters (names are never shadowed).
3. Wildcards (`::*`) and paths inside braces are not allowed.
4. `pub ext` makes the new types public.
5. The source module is not imported by `ext`. If the original type is needed as well, import it with `use`.
6. **Parameters.** Names in brackets after the new name are its type parameters (`ext [T] as Stack[T]`), as for
   [type aliases](modules.md#type-aliases): names that denote nothing visible, each occurring in the type. An entry
   of a generic struct or enum takes its parameters (`ext .geo::Pair` gives `Pair[A, B]`).
7. **No recursion.** The representation cannot contain the new type itself (`ext ?*Rope as Rope` is an error),
   since the new type *is* its representation. A recursive type needs a struct or enum.

## The new type

Let `N` be the type created from `S` (its *representation*). Then:

1. **Distinct.** `N` and `S` are different types, and two `ext` types of the same type are different from each other.
   Values of one type are not values of the other (but see [Conversions](#conversions)).
2. **Same representation.** `N` has the size, alignment, and layout of `S`. The members of a value of `N` are those of
   its representation: the fields of a struct (with their visibility: a field that is private in `S` is accessible only
   in `S`'s module), the elements and `len` of an array, a growable array or a slice, the target of an owner.
   If `S` is an enum, its variants are named through `N` and give values of `N`: `ext .geo::Color as Hue` gives
   `Hue::Red`. A value of `N` is matched by the patterns of `S` (`match hue { Red => .. }`).
3. **Copy and move.** `N` is a copy type exactly if `S` is, and an affine or linear type exactly if `S` is.
4. **Inherited functions.** The methods of `S` apply to values of `N` (on the representation), and every trait impl of
   `S`, including the ones the language provides (`Fmt`, `Eq`, `Ord` and `Clone` of primitive types), also applies to
   `N`. The functions of `S` keep their signatures: `Self` in them stays `S`, so `Instant now()` and a method returning
   `Self` return an `S`. The associated functions of `S` are reached through `N` (`Stamp::now()`) after those of `N`.
5. **Construction.** `N` inherits the constructors of `S` that are visible in the extending module: `Pixel(1, 2)` for
   `ext Point as Pixel` gives a `Pixel`. The private fields of `S` stay protected: the extending module cannot create
   values of `N` in a way that it could not use to create values of `S`.
6. **Destruction.** `N` has the destructor of `S`, with the same visibility and the same `@implicit` status.
7. **New impls.** The extending module may declare inherent impls of `N` and implement traits for it
   (`N` counts as declared in this module for [the orphan rule](traits.md#the-orphan-rule)). An impl of a generic
   `ext` type may be for some instances only (`impl Stack[u32]`, as for structs). A trait impl for `N` of a trait that
   `S` already implements replaces the inherited implementation of that trait for `N` as a whole, also in generic code
   (`show[T: Fmt](T x)` formats a `Meters` with the impl of `Meters`).
8. **Primitive types.** The extension of a primitive type supports the operators of the primitive type when both
   operands have type `N`. The result has type `N`, except for comparisons, which yield `u1`. Untyped literals
   convert to `N` as they would convert to the primitive type.
9. **Owners.** The mutability of an owner is part of the representation: `ext *mut Node as Handle` gives mutable access
   to the target, `ext *Node as View` read-only access. The implicit conversions of `S` (such as freezing `*mut T` to
   `*T`) do not apply to `N`.

```oof
ext u64 as Meters
ext u64 as Seconds

Meters  d = 100
Seconds t = 9
e := d + d             // ok: Meters
u64 x = d              // error: `Meters` does not convert to `u64` (no @implicit or @explicit)
v := d / t             // error: no operator `/` for `Meters` and `Seconds`
```

## Conversions

Whether values convert between `N` and `S` depends on the attributes of the entry:

| Attribute | `S` → `N` and `N` → `S` |
|---|---|
| `@implicit` | implicit conversion in both directions (and therefore also with `as`) |
| `@explicit` | explicit conversion with `as` in both directions |
| none | no conversion outside of the module declaring `N`; inside it, with `as` |

*Since 0.0.9* (D198), a value whose type converts implicitly to the representation `S` of an `@implicit` type `N`
converts to `N` as well, through `S`: for `@implicit ext []char as Path`, a string literal and a link `&name` to a
growable array `[char]` (which convert to `[]char`) convert to `Path`, without a copy. The growable array itself
does not (*since 0.0.9-preview*: a whole list is borrowed as a slice only with `&`). Only this one step through the
representation is taken: the value must not need another `ext` conversion to reach `S`, and a conversion from `N`
does not continue beyond `S` (`?Path` is not reached from `[]char` in one conversion).

A conversion does not change the bits of the value: it reinterprets them as the other type. For move types the
conversion is a transfer: the source is moved. The conversions apply to values only. A link `&N` does not convert
to `&S`. To pass a value of `N` to a function expecting `&S`, convert the value, or link to it after conversion.

```oof
@explicit ext u64 as Meters

Meters m = 5
u64 raw = m as u64        // ok
Meters n = raw as Meters  // ok
u64 bad = m               // error: the conversion is explicit only (the quick fix inserts `as u64`)
```

Without a conversion, the values of `N` can only be produced through the constructors and functions `N` inherits,
through literals for extended primitive types, and through the functions of the extending module, which converts
with `as` (`Self km(u64 n) { (n * 1000) as Meters }`).

## Compilation

An `ext` type exists for the type checker only. Monomorphization replaces it by its representation after it has
selected the trait impls of the `ext` type, so the generated code of `N` is that of `S`, and a conversion costs
nothing.
