# `ext`

`ext` creates a new nominal type in the current module that has the same representation as an existing type.
The new type inherits the functions and trait implementations of the existing one, and it can be given more.
`ext` is the way to add an inherent impl or a foreign trait to a type declared elsewhere (see
[the orphan rule](traits.md#the-orphan-rule)).

The keyword was spelled `extend` before 0.0.7. The old spelling is an error whose quick fix writes `ext`.

```text
ext_decl  = "ext" module_path "::" ext_tail terminator
             | "ext" primitive_type "as" identifier terminator ;
ext_tail  = ext_entry
             | "{" ext_entry { "," ext_entry } [ "," ] "}" ;
ext_entry = { attribute } identifier [ "as" identifier ] ;
```

The attributes allowed on an `ext` declaration and on its entries are `@implicit` and `@explicit`. An attribute
written before `ext` applies to every entry, and one written on an entry applies only to that entry.

```oof
ext std.time::Instant as Stamp                // new type Stamp
pub ext std.io::{ Path, File as Log }         // new types Path and Log, re-exported
@implicit ext std.string::String as Str       // implicitly convertible to and from String
ext u64 as Meters                             // a distinct integer type
```

## Rules

1. Each entry names a public struct or enum of the module at `module_path`. Functions, globals, traits, error sets,
   and modules cannot be extended. Neither can types of the current module.
2. An entry `X` binds the new type under the name `X`. An entry `X as Y` binds it under `Y`. The extension of a
   primitive type must be renamed with `as`. The new names follow the collision rules of
   [`use`](modules.md#collisions).
3. Wildcards (`::*`) and paths inside braces are not allowed.
4. `pub ext` makes the new types public.
5. The source module is not imported by `ext`. If the original type is needed as well, import it with `use`.

## The new type

Let `N` be the type created by extending `S`. Then:

1. **Distinct.** `N` and `S` are different types. Values of one type are not values of the other (but see
   [Conversions](#conversions)).
2. **Same representation.** `N` has the size, alignment, and field layout of `S`. If `S` is a struct, `N` has the
   same fields with the same visibility. A field that is private in `S` is accessible only in `S`'s module, and
   never in the module of `N`. If `S` is an enum, `N` has the same variants, named through `N`:
   `ext .geo::Color as Hue` gives `Hue::Red`.
3. **Copy and move.** `N` is a copy type exactly if `S` is.
4. **Inherited functions.** Every function of an inherent impl of `S` that is visible in the extending module, and
   every trait impl of `S`, also applies to `N`. In an inherited function, every occurrence of `Self` is read as
   `N`. Occurrences of `S` by name are unchanged. So `Self .clone()` on a `Stamp` returns a `Stamp`, and
   `Instant now()` returns an `Instant`. The inherited functions run the code of `S` on `N`'s values, which is
   possible because the representation is identical.
5. **Construction.** `N` inherits the constructors of `S` that are visible in the extending module. It inherits the
   field-wise constructor only if that constructor is public (the type and all its fields are `pub`, see
   [Visibility](visibility.md#construction)). The private fields of `S` stay
   protected: the extending module cannot create values of `N` in a way that it could not use to create values of
   `S`.
6. **Destruction.** `N` has the destructor of `S`, with the same visibility and the same `@implicit` status.
7. **New impls.** The extending module may declare inherent impls of `N` and implement traits for it
   (`N` counts as declared in this module for [the orphan rule](traits.md#the-orphan-rule)). A new inherent
   function must not have the same name and parameter types as an inherited one. A trait impl for `N` of a trait
   that `S` already implements replaces the inherited implementation of that trait for `N` as a whole.
8. **Primitive types.** The extension of a primitive type supports the operators of the primitive type when both
   operands have type `N`. The result has type `N`, except for comparisons, which yield `u1`. Untyped literals
   convert to `N` as they would convert to the primitive type.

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
| none | no conversion |

A conversion does not change the bits of the value: it reinterprets them as the other type. For move types the
conversion is a transfer: the source is moved. The conversions apply to values only. A link `&N` does not convert
to `&S`. To pass a value of `N` to a function expecting `&S`, convert the value, or link to it after conversion.

```oof
@explicit ext u64 as Meters

Meters m = 5
u64 raw = m as u64        // ok
Meters n = raw as Meters  // ok
u64 bad = m               // error: the conversion is explicit only
```

Without a conversion, the representation of `N` can only be produced through the constructors and functions
`N` inherits, through literals for extended primitive types, and through functions of the extending module.
