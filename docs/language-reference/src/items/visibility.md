# Visibility

The module is the unit of privacy in oof. Every item, struct field, and impl member is *private* by default.
A private entity can be used only in the module that declares it. The modifier `pub` makes it *public*: any module
that can name it may use it.

```text
visibility = [ "pub" ] ;
```

## Where `pub` may appear

| Position | Effect of `pub` |
|---|---|
| item (`struct`, `enum`, `errset`, `trait`, function, global) | importers can name the item |
| `use`, `extend` | re-exports the bound names ([Modules](modules.md#re-exports), [`extend`](extend.md)) |
| struct field | importers can read, write, and link to the field |
| function in an inherent `impl` | importers can call the method or associated function |
| function in an `extern` block | importers can name the foreign function |

`pub` must not be written on:

- `impl` blocks, `extern` blocks, enum variants, error ids, and members of traits and trait impls,
- the function `main` ([Functions](functions.md#main)).

Enum variants and error ids have the visibility of their enum or error set. Trait members have the visibility of
their trait. A trait impl is usable wherever both the trait and the type can be named
(see [Traits](traits.md#visibility-of-methods)).

## Rules

1. **Naming.** A path `m::x` (or a `use` of `x` from module `m`) is valid in a module other than `m` only if `x`
   is public in `m`.
2. **Fields.** A field access `e.f`, a link `&e.f`, and an assignment `e.f = v` outside the module that declares
   the struct require `f` to be public. This applies regardless of how `e` is reached: through a variable, a link,
   or an owner.
3. **Members.** Calling a method or associated function of an inherent impl outside the declaring module requires
   it to be public.
4. **Signatures must not leak private types.** A public function, a public field, a public global variable, a
   public trait member, and a public enum's payload must not mention, in their types, a type that is private to the
   module. The same applies to the parameter and return types of public methods.
5. **`main`** is never public.

```oof
// src/geo.oof
pub copy struct Point(pub i32 x, i32 y)   // y is private
copy struct Secret(u32 v)

pub Secret leak() { Secret(1) }         // error: public function exposes private type `Secret`

// src/main.oof
use src.geo::Point

u0 f(&mut Point p) {
    p.x = 1         // ok: x is public
    a := p.y        // error: field `y` of `Point` is private
}
```

A private type can still *flow* into another module, for example as a field that the module cannot access, or as
the result of a public method whose return type is a public extension of it. What the rules forbid is *naming* it in
a public signature.

## Construction

Every struct has a synthesized [field-wise constructor](structs.md#the-field-wise-constructor). Its
visibility follows from the visibility of the type and its fields (*since 0.0.2*): you can construct what you can
see completely.

- Inside the declaring module, the field-wise constructor can always be called.
- In other modules, it can be called only if the type and **all** its fields are `pub`.

Constructors declared with `init` ([user-defined constructors](structs.md#user-defined-constructors)) have the
visibility written on them. A module that wants other modules to create values of a type with private fields offers
a `pub Self init(..)` (or a public associated function). A call `T(..)` considers exactly the constructors
accessible where it is written.

```oof
// src/money.oof
pub copy struct Rgb(pub u8 r, pub u8 g, pub u8 b)    // public field-wise constructor

pub copy struct Cents(i64 value)                    // private field: private field-wise constructor
impl Cents {
    pub Self init(i64 euros, i64 cents) { Self(euros * 100 + cents) }
}

// src/main.oof
use src.money::{ Rgb, Cents }
c := Rgb(255, 128, 0)    // ok: the type and all fields are public
a := Cents(3, 50)        // ok: public init(i64, i64)
b := Cents(350)          // error: the field-wise constructor of `Cents` is private to its module
```

The attribute `@pub_init` of 0.0.1, which made the field-wise constructor public, was removed in 0.0.2; the
compiler reports it with a hint to these rules.

A type with private fields and no public constructor cannot be created outside its module, except through public
functions of that module. Together with linearity (see [Object lifecycle](../ownership/lifecycle.md#destructors)),
a module can fully control how values of its types are created and consumed.

## Visibility and destruction

Destroying a value implicitly runs its type's `@implicit` destructor. If that destructor is private, values of the
type cannot be destroyed implicitly outside the declaring module; a linear type (an explicit destructor, such as the
private one the compiler provides for a struct without `copy` and `@affine`) is never destroyed implicitly, and its
values are consumed outside the module only through the module's public consuming functions. The rules are given
in [Object lifecycle](../ownership/lifecycle.md#destructors).

## Re-exported names

A name made public through `pub use` or `pub extend` is public in the re-exporting module, even though it is
declared elsewhere. Re-exporting does not change the visibility of the original item's fields or members. A
private field stays accessible only in the module that declares the struct.
