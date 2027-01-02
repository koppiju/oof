# Visibility

Everything a module declares is *private*: only the module itself can use it. The word `pub` makes a declaration
*public*, so that other modules can use it too. This way a module decides what the rest of the program may rely on,
and keeps the rest to itself.

The file `money.oof`:

```oof,file=money.oof
pub struct Account(pub [char] owner, i64 cents)      // `cents` is private

impl Account {
    pub Self init([char] owner) { Self(owner, 0) }
    pub i64 .balance() { this.cents }
    pub u0 mut.deposit(i64 cents) { if cents > 0 { this.cents += cents } }
}
```

The file `main.oof`:

```oof
use std.io
use src.money::Account

u8 main() {
    mut a := Account("Ada")
    a.deposit(500)                              // the only way to change the balance
    io::println(f"{a.owner}: {a.balance()}")
    0
}
```

```text
Ada: 500
```

The module `main` cannot write `a.cents = 1_000_000`. Every change goes through `deposit`, so the module `money` can
make sure that nobody deposits a negative amount.

## Where `pub` may appear

| `pub` on | What others can do |
|---|---|
| a struct, enum, trait, function or global variable | name it |
| a field of a struct | read it, write it and link to it |
| a function in an `impl` block of a type | call it |
| a function in an `extern` block | name it |
| `use` and `ext` | import the names from this module ([Re-exports](modules.md#re-exports)) |

Some things have no `pub` of their own:

- the variants of an enum are as visible as the enum,
- a type [declared inside a struct](structs.md#types-declared-inside-a-struct) shares the `pub` of its field, and is
  public only if the struct is public, too,
- the functions of a trait are as visible as the trait, and so are their implementations,
- `impl` and `extern` blocks are only containers,
- `main` is never public.

## Rules

1. Another module can name `m::x` or import `x` from `m` only if `x` is public.
2. A private field cannot be read, written or linked to in another module, however the value is reached. This and rule 3
   also hold for [conditions](../conditions.md).
3. A private function of a type cannot be called or used as a value in another module, and a private constant of a type
   cannot be read there.
4. A public function may return a value of a private type. Other modules can use the value (`x := make()`), but they
   cannot write the name of its type. If they need the name, make the type public as well.

With this file `geo.oof`:

```oof,file=geo.oof
@copy
pub struct Point(pub i32 x, i32 y)
```

another module can use one of the fields:

```oof,error
use src.geo::Point

u0 move_away(&mut Point p) {
    p.x += 1                                 // fine: `x` is public
    p.y += 1                                 // error: `y` is private to `geo`
}
```

## Construction

A value of a struct is created by naming its fields: `Point(1, 2)`. Other modules can do this only if the struct
**and all its fields** are public, since they would set the private fields otherwise.
The same is true for `Self(1, 2)`, when a module implements its own trait for a type of another module: there, call a
public constructor of the type.

A module that hides fields offers another way: a constructor `init` marked `pub`
([User-defined constructors](structs.md#user-defined-constructors)), as `Account` above, or a public function that
returns a value. A type with private fields and neither of them cannot be created outside its module.

The file `colors.oof`:

```oof,file=colors.oof
@copy
pub struct Rgb(pub u8 r, pub u8 g, pub u8 b)

@copy
pub struct Cents(i64 value)
impl Cents {
    pub Self init(i64 euros, i64 cents) { Self(euros * 100 + cents) }
}
```

The file `main.oof`:

```oof,error
use src.colors::{ Rgb, Cents }

u8 main() {
    c := Rgb(255, 128, 0)                    // fine: everything is public
    a := Cents(3, 50)                        // fine: a public constructor
    b := Cents(350)                          // error: sets the private field `value`
    discard (c, a, b)
    0
}
```

## Visibility and destruction

A destructor can be private as well. Then values of the type cannot simply go out of scope in other modules; these
must hand them back to a function of the module. Together with private fields, a module can so control how the values
of its types begin and end. See [Destructors](../ownership/lifecycle.md#destructors).

## Re-exported names

`pub use` and `pub ext` make a name public in a module that did not declare it. This does not change the item itself:
its private fields and functions stay private to the module that declares it.
