# Owners

Every heap object has exactly one owner, so it is always clear who destroys it and when.

```oof
use std.io

struct Engine(u32 power)
struct Car([char] name, *Engine engine)

u8 main() {
    engine := new Engine(90)            // the variable `engine` owns the new object
    car := new Car("Rosa", engine)      // now the car owns it: the owner has moved
    io::println(f"{car.engine.power}")
    0
}   // `car` ends: the car is destroyed, and with it the engine it owns
```

```text
90
```

## Storage roots

The rules of this chapter speak about whole pieces of storage. A **storage root** is a piece of storage that comes and
goes as a whole:

- a local variable (also a parameter or a temporary value),
- a heap object,
- the buffer of a growable array, which holds its elements,
- a global variable.

Every place lies in exactly one storage root. The field `car.name` lies in the heap object of the car, but its
characters lie in the buffer of the array.

## Ownership

`new` creates a heap object. The object is owned by exactly one place of type `*T` or `*mut T` (or an optional or an
array element of such a type). That place is either

- in a local variable; the object is then an **ownership root**; or
- in another heap object, which is then the **ownership parent** of the object.

Moving an owner changes who owns the object, but not where the object lies in memory. Owners cannot be copied, and a
link cannot be turned into an owner.

## Rules

1. *One owner.* At every time, every heap object has exactly one owner. Moving an owner out of a place leaves the place
   empty (moved-out, or `none` for an optional).
2. *No circles.* No object owns itself, not even through other objects. Moving an owner into another heap object must
   respect this ([The ownership forest](ownership-forest.md)).
3. *Destruction.* If an owner is destroyed or overwritten, the object it owns is destroyed, together with everything
   that object owns ([Destruction](destruction.md)).
