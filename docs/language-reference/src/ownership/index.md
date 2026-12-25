# Values and ownership

Every value in oof has exactly one *owner*: the variable, field, array element or heap object that holds it. When the
owner goes away, the value is destroyed. There is no garbage collector, and nobody has to free memory by hand.

```oof
use std.io

struct Note([char] text)

u8 main() {
    a := Note("milk")          // `a` owns the note
    b := a                     // now `b` owns it; `a` cannot be used any more
    io::println(b.text)
    0
}                              // `b` ends here, and with it the note and its text
```

```text
milk
```

- [Copy, move and clone](copy-move.md) describes how a value gets from one owner to another.
- [Initialization states](init-states.md) describes how the compiler knows which variables hold a value.
- [Object lifecycle](lifecycle.md) describes how values are created and destroyed, and how a type can run code of its
  own then.

Links let you use a value without owning it. How they are kept safe is the subject of the
[next chapter](../hbc/index.md).
