# std.hash

Hashing: the `Hash` trait, which the keys of [`Map`](collections.md) and the elements of `Set` implement, and a fast
non-cryptographic hasher.

```oof
use std.hash                    // for hash::hash_of
use std.hash::{ Hash, Hasher }
```

The hasher is FNV-1a over 32 bits: fast and simple, but not suitable against attackers who choose the keys to make
a hash table slow. A type implements `Hash` by feeding its parts to the hasher in an order that equal values share.
`@impl(Hash)` lets the compiler implement it for a struct or an enum: the fields in order, for an enum the variant
first.

## Items

| Item | Description |
|---|---|
| `@copy pub struct Hasher(u64 state)` | The state of a hash computation. A copy type: a copy continues independently. |
| `pub Self init()` | A hasher in its initial state: `Hasher()`. |
| `pub u0 mut.write_u8(u8 b)` | Feeds one byte. |
| `pub u0 mut.write_u64(u64 v)` | Feeds the 8 bytes of `v`, lowest first. Every number type hashes this way, whatever its width. |
| `pub u0 mut.write_bytes([]u8 bytes)` | Feeds the bytes and then their number, so that `"ab", "c"` and `"a", "bc"` differ in a sequence. |
| `pub u0 mut.write_text([]char text)` | Feeds the bytes of `text` and then their number, like `write_bytes`. |
| `pub u64 .finish()` | The hash of what was fed so far (below 2^32). The hasher can be fed further. |
| `pub trait Hash` | A value that can be fed to a `Hasher`. Equal values (`==`) must feed the same bytes. |
| `u0 .hash(&mut Hasher h)` | Feeds the parts of the value to `h`. `this` is only borrowed. |
| `pub u64 hash_of[T: Hash](&T x)` | The hash of `x`, from a hasher in its initial state. `x` is only borrowed. |

`Hash` is implemented for `u8`, `u16`, `u32`, `u64`, `usize`, `i8`, `i16`, `i32`, `i64`, `isize`, `char`, `u1`,
`[]char`, `[]u8`, `[char]` and `[u8]`. Nothing here fails or allocates.

## Example

```oof
use std.io
use std.hash
use std.hash::{ Hash, Hasher }

struct Point(i32 x, i32 y)

impl Hash for Point {
    u0 .hash(&mut Hasher h) {
        this.x.hash(h)
        this.y.hash(h)
    }
}

u8 main() {
    a := hash::hash_of(&Point(1, 2))
    b := hash::hash_of(&Point(1, 2))
    c := hash::hash_of(&Point(2, 1))
    io::println(f"{a == b} {a == c}")
    mut h := Hasher()
    h.write_text("ab")
    io::println(h.finish() == hash::hash_of(&"ab".to_str()))
    0
}
```

```text
true false
true
```
