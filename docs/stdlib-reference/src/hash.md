# std.hash

Hash values, the numbers by which [`Map` and `Set`](collections.md) find their elements. To use a type of your own as a
key, let the compiler implement `Hash` and `Eq`:

```oof
use std.io
use std.hash::{ Hash }
use std.collections::{ Set }

@copy
@impl(Hash, Eq)
struct Point(i32 x, i32 y)

u8 main() {
    io::println(Point(1, 2).hash_code() == Point(1, 2).hash_code())
    io::println(Point(1, 2).hash_code() == Point(2, 1).hash_code())

    Set[Point] visited = [Point(0, 0), Point(1, 2)]
    io::println(visited.contains(&Point(1, 2)))
    0
}
```

```text
true
false
true
```

Numbers, `char`, `u1`, text (`[]char`, `[char]`) and bytes (`[]u8`, `[u8]`) implement `Hash` already.

The hash function is FNV-1a with 32 bits. It is fast, but an attacker who chooses the keys can find many with the same
hash value and thereby slow a table down; do not use it to protect data either.

## The trait

### `Hash` {#Hash}

```oof,item
pub trait Hash {
    /// Feeds the parts of the value to `h`, in an order that equal values share.
    u0 .hash(&mut Hasher h)
    /// The hash of the value, from a hasher in its initial state: `key.hash_code()`. `this` is only borrowed.
    u64 .hash_code()
}
```

A value that has a hash value. `x.hash_code()` returns it. Two values that are equal (`==`) must have the same hash
value.

`@impl(Hash)` implements the trait for a struct or an enum from all its fields. Implement it by hand if some fields do
not count for equality: `hash` passes the parts that do to the `Hasher`, always in the same order.

```oof
use std.io
use std.hash::{ Hash, Hasher }

// two users are equal if their ids are
struct User(u32 id, [char] name)

impl Eq for User {
    u1 .eq(&Self other) { this.id == other.id }
}

impl Hash for User {
    u0 .hash(&mut Hasher h) { this.id.hash(h) }
}

u8 main() {
    io::println(User(7, "ada").hash_code() == User(7, "Ada L.").hash_code())
    0
}
```

```text
true
```

## The hasher

### `Hasher` {#Hasher}

```oof,item
@copy
pub struct Hasher
```

Computes a hash value from the data that is written to it. `Hasher` is a
[copy type](../../language-reference/book/ownership/copy-move.html); a copy continues on its own.

### `Hasher()` {#hasher-init}

```oof,item
pub Self init()
```

A new hasher, to which nothing has been written: `mut h := Hasher()`.

### `write_u8` {#hasher-write_u8}

```oof,item
pub u0 mut.write_u8(u8 b)
```

Adds one byte.

### `write_u64` {#hasher-write_u64}

```oof,item
pub u0 mut.write_u64(u64 v)
```

Adds the 8 bytes of `v`, the lowest first. All number types are hashed this way, so equal numbers of different types have
the same hash value.

### `write_bytes`, `write_text` {#hasher-write_bytes}

```oof,item
pub u0 mut.write_bytes([]u8 bytes)
pub u0 mut.write_text([]char text)
```

Add the bytes and then their number. Because of the number, writing `"ab"` and `"c"` gives another result than writing
`"a"` and `"bc"`.

### `finish` {#hasher-finish}

```oof,item
pub u64 .finish()
```

The hash value of everything written so far, a number below 2^32. More data can be written afterwards.
