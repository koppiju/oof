# std.random

Random numbers from two sources: the operating system, whose random bytes are suitable for keys and seeds, and `Rng`,
a fast generator that produces the same sequence again for the same seed. Use the operating system for anything an
attacker must not guess, and `Rng` for simulations, games and tests.

```oof
use std.io
use std.random
use std.random::{ Rng }

u8 main() {
    // three rolls of a die; the seed 42 always gives the same rolls
    mut rng := Rng::seeded(42)
    for _ in 0..3 { io::println(rng.below(6) + 1) }

    // a key of 16 bytes from the operating system
    mut [u8; 16] key = [0; 16]
    random::fill(&mut key)
    0
}
```

```text
5
2
1
```

Asking the operating system can fail in theory, for example in a sandbox that forbids it. The plain functions panic
then; each has a `try_` form that returns the error instead.

## Random bytes of the operating system

### `fill`, `try_fill` {#fill}

```oof,item
pub u0 fill([]mut u8 buf)
@nopanic pub u0 try_fill([]mut u8 buf) !RandomErr
```

Fills all of `buf` with random bytes of the operating system. If the system provides none, `fill` panics and
`try_fill` returns the error.

```oof
use std.io
use std.random

u8 main() {
    mut [u8; 4] token = [0; 4]
    random::try_fill(&mut token) catch e {
        io::eprintln(f"no randomness: {e}")
        return 1
    }
    io::println(token.len)
    0
}
```

```text
4
```

### `u64_value`, `try_u64_value` {#u64_value}

```oof,item
pub u64 u64_value()
@nopanic pub u64 try_u64_value() !RandomErr
```

A random number of the operating system; every `u64` value is equally likely. If the system provides no random bytes,
`u64_value` panics and `try_u64_value` returns the error.

### `RandomErr` {#RandomErr}

```oof,item
@copy
pub enum RandomErr(
    /// The system has no source of randomness.
    Unsupported,
    /// Any other failure of the system.
    Other,
)
```

Why the system provided no random bytes. The type is declared in [`sal.random`](sal.md#salrandom).

## The generator `Rng`

### `Rng` {#Rng}

```oof,item
@copy
pub struct Rng
```

A pseudo-random generator (the algorithm is xorshift64). Its whole sequence follows from its seed, so it is **not
suitable for cryptography**. `Rng` is a [copy type](../../language-reference/book/ownership/copy-move.html): a copy continues
the same sequence independently of the original.

### `Rng::seeded` {#rng-seeded}

```oof,item
pub Rng seeded(u64 seed)
```

A generator starting from `seed`; the same seed gives the same sequence. The generator cannot work with the seed 0, so
0 is replaced by a fixed other seed.

### `Rng::from_entropy`, `Rng::try_from_entropy` {#rng-from_entropy}

```oof,item
pub Rng from_entropy()
@nopanic pub Rng try_from_entropy() !RandomErr
```

A generator whose seed comes from the operating system, so every run of the program gets a different sequence. If the
system provides no random bytes, `from_entropy` panics and `try_from_entropy` returns the error.

### `next` {#rng-next}

```oof,item
pub u64 mut.next()
```

The next number of the sequence. All `u64` values except 0 are equally likely; 0 never occurs.

### `below` {#rng-below}

```oof,item
pub u64 mut.below(u64 n)
```

A number in `0..n`: `rng.below(6)` is one of 0 to 5. For `n == 0` the result is 0. The numbers are almost equally
likely; the deviation is below `n / 2^64`, which only matters for a very large `n`.
