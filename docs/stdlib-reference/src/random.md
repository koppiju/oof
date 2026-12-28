# std.random

Random numbers: bytes from the operating system, and a fast seeded generator. Built on
[`sal.random`](sal.md#salrandom).

```oof
use std.random
use std.random::{ Rng }
```

The bytes of the operating system (`getentropy` on POSIX) are suitable for keys and seeds. `Rng` is a pseudo-random
generator (xorshift64): fast and reproducible from its seed, but not suitable for cryptography.

## Items

| Item | Description |
|---|---|
| `pub use sal.random::{ RandomErr }` | Why no random bytes could be obtained: `@copy enum RandomErr(Unsupported, Other)`. `Unsupported`: the system has no source of randomness. |
| `pub u0 fill([]mut u8 buf)` | Fills all of `buf` with random bytes of the operating system. Panics if the system provides none, which is rare (*since 0.0.9*, D218). |
| `pub u64 u64_value()` | A random number of the operating system. Panics like `fill`. |
| `@nopanic pub u0 try_fill([]mut u8 buf) !RandomErr` | Like `fill`, returning the error. |
| `@nopanic pub u64 try_u64_value() !RandomErr` | Like `u64_value`, returning the error. |
| `@copy pub struct Rng(u64 state)` | A pseudo-random generator. A copy type: a copy continues the same sequence independently. |
| `pub Rng seeded(u64 seed)` | A generator starting from `seed`; the same seed gives the same sequence. 0 is replaced by a fixed non-zero seed. |
| `pub Rng from_entropy()` | A generator seeded by the operating system. Panics like `fill`. |
| `@nopanic pub Rng try_from_entropy() !RandomErr` | Like `from_entropy`, returning the error. |
| `pub u64 mut.next()` | The next number, uniformly distributed over the non-zero `u64` values. |
| `pub u64 mut.below(u64 n)` | A number in `0..n`, almost uniform (the bias is below `n / 2^64`); 0 for `n == 0`. |

## Example

```oof
use std.io
use std.random
use std.random::{ Rng }

u8 main() {
    mut a := Rng::seeded(42)
    mut b := Rng::seeded(42)
    io::println(a.next() == b.next())
    mut u1 in_range = true
    for _ in 0..1000 {
        die := a.below(6) +| 1
        if die < 1 || die > 6 { in_range = false }
    }
    io::println(f"1000 rolls in 1..=6: {in_range}")
    mut [u8; 16] key = [0; 16]
    random::try_fill(&mut key) catch e {
        io::eprintln(f"no randomness: {e}")
        return 1
    }
    mut rng := Rng::from_entropy()
    io::println(rng.below(1) == 0)
    0
}
```

```text
true
1000 rolls in 1..=6: true
true
```

## Planned

`random[T: int]()`, a random value of any integer type.
