# std.test

*Since 0.2.7 (preview).* Helpers for [parameterized tests](../../language-reference/book/items/functions.html#parameterized-tests).

```oof
use std.test                              // test::any
```

## Items

| Item | Description |
|---|---|
| `pub T any[T]()` | Makes the mutable global it is assigned to an input of the test: `limit = test::any()`, a statement of the body of a `@test` function itself. The test runner chooses its value for every case like those of the parameters, restricted by the global's type (an integer, `u1`, `char` or an enum without payloads) and its condition. Anywhere else it is a compile error. |

## Example

```oof
use std.test

@tls mut u32 limit: limit <= 100 = 10

u32 room(u32 used: used <= 100) { if used < limit { limit - used } else { 0 } }

@test
u0 room_is_bounded(u32 used: used <= 100) {
    limit = test::any()
    r := room(used)
    assume r <= limit
}
```

`oofc test` runs `room_is_bounded` for the combinations of `used` and `limit` (101 × 101, more than 1024: the
boundary values and a seeded sample), each case starting with `limit` set to the chosen value.
