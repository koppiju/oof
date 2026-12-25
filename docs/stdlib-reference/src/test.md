# std.test

A helper for tests that `oofc test` runs with many inputs
([parameterized tests](../../language-reference/book/items/functions.html#parameterized-tests)). The parameters of such a
test are its inputs; `test::any` makes a global variable an input too.

```oof
use std.io
use std.test

@tls mut u32 limit: limit <= 100 = 10

u32 room(u32 used: used <= 100) { if used < limit { limit - used } else { 0 } }

@test
u0 room_is_bounded(u32 used: used <= 100) {
    limit = test::any()         // try every kind of limit, not only 10
    r := room(used)
    assume r <= limit
}

u8 main() {
    io::println(room(3))
    0
}
```

```text
7
```

`oofc test` calls `room_is_bounded` with different combinations of `used` and `limit`. See
[testing](../../compiler-reference/book/testing.html) for how it chooses them.

## Functions

### `any` {#any}

```oof,item
pub T any[T]()
```

An input chosen by `oofc test`, for the mutable global variable it is assigned to. The value has the type of the
variable (an integer, `u1`, `char`, or an enum whose variants hold no values) and fulfils its condition, such as
`limit <= 100` above. Every case starts with the original values of all other globals.

`test::any()` is only allowed as the right side of such an assignment, directly in the body of a function declared
`@test`; anywhere else it is a compile error.
