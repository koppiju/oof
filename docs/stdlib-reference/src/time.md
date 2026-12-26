# std.time

Measuring time, waiting, and the current time of day.

```oof
use std.io
use std.time::{ Duration, Instant }

u8 main() {
    start := Instant::now()
    Duration::from_millis(20).sleep()
    io::println(start.elapsed().as_millis() >= 20)

    d := Duration::from_millis(1500)
    io::println(f"{d.as_secs_f64()} s, {d.plus(Duration::from_secs(1)).as_millis()} ms")
    0
}
```

```text
true
1.5 s, 2500 ms
```

There are two clocks:

- `Instant` uses a clock that only runs forward. Use it to measure how long something takes.
- `time::unix_secs()` and `time::unix_nanos()` tell the time of day. This clock can jump when the system time is set, so
  use it for timestamps, not for measuring.

No function of this module fails. A duration that would be too long becomes the longest one, about 584 years.

## Spans of time: `Duration`

### `Duration` {#Duration}

```oof,item
@copy @impl(Fmt, Eq)
pub struct Duration(pub u64 ns)
```

A span of time in nanoseconds. `Duration` is a
[copy type](../../language-reference/book/ownership/copy-move.html). Printed with `{d}`, it looks like
`Duration(ns: 1500)`.

### `Duration::from_secs`, `Duration::from_millis`, `Duration::from_micros`, `Duration::from_nanos` {#duration-from_secs}

```oof,item
pub Duration from_secs(u64 s)
pub Duration from_millis(u64 ms)
pub Duration from_micros(u64 us)
pub Duration from_nanos(u64 ns)
```

A duration of the given number of seconds, milliseconds, microseconds or nanoseconds.

### `as_secs`, `as_millis`, `as_micros`, `as_nanos` {#duration-as_secs}

```oof,item
pub u64 .as_secs()
pub u64 .as_millis()
pub u64 .as_micros()
pub u64 .as_nanos()
```

The duration as a whole number of the unit, rounded down: 1500 milliseconds are 1 second.

### `as_secs_f64` {#duration-as_secs_f64}

```oof,item
pub f64 .as_secs_f64()
```

The duration in seconds with a fractional part: 1500 milliseconds are 1.5.

### `plus` {#duration-plus}

```oof,item
pub Duration .plus(Duration other)
```

The sum of both durations.

### `minus` {#duration-minus}

```oof,item
pub Duration .minus(Duration other)
```

`this` without `other`, or a duration of 0 if `other` is longer.

### `sleep` {#duration-sleep}

```oof,item
pub u0 .sleep()
```

Stops the current thread for at least this time. Not allowed in functions declared
[`@nowait`](../../language-reference/book/items/capabilities.html) and while holding a lock.

## Points in time: `Instant`

### `Instant` {#Instant}

```oof,item
@copy @impl(Fmt, Eq)
pub struct Instant
```

A point in time, for measuring. Its value means nothing by itself; ask for the time between two instants. Printed with
`{t}`, it looks like `Instant(ns: 8123456789)`.

### `Instant::now` {#instant-now}

```oof,item
pub Instant now()
```

The current time.

### `elapsed` {#instant-elapsed}

```oof,item
pub Duration .elapsed()
```

The time that has passed since `this`.

### `since` {#instant-since}

```oof,item
pub Duration .since(Instant earlier)
```

The time from `earlier` to `this`, or a duration of 0 if `earlier` is the later one.

## The time of day

### `unix_secs`, `unix_nanos` {#unix_secs}

```oof,item
pub i64 unix_secs()
pub i64 unix_nanos()
```

The time since 1 January 1970, 00:00 UTC, in seconds and in nanoseconds.
