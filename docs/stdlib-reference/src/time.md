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
- `time::now()` tells the date and the time of day, `time::unix_secs()` and `time::unix_nanos()` the same as a number.
  This clock can jump when the system time is set, so use it for timestamps, not for measuring.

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

## The date and the time of day

```oof
use std.io
use std.time::{ DateTime }
use std.time

u8 main() {
    io::eprintln(f"{time::now()} server started")     // 2026-12-24 20:53:48 server started

    t := DateTime::from_unix(951_782_400)
    io::println(t)
    io::println(f"{t.day}.{t.month}.{t.year}")
    io::println(t < time::now())
    0
}
```

```text
2000-02-29 00:00:00
29.2.2000
true
```

### `DateTime` {#DateTime}

```oof,item
@copy @impl(Eq, Ord)
pub struct DateTime(
    pub i64 year,
    pub u8 month,
    pub u8 day,
    pub u8 hour,
    pub u8 minute,
    pub u8 second,
    pub u32 nanos,
)
```

A date and time of day in UTC. The library knows no time zones, so this is not the local time. Months and days count
from 1. Printed with `{t}`, it looks like `2026-12-24 20:53:48`; `nanos`, the nanoseconds of the second, are left out.
Earlier times are less than later ones.

### `now` {#now}

```oof,item
pub DateTime now()
```

The current date and time in UTC.

### `DateTime::from_unix` {#datetime-from_unix}

```oof,item
pub DateTime from_unix(i64 secs)
```

The date and time a number of seconds after 1 January 1970, 00:00 UTC, or before it if the number is negative. The
calendar is the Gregorian one for all years, and there are no leap seconds.

### `unix_secs` of a date {#datetime-unix_secs}

```oof,item
pub i64 .unix_secs()
```

The reverse: the seconds from 1 January 1970, 00:00 UTC to this time.

### `unix_secs`, `unix_nanos` {#unix_secs}

```oof,item
pub i64 unix_secs()
pub i64 unix_nanos()
```

The time since 1 January 1970, 00:00 UTC, in seconds and in nanoseconds.
