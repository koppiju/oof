# std.time

Durations, the monotonic clock, the wall clock and sleeping. Built on [`sal.time`](sal.md#saltime).

```oof
use std.time                              // time::unix_secs, time::unix_nanos
use std.time::{ Duration, Instant }
```

Use `Instant` (the monotonic clock) to measure how long something takes: it never goes backwards and does not
change when the system time is set. Use `unix_nanos` and `unix_secs` (the wall clock) for timestamps. Nothing here
fails: durations saturate instead of overflowing, and `d.sleep()` continues after interruptions.

## `Duration`

```oof
@copy
@impl(Fmt, Eq)
pub struct Duration(pub u64 ns)
```

A span of time in whole nanoseconds, up to about 584 years. It formats as `Duration(ns: 1500)`.

| Method | Description |
|---|---|
| `pub Duration from_nanos(u64 ns)` | A duration of `ns` nanoseconds. |
| `pub Duration from_micros(u64 us)` | A duration of `us` microseconds, saturating at the largest duration. |
| `pub Duration from_millis(u64 ms)` | A duration of `ms` milliseconds, saturating. |
| `pub Duration from_secs(u64 s)` | A duration of `s` seconds, saturating. |
| `pub u64 .as_nanos()` | The duration in nanoseconds. |
| `pub u64 .as_micros()` | The duration in whole microseconds, rounded down. |
| `pub u64 .as_millis()` | The duration in whole milliseconds, rounded down. |
| `pub u64 .as_secs()` | The duration in whole seconds, rounded down. |
| `pub f64 .as_secs_f64()` | The duration in seconds, with fractions. |
| `pub Duration .plus(Duration other)` | The sum of both durations, saturating at the largest duration. |
| `pub Duration .minus(Duration other)` | The difference of both durations, 0 if `other` is longer. |
| `pub u0 .sleep()` | Sleeps for at least this long: `Duration::from_millis(20).sleep()`; continues sleeping after interruptions by signals. It blocks the thread, so it may not be called in `@nowait` code or while holding a lock. *Since 0.0.8; it replaces the function `time::sleep(d)`.* |

## `Instant`

```oof
@copy
@impl(Eq)
pub struct Instant(i64 ns)
```

A point in time of the monotonic clock. Its value has no meaning of its own; compare instants or take the time
between them.

| Method | Description |
|---|---|
| `pub Instant now()` | The current time of the monotonic clock: `start := Instant::now()`. |
| `pub Duration .elapsed()` | The time passed since `this`. |
| `pub Duration .since(Instant earlier)` | The time from `earlier` to `this`, 0 if `earlier` is the later one. |

## Functions

| Function | Description |
|---|---|
| `pub i64 unix_nanos()` | Nanoseconds since 1970-01-01 00:00 UTC by the wall clock, which may jump when the system time is set. |
| `pub i64 unix_secs()` | Seconds since 1970-01-01 00:00 UTC by the wall clock. |

## Example

```oof
use std.io
use std.time
use std.time::{ Duration, Instant }

u8 main() {
    d := Duration::from_millis(1500)
    io::println(f"{d.as_secs()} s, {d.as_secs_f64()} s, {d.plus(Duration::from_secs(1)).as_millis()} ms")
    io::println(f"{Duration::from_secs(1).minus(d)} {d == Duration::from_micros(1_500_000)}")
    start := Instant::now()
    Duration::from_millis(20).sleep()
    io::println(start.elapsed().as_millis() >= 20)
    io::println(time::unix_secs() > 1_700_000_000)
    0
}
```

```text
1 s, 1.5 s, 2500 ms
Duration(ns: 0) true
true
true
```

## Planned

`SystemTime`, a point in time of the wall clock.
