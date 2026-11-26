# std.io

Output to standard output. Both functions are intrinsics.

```oof
use std.io

io::print(f"x = {x}, y = {y}")     // no newline
io::println(f"{n} items")           // followed by a newline
io::println(n)                      // a single value
io::println("done")
```

*Since 0.0.7* both take exactly one argument: an [f-string](../../language-reference/book/expr/format.html) or a
single value that can be formatted (numbers, `u1`, `char`, strings and the types implementing
[`Fmt`](fmt.md)). Links and owners are formatted as their targets. The `%` form of 0.0.1 to 0.0.6
(`io::println("x = %", x)`) is an error with a fix that writes the f-string.

Reading input is not provided yet.
