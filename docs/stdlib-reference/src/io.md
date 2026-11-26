# std.io

Output to standard output. Both functions are intrinsics.

```oof
use std.io

io::print("x = %, y = %", x, y)     // no newline
io::println("% items", n)           // followed by a newline
```

The first argument is a string literal, the format. Each `%` in it is replaced by the next argument, in order; there
must be exactly one argument per placeholder. Printable are integers, floating point numbers, `bool`, `char` and
strings (`[]char`, e.g. string literals); links and owners are not dereferenced automatically (print `*x`).

Reading input is not provided yet.
