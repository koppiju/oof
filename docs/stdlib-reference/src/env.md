# std.env

What the program gets from the place it is started in: command-line arguments, environment variables and the current
directory.

```oof
use std.io
use std.env

u8 main() {
    // `greet Ada` prints "Hello, Ada!"
    name := env::arg(1) else "World".copy()
    io::println(f"Hello, {name}!")
    0
}
```

```text
Hello, World!
```

## Command-line arguments

Argument 0 is the name of the program as it was started; the arguments the user wrote start at 1.

### `arg` {#arg}

```oof,item
pub ?[char] arg(usize i)
```

A copy of argument `i`, or `none` if there are fewer arguments.

### `args` {#args}

```oof,item
pub [[char]] args()
```

Copies of all arguments, starting with the name of the program.

```oof
use std.io
use std.env

u8 main() {
    args := env::args()
    for &a in args[1..] { io::println(f"argument: {a}") }
    io::println(f"{args.len - 1} arguments")
    0
}
```

```text
0 arguments
```

### `arg_count` {#arg_count}

```oof,item
pub usize arg_count()
```

The number of arguments, including the name of the program.

## Environment variables

### `var` {#var}

```oof,item
pub ?[char] var([]char name)
```

A copy of the value of the environment variable `name`, or `none` if it is not set:
`home := env::var("HOME") else "/".copy()`.

## The current directory

### `current_dir`, `try_current_dir` {#current_dir}

```oof,item
pub [char] current_dir()
@nopanic pub [char] try_current_dir() !EnvErr | HeapErr
```

The absolute path of the current directory, against which relative paths are resolved. The system may not be able to tell
it, for example because the directory was removed. `current_dir` panics then, and `try_current_dir` returns the error; it
also returns `HeapErr::OutOfMemory` if no memory is left for the path.

### `EnvErr` {#EnvErr}

```oof,item
@copy
pub enum EnvErr(
    /// The current directory no longer exists.
    NotFound,
    /// A directory on the path to the current directory cannot be read.
    Denied,
    /// The request is invalid on this system.
    Invalid,
    /// Any other failure of the system.
    Other,
)
```

Why the current directory cannot be determined. The type is declared in [`sal.env`](sal.md#salenv).
