# std.env

The environment of the program: its command-line arguments, environment variables and current directory. Built on
[`sal.env`](sal.md#salenv).

```oof
use std.env
```

A program that never uses the arguments gets no code for them: only a program that calls `args`, `arg` or
`arg_count` gets a C `main(int argc, char **argv)` that stores them before the oof `main` runs.

## Items

| Item | Description |
|---|---|
| `pub use sal.env::{ EnvErr }` | Why the current directory cannot be determined: `@copy enum EnvErr(NotFound, Denied, Invalid, Other)`, see [`sal.env`](sal.md#salenv). |
| `pub [[char]] args()` | Copies of all command-line arguments, starting with the program name. The caller owns the array. |
| `pub ?[char] arg(usize i)` | A copy of the command-line argument `i` (0: the program name as it was started), or `none` if there are fewer arguments. |
| `pub usize arg_count()` | The number of command-line arguments, including the program name. |
| `pub ?[char] var([]char name)` | A copy of the value of the environment variable `name`, or `none` if it is not set (or `name` is not a valid name). |
| `pub [char] current_dir()` | The absolute path of the current working directory. Panics if it cannot be determined, which is rare (*since 0.0.9*, D218). |
| `@nopanic pub [char] try_current_dir() !EnvErr \| HeapErr` | The same, returning the error: `NotFound` if the directory was removed, `Denied` if a directory on its path cannot be read, `Other` otherwise, `HeapErr::OutOfMemory` if no memory is left for the path (*since 0.0.12, preview*). Never panics. *Since 0.0.9*; `current_dir` returned it before. |

## Example

```oof
use std.env
use std.io

u8 main() {
    io::println(f"{env::arg_count()} argument(s), the first is the program")
    match env::var("NO_SUCH_VARIABLE_FOR_OOF") {
        some(v) => io::println(f"set to {v}"),
        none => io::println("not set"),
    }
    cwd := env::try_current_dir() catch e {
        io::eprintln(f"no current directory: {e}")
        return 1
    }
    io::println(cwd.len > 0)
    0
}
```

```text
1 argument(s), the first is the program
not set
true
```
