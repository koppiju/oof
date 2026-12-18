# `std`: hosted modules

> **Preview** (*since 0.0.8*): the first modules of the standard library that reach the operating system, built on
> [`sal`](sal.md). Like all of liboof they are proven statically: using them adds no entry to the
> [instrumentation report](../hbc/report.md). Generic `Reader`/`Writer` traits will replace the concrete types once
> traits can have type parameters.

Conventions: fallible functions name the narrowest error set they can return, and the error sets are those of
`sal` re-exported under the same names, so ids such as `FsErr::NOT_FOUND` are the same at every layer. Handles are
linear. Functions that allocate return growable arrays (`[char]`, `[u8]`).

## `std.io`

```oof
use std.io

u8 main() {
    io::println("plain output")                    // implemented by the compiler, also for f-strings
    io::eprintln("to standard error")
    out := io::stdout()
    out.write("written by a Writer\n") catch { return 1 }
    io::print("name? ")
    name := io::read_line()!! ?? f"nobody".to_str()  // `none` at the end of the input
    io::println(f"hello {name}")
    0
}
```

| Item | |
|---|---|
| `print(x)`, `println(x)` | write a value or f-string to standard output (output errors are ignored) |
| `eprint(x)`, `eprintln(x)` | the same for standard error (*since 0.0.8*): standard output is flushed first, so the order of both is kept |
| `Writer stdout()`, `Writer stderr()` | `w.write([]char)`, `w.write([]u8)`, `w.write_line([]char)`, `w.flush()`, all `!ConsoleErr` |
| `Reader stdin()` | `r.read([]mut u8)`, `r.read([]mut char)`: bytes read, 0 at the end, `!ConsoleErr` |
| `?[char] read_line() !ConsoleErr` | the next line without `\n` / `\r\n`, `none` at the end of the input |
| `ConsoleErr` | `sal.console::ConsoleErr` |

Standard output is buffered and shared with `print`: it is flushed when the program ends normally (also through
`process::exit`), by `flush`, and before input is read; a panic does not flush it. `read_line` reads byte by byte,
so it never consumes input after the line.

## `std.fs`

| Item | |
|---|---|
| `File open([]char)`, `create([]char)`, `append([]char)` | open for reading; for writing (created, emptied); for appending (created) |
| `File` | `sal.fs::File`: `read`, `write`, `seek`, `sync`, and `f->close()`, which must be called |
| `u0 write_all(&mut File, []u8)`, `write_all(&mut File, []char)` | writes everything, retrying partial writes |
| `[u8] read_all([]char)`, `[char] read_text([]char)` | the whole file |
| `u0 write_file([]char path, []u8)`, `write_file([]char path, []char)` | replaces the file's contents |
| `u1 exists([]char)` | whether the path names anything |
| `Metadata metadata([]char)` | `size`, `kind` (`Kind::File`, `Dir`, `Symlink`, `Other`), `modified_s`, `modified_ns` |
| `remove`, `remove_dir`, `create_dir([]char)`, `rename([]char, []char)` | |
| `[[char]] read_dir([]char)` | the names of the entries, without `.` and `..` |

All fallible functions return `!FsErr`. The whole-file functions close the file on every path, also when reading
or writing fails:

```oof
use std.fs
use std.io

u8 main() {
    text := fs::read_text("notes.txt") catch e {
        io::eprintln(f"cannot read notes.txt: {e}")    // e.g. NOT_FOUND
        return 1
    }
    io::println(f"{text.len} bytes")
    0
}
```

## `std.env`

`[[char]] args()` (starting with the program name), `?[char] arg(usize i)`, `usize arg_count()`,
`?[char] var([]char name)` and `[char] current_dir() !EnvErr`. A program that does not use `std.env` gets a C
`main` without parameters: arguments cost nothing unless used.

## `std.time`

| Item | |
|---|---|
| `Duration` | nanoseconds (`ns`): `from_nanos`, `from_micros`, `from_millis`, `from_secs` (saturating at the largest duration); `as_nanos`, `as_micros`, `as_millis`, `as_secs`, `as_secs_f64`; `plus` (saturating), `minus` (saturating at 0) |
| `Instant` | the monotonic clock: `Instant::now()`, `i.elapsed()`, `later.since(earlier)` |
| `i64 unix_nanos()`, `i64 unix_secs()` | the wall clock since 1970-01-01 UTC |
| `u0 sleep(Duration)` | sleeps at least that long, also across interruptions by signals |

## `std.random`

`u0 fill([]mut u8) !RandomErr` and `u64 u64_value() !RandomErr` take randomness from the operating system. `Rng` is
a fast pseudo-random generator (xorshift64, not for cryptography): `Rng::seeded(u64)`, `Rng::from_entropy()`,
`r.next()` and `r.below(n)`.

## `std.process`

`u32 pid()` and `never exit(u8 code)`, which ends the program after flushing standard output, without running
destructors. Other programs are started with a `Command` (*since 0.0.8*):

```oof
use std.io
use std.process::{ Command }

u8 main() {
    mut ls := Command("ls")              // searched in PATH unless the name contains a `/`
    ls.arg("-l")
    status := ls.status()!!              // starts `ls -l` and waits for it
    io::println(f"{status}")             // Exited(code: 0)
    out := Command("date").output()!!    // captures standard output
    io::println(f"{out.stdout.len} bytes")
    0
}
```

| Item | |
|---|---|
| `Command(program)`, `c.arg(a)` | the program and its arguments (copied) |
| `c.pipe_stdin()`, `c.pipe_stdout()`, `c.pipe_stderr()` | connect the stream to a pipe instead of inheriting it |
| `Child c.spawn() !ProcessErr` | starts the program |
| `ExitStatus c.status() !ProcessErr` | starts it and waits |
| `Output c.output() !ProcessErr` | starts it with standard output and error piped, collects both (`out.stdout`, `out.stderr`, `out.status`) as data arrives, so a program that fills one pipe never blocks, and waits |
| `Child` | linear: `ch.pid()`, `ch.take_stdin()`, `ch.take_stdout()`, `ch.take_stderr()` (`?fs::File`), and `ch->wait()`, which closes the pipes not taken and must be called |
| `ExitStatus` | `Exited(code)` or `Signaled(signal)`; `s.success()` |

`ProcessErr` is `( NOT_FOUND, DENIED, INTERRUPTED, INVALID, TOO_MANY, OTHER )`. A
`Child` must be waited for, so no process is left behind unnoticed. Standard output is flushed before a program
starts, so that its output follows what was printed before.

## `std.hash`

*Since 0.0.8.* `Hash` is the trait of values that can be fed to a `Hasher` (FNV-1a over 32 bits: fast, not for
keys an attacker chooses): `u0 .hash(&mut Hasher h)`. The numbers, `char`, `u1`, `[]char`, `[char]`, `[]u8` and
`[u8]` implement it, and `@impl(Hash)` makes the compiler implement it for a struct or an enum (field by field).
`Hasher()` starts a hash, `h.write_u8`, `h.write_u64`, `h.write_bytes`, `h.write_text` feed it and `h.finish()`
gives the result; `hash_of(&x)` does all of it for one value. Equal values (`==`) must feed the same bytes.

## `std.collections`

*Since 0.0.8.* Containers that own their elements. Keys and elements are compared with `==` (the `Eq` trait; text
and bytes implement it) and hashed with `Hash`:

```oof
use std.collections::{ Map }
use std.io

u8 main() {
    mut ages := Map[[char], u32]()
    discard ages.insert("ada".copy(), 36)
    discard ages.insert("alan".copy(), 41)
    key := "ada".copy()
    io::println(f"{ages.get_copy(&key) ?? 0} {ages.len()}")     // 36 2
    0
}
```

| Type | Operations |
|---|---|
| `Map[K: Hash + Eq, V]` | `Map[K, V]()`, `len`, `is_empty`, `contains(&K)`, `insert(K, V) → ?V` (the old value), `remove(&K) → ?V`, `get(&K) → ?&V`, `key_at(i) → ?&K` and `value_at(i) → ?&V` (the entries by position, `0..len`), `clear`; with `V: Copy` `get_copy(&K) → ?V` and `values() → [V]`; with `K: Copy` `keys() → [K]` |
| `Set[T: Hash + Eq]` | `Set[T]()`, `len`, `is_empty`, `contains(&T)`, `insert(T) → u1` (whether it was new), `remove(&T) → u1`, `clear`; with `T: Copy` `elements() → [T]` |
| `Deque[T]` | `Deque[T]()`, `len`, `is_empty`, `push_back`, `push_front`, `pop_back → ?T`, `pop_front → ?T`, `clear`; with `T: Copy` `get_copy(i)`, `front_copy()`, `back_copy()` |
| `Heap[T: Ord]` | `Heap[T]()`, `len`, `is_empty`, `push(T)`, `pop() → ?T` (the largest), `peek() → ?&T`; with `T: Copy` `peek_copy()` |

A `Map` keeps its entries densely, in the order of insertion until a removal moves the last entry into the gap,
with an open-addressing index over them; `keys()` and `values()` list them in that order. `get` returns a link
into the map: the compiler rejects programs that change the map while such a link is still used. The functions
that return elements without removing them otherwise return copies, which keeps the library free of runtime
checks (see the open problems in the release notes for the shapes the analysis cannot prove yet).

## `std.string`

*Since 0.0.8.* Building text into new `[char]`, as methods of `[]char` (*since 0.0.8*, see `std.str`):
`s.copy()`, `s.concat(other)`, `s.to_upper()`, `s.to_lower()`, `s.replace(from, to)` (left to right, without
overlaps), `s.repeat(n)`, and `parts.join(sep)` for a list of `[char]` or of `[]char`. An f-string becomes text
with `f"..".to_str()`.

## `std.str`

Text helpers (characters are bytes; Unicode is planned for `std.utf`). *Since 0.0.8* they are methods of `[]char`,
declared by the standard library ([methods of built-in types](../items/traits.md#the-orphan-rule)); string
literals and growable arrays `[char]` have them too: `s.starts_with(p)`, `s.ends_with(p)`, `s.find(needle)`,
`s.find_char(c)`, `s.rfind_char(c)` (→ `?usize`), `s.contains(needle)`, `s.trim()`, `s.trim_start()`,
`s.trim_end()` (→ subslices of `s`), and the allocating `s.split(char)` and `s.lines()`. `s.parse_u64()` and
`s.parse_i64()` are `std.num::parse` for these types and fail with its `ParseErr` (`EMPTY`, `INVALID_DIGIT`,
`OVERFLOW`, `INVALID_RADIX`); [`std.num`](num.md) parses every integer type in any base. `str::is_space(c)` and
`str::is_digit(c)` classify single characters. The methods exist in a program that uses the module (`use std.str`,
`use std.string`), in all of its modules.

## `std.fs.path`

POSIX paths with `/`. *Since 0.0.8* the borrowed path type `Path` (`@implicit pub ext []char as Path`): string
literals, slices `[]char` and growable arrays `[char]` convert to it implicitly, without a copy. The functions
`[char] join(Path base, Path rest)`, `?Path file_name(Path p)`, `?Path parent(Path p)`, `?Path extension(Path p)` and
`u1 is_absolute(Path p)` are also methods of `Path` (`p.parent()`). Pure functions: nothing touches the file
system. `std.fs` re-exports them (`fs::Path`, `fs::join`, `fs::parent`, ...) and takes its paths as `Path`;
`use std.fs.path` imports the module itself.

## Examples

`compiler/examples/liboof/` has small programs built on these modules: `cat.oof`, `wc.oof`, `copy.oof`, `env.oof`,
`greet.oof`, `run.oof`, `timing.oof` and `random.oof`. Build one with
`oofc build compiler/examples/liboof/cat.oof -o cat`. Only the library functions a program uses are compiled into
it.
