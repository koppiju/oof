# `sal`: the system abstraction layer

> **Preview** (*since 0.0.8*): the port `posix` (Linux, macOS and other Unix systems).

`sal` is the small interface through which the library reaches the operating system. Each of its functions is
roughly one system call: no buffering, no retries, no formatting. Programs normally use the `std` modules built on
it; `sal` is open to them for low-level code.

Conventions:

- Buffers are slices. Functions that take or fill a buffer are overloaded for text (`[]char`) and binary data
  (`[]u8`).
- Failures are error ids of small *enumerating* error sets, one per module (`FsErr`, `ConsoleErr`, …). The port
  maps the system's error codes to them; codes without a portable meaning become `OTHER`.
- Handles (`fs::File`, `fs::Dir`) are [linear](../items/structs.md#linear-structs): forgetting to close one is a
  compile error.
- Functions that cannot be made safe at this level (`sal.heap`) are `unsafe`.
- Every function is proven statically: using `sal` adds no entry to the
  [instrumentation report](../hbc/report.md).

## `sal.rt`

| Function | |
|---|---|
| `never abort()` | ends the program at once (`SIGABRT`), without flushing output |
| `never exit(u8 code)` | ends the program with status `code`; flushes buffered standard output, runs no destructors |
| `u0 panic_write([]char text)` | writes to the panic output (standard error), best effort |

## `sal.console`

`errset ConsoleErr ( BROKEN_PIPE, INTERRUPTED, NO_SPACE, INVALID, OTHER )`

| Function | |
|---|---|
| `usize write_out([]char)`, `usize write_out([]u8)` | writes to standard output; returns the bytes written (may be fewer) |
| `usize write_err([]char)`, `usize write_err([]u8)` | the same for standard error |
| `u0 flush()` | writes the buffered standard output |
| `usize read([]mut char)`, `usize read([]mut u8)` | reads from standard input; 0 at the end of the input |

All of them can fail with `ConsoleErr`. Standard output is buffered in the C library's buffer, which
`io::print` shares, so both keep their order. The buffer is flushed when the program ends normally (also through
`sal.rt::exit`), by `flush`, and before every `read`. Standard error is unbuffered. A panic aborts without
flushing.

## `sal.fs`

```text
errset FsErr ( NOT_FOUND, DENIED, EXISTS, IS_DIR, NOT_DIR, NOT_EMPTY, NO_SPACE, BUSY, TOO_MANY, INTERRUPTED,
               INVALID, UNSUPPORTED, OTHER )
@copy struct OpenFlags(u1 read, u1 write, u1 create, u1 create_new, u1 truncate, u1 append)
@copy enum Seek(Start(u64 offset), Current(i64 offset), End(i64 offset))
@copy enum FileKind(File, Dir, Symlink, Other)
@copy struct Metadata(u64 size, FileKind kind, i64 modified_s, u32 modified_ns)
@linear struct File(..)
@linear struct Dir(..)
@copy struct DirEntry(usize name_len, FileKind kind)
```

| Function | |
|---|---|
| `File open([]char path, OpenFlags flags)` | opens a file; `create_new` fails with `EXISTS` if it exists |
| `usize f.read([]mut u8)`, `f.read([]mut char)` | reads; 0 at the end of the file |
| `usize f.write([]u8)`, `f.write([]char)` | writes; may write fewer bytes than given |
| `u64 f.seek(Seek to)` | moves the position; returns the new one |
| `u0 f.sync()` | writes the data through to the device |
| `u0 f->close()` | consumes the handle (released also on failure) |
| `Metadata metadata([]char)`, `symlink_metadata([]char)` | follows symbolic links, or not |
| `u0 remove_file`, `remove_dir`, `create_dir([]char)`, `rename([]char from, []char to)` | |
| `u8 wait_readable(&File a, &File b)` | waits until one of two files (pipes) can be read: bit 0 for `a`, bit 1 for `b` |
| `Dir open_dir([]char)`, `?DirEntry d.next([]mut char name)`, `u0 d->close()` | directory entries except `.` and `..`; the name is written into the caller's buffer (256 bytes always suffice) |

Every function can fail with `FsErr`. Paths are byte strings passed to the system unchanged (at most 4095 bytes,
no zero byte: otherwise `INVALID`). Files are opened with `O_CLOEXEC`; new files get the mode `0666` minus the
process's umask.

## `sal.env`

| Function | |
|---|---|
| `usize arg_count()` | the number of command-line arguments, including the program name |
| `?[char] arg(usize i)` | argument `i` (0: the program name), `none` past the end |
| `?[char] var([]char name)` | the environment variable `name`, `none` if unset |
| `[char] current_dir() !EnvErr` | the working directory; `errset EnvErr ( NOT_FOUND, DENIED, INVALID, OTHER )` |

The arguments cost nothing in programs that do not use `sal.env`: only then does the compiler emit
`int main(int argc, char **argv)` and store them before the program's `main` runs.

## `sal.time`

| Function | |
|---|---|
| `i64 monotonic_ns()` | nanoseconds of the monotonic clock (never goes backwards; arbitrary start) |
| `i64 wall_ns()` | nanoseconds since 1970-01-01 00:00 UTC by the wall clock |
| `u0 sleep_ns(u64 ns) !TimeErr` | sleeps; `errset TimeErr ( INTERRUPTED, OTHER )`, `INTERRUPTED` when a signal ends it early |

## `sal.random`

`u0 fill([]mut u8 buf) !RandomErr` fills `buf` with random bytes of the operating system (`getentropy`), suitable
for keys and seeds. `errset RandomErr ( UNSUPPORTED, OTHER )`.

## `sal.heap`

`unsafe ?#mut u8 alloc(usize size, usize align)` (alignment at most `MAX_ALIGN` = 16),
`unsafe ?#mut u8 realloc(#mut u8 p, usize size)` and `unsafe u0 free(#mut u8 p)`: the C library's heap. The
caller owns every block it gets (see [Unsafe code and FFI](../unsafe.md)).

## `sal.thread` and `sal.sync`

`sal.thread::yield_now()` gives the processor to another ready thread; starting and joining threads is the job of
the runtime (`context` blocks). `sal.sync` is the waiting primitive the runtime builds its locks on, on raw
pointers and therefore `unsafe`: `wait(#mut u32 addr, u32 expected, u64 timeout_ns)` blocks while
`*addr == expected` until a wake, the timeout (0: none) or spuriously; `wake_one(addr)` and `wake_all(addr)` wake
the waiters. On Linux it is a futex, on macOS `os_sync_wait_on_address` (macOS 14.4 and later) or `__ulock_wait`.

## `sal.process`

`u32 pid()`, the id of the process, and `never exit(u8 code)`, like `sal.rt::exit`.

`Spawned spawn([]char argv, usize argc, Pipes pipes) !ProcessErr` starts the program `argv[0]` with the `argc`
arguments in `argv`, each followed by a zero byte, through `posix_spawnp` (searched in `PATH`). `Pipes(stdin,
stdout, stderr)` selects the streams connected to pipes. The result is linear: `child, stdin, stdout, stderr :=
spawned` gives the `Child` and the parent's pipe ends (`?fs::File`). `ExitStatus c->wait() !ProcessErr` waits for
the process, also across interruptions by signals (the linear handle is consumed, so the process is always
reaped), and returns `Exited(code)` or `Signaled(signal)`. `close(?fs::File)` closes an optional pipe end.
`unsafe File fs::File::from_fd(i32 fd)` turns an open file descriptor into a `File`.

## The interface and its ports

The interface of every SAL module is fixed by liboof, in *reference modules* (`liboof/sal-api/x.oof` for
`sal.x`, *since 0.0.8*): declarations only, functions without bodies, and handle types without fields
(`@linear pub struct File`), whose fields each port supplies. When a program uses a SAL module, the compiler
checks the port's module against its reference module: it must declare exactly the public items of the interface,
with the same signatures and attributes (compared as written, ignoring layout and comments). A mismatch is reported
at the port's module:

```text
error: `open` differs from the SAL interface of `sal.fs`
  = note: the interface declares: pub File open([]char path, OpenFlags flags) !FsErr
```

Public items that the interface does not declare are errors too, so code written against the interface works on
every port. Modules of a port without a reference module (`sal.sys`, `sal.codes` of `posix`) are internal to it.
A struct without a field list is an error everywhere else.

## The port `posix`

The language runtime stands on the port too (design of liboof §7, step 1): it allocates from the port's heap,
writes panic messages through its panic output, starts threads and waits for locks through it. *Since 0.0.12*
it also tells where the stack of the running thread lies (`oofport_stack_extent`, for the
[stack checks](../hbc/stack.md#stack-checks)), and a thread is started with the stack size the program needs
(the [bound](../hbc/stack.md#bounds) of its context), to which the port adds what the thread needs besides. These functions
(`oofport_…`, declared in `oofrt_port_posix.h` and implemented in `oofrt_port_posix.c`) are part of every
program and need no initialization; the header also gives the storage class of thread-local variables
(`OOFPORT_TLS`), used for the runtime's per-thread state and for `@tls` globals. No other part of the runtime or
of the generated code names pthreads or `_Thread_local`, so a port for a board supplies its own pair of files.
The modules `sal.heap`, `sal.rt`, `sal.thread` and `sal.sync` call the same functions. A thread that fails to take a `lock`
a few times waits on the runtime's sequence of lock releases instead of spinning.

The port is written in oof (`liboof/sal/posix/`) on top of the C library. Where Linux and macOS differ — the
location of `errno` (`__errno_location()` on glibc, `__error()` on macOS), the values of the `O_*` and `SEEK_*`
constants, the layouts of `struct stat` and `struct dirent` — it calls small C helpers of the compiler's runtime
(`sal_posix.c`, compiled only into programs that use them) instead of hard-coding layouts. The helpers are declared
[`@noescape`](../items/extern.md#noescape): they use the buffers they are given only during the call, which is what
lets the compiler prove the library's buffers and out-parameters statically.
