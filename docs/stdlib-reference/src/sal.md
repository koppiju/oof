# sal: the system abstraction layer

`sal` is the small interface through which the library reaches the operating system. Each of its functions is
roughly one system call: no buffering, no retries, no formatting. Programs normally use the `std` modules built on
it ([`std.io`](io.md), [`std.fs`](fs.md), [`std.env`](env.md), [`std.time`](time.md),
[`std.random`](random.md), [`std.process`](process.md)); `sal` is open to them for low-level code:

```oof
use sal.console
use sal.fs::{ File, FsErr }
```

## The interface and its ports

The interface of every `sal` module is fixed by liboof in a *reference module*, `liboof/sal-api/x.oof` for `sal.x`:
declarations only, functions without bodies and handle types without fields (`@linear pub struct File`). A *port*
implements the interface for one kind of target, and `use sal.x` names the port's module. When a program uses a
`sal` module, the compiler checks the port's module against its reference module: it must declare exactly the
public items of the interface, with the same signatures and attributes. So code written against the interface
works on every port.

The only port so far is **`posix`** (`liboof/sal/posix/`), for **Linux** and **macOS** (and in principle the other
Unix systems), written in oof on top of the C library. It is selected for every hosted target; no option selects
another one yet. Where Linux and macOS differ, it calls small C helpers of the compiler's runtime, compiled only
into programs that use them. Its modules `sal.sys` and `sal.codes` are internal to it. The language runtime stands
on the port too: it allocates from `sal.heap`, writes panic messages through `sal.rt` and waits for locks through
`sal.sync`.

## Conventions

- Buffers are slices. Functions that take or fill a buffer are overloaded for text (`[]char`) and binary data
  (`[]u8`).
- Failures are the ids of small error sets, one per module (`FsErr`, `ConsoleErr`, ...). The port maps the system's
  error codes to them; codes without a portable meaning become `OTHER`. The `std` modules re-export these sets, so
  the ids are the same at every layer.
- Handles (`fs::File`, `fs::Dir`, `process::Child`) are [linear](../../language-reference/book/items/structs.html):
  forgetting to close or wait for one is a compile error.
- Functions that cannot be made safe at this level (`sal.heap`, `sal.sync`) are `unsafe`.
- Every function is proven statically: using `sal` adds no entry to the instrumentation report.

## sal.rt

The one module every port must provide.

| Function | Description |
|---|---|
| `pub never abort()` | Ends the program at once, without running destructors or flushing buffered output (`SIGABRT` on POSIX). |
| `pub never exit(u8 code)` | Ends the program with the exit status `code`. Runs no destructors; standard output buffered by the C library is flushed. |
| `pub u0 panic_write([]char bytes)` | Writes `bytes` to the panic output (standard error) as far as possible; failures are ignored. |

## sal.console

```oof
pub errset ConsoleErr ( BROKEN_PIPE, INTERRUPTED, NO_SPACE, INVALID, OTHER )
```

`ConsoleErr`: why console input or output failed. `BROKEN_PIPE`: the other end of the stream is closed (a pipe
whose reader has exited); `INTERRUPTED`: a signal interrupted the operation; `NO_SPACE`: the device or file behind
the stream is full; `INVALID`: the stream is not open or does not allow the operation; `OTHER`: any other failure.

| Function | Description |
|---|---|
| `pub usize write_out([]u8 bytes) !ConsoleErr` | Writes `bytes` to standard output (buffered). Returns the number of bytes written, which may be smaller than `bytes.len`. |
| `pub usize write_out([]char text) !ConsoleErr` | The same for text. |
| `pub usize write_err([]u8 bytes) !ConsoleErr` | Writes `bytes` to standard error (unbuffered). Returns the number of bytes written. |
| `pub usize write_err([]char text) !ConsoleErr` | The same for text. |
| `pub u0 flush() !ConsoleErr` | Writes the buffered standard output. |
| `pub usize read([]mut u8 buf) !ConsoleErr` | Reads from standard input into `buf`, after flushing standard output. Returns the number of bytes read, 0 at the end of the input. |
| `pub usize read([]mut char buf) !ConsoleErr` | The same for text. |

Standard output is buffered in the C library's buffer, which `io::print` shares, so both keep their order. It is
flushed when the program ends normally (also through `sal.rt::exit`), by `flush`, and before every `read`. A panic
does not flush it.

## sal.fs

```oof
pub errset FsErr (
    NOT_FOUND, DENIED, EXISTS, IS_DIR, NOT_DIR, NOT_EMPTY, NO_SPACE, BUSY, TOO_MANY, INTERRUPTED, INVALID,
    UNSUPPORTED, OTHER,
)
```

`FsErr`: why a file system operation failed. `NOT_FOUND`: the path, or a directory on it, does not exist;
`DENIED`: permission denied, or a read-only file system; `EXISTS`: the path exists already (`create_new`,
`create_dir`); `IS_DIR`: a directory where a file is needed; `NOT_DIR`: a component of the path is not a
directory; `NOT_EMPTY`: the directory to remove is not empty; `NO_SPACE`: the device is full or the quota is
exhausted; `BUSY`: in use by the system; `TOO_MANY`: too many open files; `INTERRUPTED`: a signal interrupted the
operation; `INVALID`: an invalid argument (a path longer than 4095 bytes or containing a zero byte, a name buffer
that is too small); `UNSUPPORTED`: the file system does not support the operation; `OTHER`: any other failure.

### Types

| Type | Description |
|---|---|
| `@copy pub struct OpenFlags(pub u1 read, pub u1 write, pub u1 create, pub u1 create_new, pub u1 truncate, pub u1 append)` | How `open` opens a file. `read` and `write` select the access; `create` creates a missing file, `create_new` requires that it does not exist yet, `truncate` empties it, `append` makes every write go to its end. |
| `@copy pub enum Seek(Start(u64 offset), Current(i64 offset), End(i64 offset))` | A position for `File::seek`: an offset from the start, from the current position or from the end. |
| `@copy @impl(Fmt, Eq) pub enum FileKind(File, Dir, Symlink, Other)` | What a path names: a regular file, a directory, a symbolic link (only where links are not followed), anything else (a device, a pipe, a socket). |
| `@copy @impl(Fmt) pub struct Metadata(pub u64 size, pub FileKind kind, pub i64 modified_s, pub u32 modified_ns)` | The size in bytes, the kind and the time of the last modification (seconds and nanoseconds since 1970-01-01 UTC). |
| `@linear pub struct File` | An open file or pipe end. Linear: it must be closed with `f->close()`. |
| `@linear pub struct Dir` | An open directory, read entry by entry with `next`. Linear: it must be closed with `d->close()`. |
| `@copy pub struct DirEntry(pub usize name_len, pub FileKind kind)` | An entry of a directory: the length of its name, which `next` wrote into the caller's buffer, and its kind. |

### Functions

Every function can fail with `FsErr`. Paths are byte strings passed to the system unchanged. Files are opened with
`O_CLOEXEC`; new files get the mode `0666` minus the process's umask.

| Function | Description |
|---|---|
| `pub File open([]char path, OpenFlags flags) !FsErr` | Opens the file `path` as `flags` say. The caller owns the file and must close it. |
| `pub unsafe File from_fd(i32 fd)` | `File::from_fd(fd)`: the file with the open file descriptor `fd`, which it owns from now on (it closes it). Unsafe: nothing else may use or close the descriptor afterwards. |
| `pub usize mut.read([]mut u8 buf) !FsErr` | Reads into `buf` from the current position. Returns the number of bytes read, 0 at the end of the file; it may be fewer than `buf.len` before the end. |
| `pub usize mut.read([]mut char buf) !FsErr` | The same for text. |
| `pub usize mut.write([]u8 bytes) !FsErr` | Writes `bytes`. Returns the number of bytes written, which may be smaller than `bytes.len`. |
| `pub usize mut.write([]char text) !FsErr` | The same for text. |
| `pub u64 mut.seek(Seek to) !FsErr` | Moves the position for the next read or write. Returns the new position from the start. |
| `pub u0 mut.sync() !FsErr` | Writes the file's data through to the storage device. |
| `pub u0 close(Self f) !FsErr` | `f->close()`: closes the file. The handle is released also when closing fails; an error then means that written data may be lost. |
| `pub u8 wait_readable(&File a, &File b) !FsErr` | Waits until `a` or `b` can be read without blocking (data, the end of the file, or an error to report): bit 0 of the result for `a`, bit 1 for `b`. For reading two pipes without one of them filling up while the reader waits on the other. |
| `pub Metadata metadata([]char path) !FsErr` | The metadata of `path`, following symbolic links. |
| `pub Metadata symlink_metadata([]char path) !FsErr` | The metadata of `path` itself, also if it is a symbolic link. |
| `pub u0 remove_file([]char path) !FsErr` | Removes the file `path` (not a directory). |
| `pub u0 remove_dir([]char path) !FsErr` | Removes the empty directory `path`. |
| `pub u0 rename([]char from, []char to) !FsErr` | Renames `from` to `to`, replacing a file `to` if it exists. |
| `pub u0 create_dir([]char path) !FsErr` | Creates the directory `path`; its parent must exist. |
| `pub Dir open_dir([]char path) !FsErr` | Opens the directory `path` for reading its entries. |
| `pub ?DirEntry mut.next([]mut char name) !FsErr` | The next entry other than `.` and `..`, or `none` after the last one. Its name is written to the start of `name` (`INVALID` if it does not fit; 256 bytes always suffice). |
| `pub u0 close(Self d) !FsErr` | `d->close()`: closes the directory; the handle is released also when closing fails. |

## sal.env

```oof
pub errset EnvErr ( NOT_FOUND, DENIED, INVALID, OTHER )
```

`EnvErr`: why the current directory cannot be determined. `NOT_FOUND`: it was removed; `DENIED`: a directory on
its path cannot be read; `INVALID`: the request is invalid on this system; `OTHER`: any other failure.

| Function | Description |
|---|---|
| `pub usize arg_count()` | The number of command-line arguments, including the program name. |
| `pub ?[char] arg(usize i)` | A copy of the command-line argument `i` (0: the program name as it was started), or `none` if there are fewer arguments. |
| `pub ?[char] var([]char name)` | A copy of the value of the environment variable `name`, or `none` if it is not set (or `name` is no valid name). |
| `pub [char] current_dir() !EnvErr` | The current working directory. |

The arguments cost nothing in programs that do not use them: the posix port's `sal.env` receives them through an
*entry hook*, which the compiler emits (with a C `main(int argc, char **argv)`) only in programs that use the
module.

## sal.time

```oof
pub errset TimeErr ( INTERRUPTED, OTHER )
```

`TimeErr`: why sleeping ended early. `INTERRUPTED`: a signal ended the sleep; `OTHER`: any other failure.

| Function | Description |
|---|---|
| `@nowait @nopanic @noalloc pub i64 monotonic_ns()` | Nanoseconds of the monotonic clock: it never goes backwards and is not changed by setting the system time; its starting point is unspecified (usually the boot of the system). |
| `@nowait @nopanic @noalloc pub i64 wall_ns()` | Nanoseconds since 1970-01-01 00:00 UTC by the system's wall clock (which may jump when the time is set). |
| `@nopanic @noalloc pub u0 sleep_ns(u64 ns) !TimeErr` | Sleeps for `ns` nanoseconds; `INTERRUPTED` if a signal ended the sleep early. |

## sal.random

```oof
pub errset RandomErr ( UNSUPPORTED, OTHER )
```

`RandomErr`: why no random bytes could be obtained. `UNSUPPORTED`: the system has no source of randomness;
`OTHER`: any other failure.

| Function | Description |
|---|---|
| `pub u0 fill([]mut u8 buf) !RandomErr` | Fills `buf` with random bytes of the operating system (`getentropy` on POSIX), suitable for keys and seeds. |

## sal.heap

The heap of the port; on POSIX the C library's `malloc`. All functions are unsafe: the caller owns every block it
gets, must not use it after freeing it and must free it exactly once (see
[Unsafe code and FFI](../../language-reference/book/unsafe.html)).

| Item | Description |
|---|---|
| `pub usize MAX_ALIGN = 16` | The largest alignment `alloc` and `realloc` guarantee. |
| `pub unsafe ?#mut u8 alloc(usize size, usize align)` | A new uninitialized block of `size` bytes aligned to `align` (at most `MAX_ALIGN`), or `none` if no memory is left or the alignment is too large. |
| `pub unsafe ?#mut u8 realloc(#mut u8 p, usize size)` | The block `p` resized to `size` bytes, keeping its contents up to the smaller size; `none` if no memory is left (then `p` is unchanged). |
| `pub unsafe u0 free(#mut u8 p)` | Releases the block `p` (from `alloc` or `realloc`). |

## sal.process

```oof
pub errset ProcessErr ( NOT_FOUND, DENIED, INTERRUPTED, INVALID, TOO_MANY, OTHER )
```

`ProcessErr`: why starting or waiting for a program failed. `NOT_FOUND`: no such program; `DENIED`: not
executable, or permission denied; `INTERRUPTED`: a signal interrupted the operation; `INVALID`: an invalid
argument; `TOO_MANY`: too many processes or open files; `OTHER`: any other failure.

| Item | Description |
|---|---|
| `@nowait @nopanic @noalloc pub u32 pid()` | The id of the process. |
| `pub never exit(u8 code)` | Ends the process with the exit status `code`, like `sal.rt::exit`. |
| `@copy @impl(Fmt, Eq) pub enum ExitStatus(Exited(u8 code), Signaled(u8 signal))` | How a process ended: with an exit status, or killed by a signal. |
| `pub u1 .success()` | Whether the process exited with status 0. |
| `@linear pub struct Child` | A started process. Linear: it must be waited for with `c->wait()`. |
| `@linear pub struct Spawned(pub Child child, pub ?fs::File stdin, pub ?fs::File stdout, pub ?fs::File stderr)` | A started process and the parent's ends of the pipes connected to its standard streams (`none` for an inherited stream). Take it apart with `child, stdin, stdout, stderr := s`. |
| `@copy pub struct Pipes(pub u1 stdin, pub u1 stdout, pub u1 stderr)` | Which standard streams of a new process are connected to pipes. |
| `pub Spawned spawn([]char argv, usize argc, Pipes pipes) !ProcessErr` | Starts the program `argv[0]` (searched in `PATH` unless it contains a `/`) with the `argc` arguments in `argv`, each followed by a zero byte (`"ls\0-l\0"`); `argv[0]` is also the program's name for itself. Uses `posix_spawnp` on POSIX. |
| `pub u0 close(?fs::File f)` | Closes `f` if there is one; errors are ignored (the descriptor is released anyway). |
| `pub u32 .pid()` | The id of the child process. |
| `pub ExitStatus wait(Self c) !ProcessErr` | `c->wait()`: waits for the process to end (also across interruptions by signals) and releases it. |

## sal.thread and sal.sync

Starting and joining threads is the job of the runtime (`context` blocks); `sal.thread` and `sal.sync` provide what
it builds on. `sal.sync` is a futex-like waiting primitive on raw pointers, and therefore unsafe: on Linux a futex,
on macOS `os_sync_wait_on_address` (macOS 14.4 and later) or `__ulock_wait`.

| Function | Description |
|---|---|
| `@nopanic @noalloc pub u0 yield_now()` | `sal.thread`: gives the processor to another thread that is ready to run, if there is one. |
| `@nopanic @noalloc pub unsafe u0 wait(#mut u32 addr, u32 expected, u64 timeout_ns)` | `sal.sync`: blocks while `*addr == expected`, until a `wake_one` or `wake_all` on `addr`, at most `timeout_ns` nanoseconds (0: no limit), or spuriously; the caller checks its condition again after every return. |
| `@nowait @nopanic @noalloc pub unsafe u0 wake_one(#mut u32 addr)` | Wakes one thread waiting on `addr`. |
| `@nowait @nopanic @noalloc pub unsafe u0 wake_all(#mut u32 addr)` | Wakes all threads waiting on `addr`. |

## Example

```oof
use std.io
use sal.console
use sal.time

u8 main() {
    n := console::write_out("written by sal.console\n") catch { 0 }
    console::flush() catch {}
    t0 := time::monotonic_ns()
    time::sleep_ns(1_000_000) catch {}
    io::println(f"{n} bytes, slept: {time::monotonic_ns() - t0 >= 1_000_000}")
    0
}
```

```text
written by sal.console
23 bytes, slept: true
```

## Planned

The modules `sal.net` (sockets), `sal.shm` (shared memory) and `sal.vmem` (reserving and protecting pages), more of
`sal.thread`, and the ports `none` (bare metal), `wasi` and `windows`.
