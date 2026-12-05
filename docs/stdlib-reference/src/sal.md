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
- Handles (`fs::File`, `fs::Dir`, `fs::DirHandle`, `process::Child`) are [linear](../../language-reference/book/items/structs.html):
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
| `@copy pub struct OpenFlags(pub u1 read, pub u1 write, pub u1 create, pub u1 create_new, pub u1 truncate, pub u1 append, pub Permissions permissions)` | How `open` opens a file. `read` and `write` select the access (neither: reading); `create` creates a missing file, `create_new` requires that it does not exist yet, `truncate` empties it, `append` makes every write go to its end. A created file gets `permissions` minus the umask (*since 0.0.9*; a `Permissions` instead of the bits `u32 mode` since Q99c). |
| `@copy @impl(Fmt, Eq) pub struct Permissions` | Who may read, write and execute a file. On POSIX the permission bits of the mode: `Permissions::from_mode(0o644)` and `p.mode()` convert (bits above `0o7777` are ignored); a port for another system maps them onto its own (`readonly` onto a read-only attribute). Methods: `readonly()`, `set_readonly(u1)` (`false` makes it writable by the owner), `readable(Who)`, `writable(Who)`, `executable(Who)` and their setters `set_readable(Who, u1)`, `set_writable(Who, u1)`, `set_executable(Who, u1)`. *Since 0.0.9.* |
| `@copy @impl(Fmt, Eq) pub enum Who(Owner, Group, Others)` | The classes of users that permissions apply to. *Since 0.0.9.* |
| `@copy pub enum Seek(Start(u64 offset), Current(i64 offset), End(i64 offset))` | A position for `File::seek`: an offset from the start, from the current position or from the end. |
| `@copy @impl(Fmt, Eq) pub enum FileKind(File, Dir, Symlink, Other)` | What a path names: a regular file, a directory, a symbolic link (only where links are not followed), anything else (a device, a pipe, a socket). |
| `@copy @impl(Fmt) pub struct Metadata(pub u64 size, pub FileKind kind, pub Permissions permissions, pub i64 modified_s, pub u32 modified_ns)` | The size in bytes, the kind, the permissions (*since 0.0.9*; `permissions.mode()` gives the POSIX bits, e.g. `0o644`) and the time of the last modification (seconds and nanoseconds since 1970-01-01 UTC). |
| `@linear pub struct File` | An open file or pipe end. Linear: it must be closed with `f->try_close()` (or `f->close()` of `std.fs`). |
| `@linear pub struct Dir` | An open directory, read entry by entry with `next`. Linear: it must be closed with `d->try_close()`. |
| `@copy pub struct DirEntry(pub usize name_len, pub ?FileKind kind)` | An entry of a directory: the length of its name, which `next` wrote into the caller's buffer, and its kind as the listing reports it (`d_type`; a link is not followed), or `none` where the file system does not report kinds in listings (`DT_UNKNOWN`): `symlink_metadata` tells it then (*optional since 0.0.9*). |
| `@linear pub struct DirHandle` | An open directory by which its entries are listed, opened and removed relative to it, never through a symbolic link (`openat`, `unlinkat`). Names given to it are single entries (not empty, not `.` or `..`, without `/`; `INVALID` otherwise), so it never reaches outside its directory, whatever another process does to the paths meanwhile. Linear: it must be closed with `h->try_close()`. *Since 0.0.9.* |

### Functions

Every function can fail with `FsErr`. Paths are byte strings passed to the system unchanged. Files are opened with
`O_CLOEXEC`; new files get the permissions of `OpenFlags` minus the process's umask.

| Function | Description |
|---|---|
| `pub File open([]char path, OpenFlags flags) !FsErr` | Opens the file `path` as `flags` say. The caller owns the file and must close it. |
| `pub unsafe File from_fd(i32 fd)` | `File::from_fd(fd)`: the file with the open file descriptor `fd`, which it owns from now on (it closes it). Unsafe: nothing else may use or close the descriptor afterwards. |
| `pub usize mut.read([]mut u8 buf) !FsErr` | Reads into `buf` from the current position. Returns the number of bytes read, 0 at the end of the file; it may be fewer than `buf.len` before the end. |
| `pub usize mut.read([]mut char buf) !FsErr` | The same for text. |
| `pub usize mut.write([]u8 bytes) !FsErr` | Writes `bytes`. Returns the number of bytes written, which may be smaller than `bytes.len`. |
| `pub usize mut.write([]char text) !FsErr` | The same for text. |
| `pub usize .read_at([]mut u8 buf, u64 offset) !FsErr` | Reads into `buf` from the byte `offset` without moving the position (`pread`); 0 at or after the end. *Since 0.0.9.* |
| `pub usize .read_at([]mut char buf, u64 offset) !FsErr` | The same for text. |
| `pub usize mut.write_at([]u8 bytes, u64 offset) !FsErr` | Writes `bytes` at the byte `offset` without moving the position (`pwrite`); possibly fewer than given. In append mode, Linux writes at the end instead. *Since 0.0.9.* |
| `pub usize mut.write_at([]char text, u64 offset) !FsErr` | The same for text. |
| `pub u64 mut.seek(Seek to) !FsErr` | Moves the position for the next read or write. Returns the new position from the start. |
| `pub u64 .position() !FsErr` | The position for the next read or write, from the start. *Since 0.0.9.* |
| `pub u0 mut.set_len(u64 len) !FsErr` | Truncates the file to `len` bytes or extends it with zeros (`ftruncate`); the position does not change. *Since 0.0.9.* |
| `pub u0 mut.sync() !FsErr` | Writes the file's data and metadata through to the storage device and waits until it is there (`fsync`; on macOS `F_FULLFSYNC`, which also empties the drive's cache, falling back to `fsync` where the file system does not support it). |
| `pub u0 mut.sync_data() !FsErr` | Like `sync`, but the metadata only as far as needed to read the data back (`fdatasync`; macOS: as `sync`). *Since 0.0.9.* |
| `pub Metadata .metadata() !FsErr` | The metadata of the open file (`fstat`). *Since 0.0.9.* |
| `pub u0 mut.set_permissions(Permissions p) !FsErr` | Sets the permissions of the open file (`fchmod`). *Since 0.0.9.* |
| `pub usize mut.copy_range_to(&mut File to, usize max) !FsErr` | Copies at most `max` bytes from the position of this file to that of `to` inside the system and moves both positions (`copy_file_range` on Linux); returns the bytes copied, 0 at the end (and for files of `/proc`, whose size the system reports as 0: finish through a buffer after a 0). `UNSUPPORTED` where the system cannot copy these files this way: every system but Linux, special files, a destination in append mode, different file systems before Linux 5.19; copy through a buffer then. *Since 0.0.9.* |
| `pub File .try_clone() !FsErr` | A second handle to the same open file (`fcntl` with `F_DUPFD_CLOEXEC`), which the caller must close as well: both share the position and the open flags. *Since 0.0.9.* |
| `pub u0 try_close(Self f) !FsErr` | `f->try_close()`: closes the file (named `close` before 0.0.9; `std.fs` adds a `close` that panics on a failure). The handle is released also when closing fails; an error then means that written data may be lost. |
| `pub u8 wait_readable(&File a, &File b) !FsErr` | Waits until `a` or `b` can be read without blocking (data, the end of the file, or an error to report): bit 0 of the result for `a`, bit 1 for `b`. For reading two pipes without one of them filling up while the reader waits on the other. |
| `pub Metadata metadata([]char path) !FsErr` | The metadata of `path`, following symbolic links. |
| `pub Metadata symlink_metadata([]char path) !FsErr` | The metadata of `path` itself, also if it is a symbolic link. |
| `pub u0 set_permissions([]char path, Permissions p) !FsErr` | Sets the permissions of `path`, following symbolic links (`chmod`). *Since 0.0.9.* |
| `pub usize real_path([]char path, []mut char buf) !FsErr` | Writes the absolute form of `path` without symbolic links, `.` and `..` to the start of `buf` and returns its length (`realpath`; `INVALID` if it does not fit, 4096 bytes always suffice). *Since 0.0.9.* |
| `pub u0 symlink([]char target, []char link) !FsErr` | Creates the symbolic link `link` pointing to `target`, stored as given. *Since 0.0.9.* |
| `pub u0 hard_link([]char target, []char link) !FsErr` | Creates the hard link `link` to the file `target` (`linkat` without following a symbolic link `target`, on every system). *Since 0.0.9.* |
| `pub usize read_link([]char path, []mut char buf) !FsErr` | Writes the target of the symbolic link `path` to the start of `buf` and returns its length (`INVALID` for no link or a target that does not fit). *Since 0.0.9.* |
| `pub u0 remove_file([]char path) !FsErr` | Removes the file `path` (not a directory). |
| `pub u0 remove_dir([]char path) !FsErr` | Removes the empty directory `path`. |
| `pub u0 rename([]char from, []char to) !FsErr` | Renames `from` to `to`, replacing a file `to` if it exists. |
| `pub u0 create_dir([]char path) !FsErr` | Creates the directory `path`; its parent must exist. |
| `pub Dir open_dir([]char path) !FsErr` | Opens the directory `path` for reading its entries. |
| `pub ?DirEntry mut.next([]mut char name) !FsErr` | The next entry other than `.` and `..`, or `none` after the last one. Its name is written to the start of `name` (`INVALID` if it does not fit; 256 bytes always suffice). |
| `pub u0 try_close(Self d) !FsErr` | `d->try_close()`: closes the directory; the handle is released also when closing fails. |
| `pub DirHandle open_dir_handle([]char path) !FsErr` | Opens the directory `path` as a handle, not through a symbolic link at its last component (`O_DIRECTORY \| O_NOFOLLOW`): `NOT_DIR` for a link or a non-directory. *Since 0.0.9.* |
| `pub DirHandle .open_subdir([]char name) !FsErr` | Opens the subdirectory `name` as a handle, not following a link (`openat`): `NOT_DIR` if it is no directory, also for a link to one. *Since 0.0.9.* |
| `pub Dir .entries() !FsErr` | A stream over the entries from the first one (`fdopendir` on a duplicate of the descriptor, so the handle stays usable). *Since 0.0.9.* |
| `pub u0 mut.remove_file([]char name) !FsErr` | Removes the entry `name` that is no directory: a file, or a link itself, never its target (`unlinkat`); `IS_DIR` for a directory. *Since 0.0.9.* |
| `pub u0 mut.remove_dir([]char name) !FsErr` | Removes the empty subdirectory `name` (`unlinkat` with `AT_REMOVEDIR`); `NOT_DIR` for a link. *Since 0.0.9.* |
| `pub u0 try_close(Self h) !FsErr` | `h->try_close()`: closes the handle; it is released also when closing fails. *Since 0.0.9.* |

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

The heap of the port; on POSIX the C library's `malloc`. All functions are unsafe: the caller must not use a block
after giving it back (see [Unsafe code and FFI](../../language-reference/book/unsafe.html)). The heap is typed
(*since 0.0.9*): a block holds `count` values of an element type `T`, is aligned for `T` and is an owning raw pointer
`#own T`, which is linear: the compiler makes sure every block is given back exactly once, handed on or deliberately
leaked with `ignore(p)`, and a forgotten block is an error whose hint names `unsafe heap::dealloc(p)` (see
[Owning raw pointers](../../language-reference/book/types/indirection.html#owning-raw-pointers)). Sizes are element
counts; a count whose size in bytes, `count * sizeof(T)`, does not fit into a `usize` fails like a block for which no
memory is left, never with a smaller block. A block for no bytes (`count` 0, or a zero-sized `T` like `u0`) is a real
block too and is given back the same way.

`HeapErr`: why the heap could not hand out a block. `OUT_OF_MEMORY`: no memory is left, or `count * sizeof(T)` does
not fit into a `usize`.

| Function | Description |
|---|---|
| `pub unsafe #own T alloc[T](usize count) !HeapErr` | A new uninitialized block for `count` values of type `T`. |
| `pub unsafe u0 realloc[T](&mut #own T p, usize count) !HeapErr` | Resizes the block `p` in place to `count` values, keeping its contents up to the smaller size; the block may move, `p` then owns the moved one. On an error `p` is unchanged and still owns the old block. |
| `pub unsafe u0 dealloc[T](#own T p)` | Gives the block `p` back and consumes it. |

`realloc` takes a link to the owning pointer, so it resizes a block that lives in a field through `&mut this.buf`
without moving it out of the value. (Until the heap was typed, `alloc(size, align)` returned `?#own u8`,
`realloc(p, size)` returned the resized block and a flag, and `free` gave a block back; calls written that way are
errors that say how to write them now.)

```oof
use std.io
use sal.heap

u8 main() {
    mut #own u32 p = unsafe heap::alloc[u32](16)!!
    unsafe { *p = 7 }
    unsafe heap::realloc(&mut p, 1024) catch e {       // `p` is unchanged on an error
        io::println(f"not resized: {e}")
    }
    io::println(f"{unsafe *p}")
    unsafe heap::dealloc(p)
    0
}
```

```text
7
```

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

## sal.net

*Preview (not in a released version yet).* Sockets with one handle type for every kind of socket, roughly one
system call per function; [`std.net`](net.md) builds the typed sockets and the address types on it.

```text
errset NetErr ( REFUSED, RESET, ABORTED, TIMED_OUT, ADDR_IN_USE, ADDR_NOT_AVAILABLE, UNREACHABLE, NOT_CONNECTED,
                BROKEN_PIPE, WOULD_BLOCK, INTERRUPTED, NOT_FOUND, DENIED, TOO_MANY, INVALID, UNSUPPORTED, OTHER )
@copy enum Domain(V4, V6, Unix)
@copy enum Kind(Stream, Datagram)
@copy struct SockAddr(u8 family, u64 hi, u64 lo, u16 port, u32 flowinfo, u32 scope_id)
@copy enum Shutdown(Read, Write, Both)
@copy enum Opt(NoDelay, KeepAlive, ReuseAddr, Broadcast, NonBlocking, ReadTimeout, WriteTimeout, Ttl, V6Only,
               MulticastLoop, MulticastTtl, RecvBuffer, SendBuffer)
@linear struct Socket(..)
@linear struct Lookup(..)
```

| Function | |
|---|---|
| `Socket open(Domain, Kind, u1 nonblocking)` | a new socket: close-on-exec, and without SIGPIPE (see below) |
| `s.bind(SockAddr)`, `s.bind_unix([]char path)`, `s.listen(u32 backlog)` | |
| `(Socket, SockAddr) s.accept()` | the new socket is blocking on every system |
| `u1 s.connect(SockAddr, i64 timeout_ns)` | `timeout_ns >= 0`: waits at most that long (`TIMED_OUT`); negative: as the socket's mode says, `false` while a non-blocking connect is in progress |
| `s.connect_unix([]char path)` | |
| `usize s.recv([]mut u8 / []mut char, u1 peek)`, `usize s.send([]u8 / []char)` | 0 at the end of a stream |
| `(usize, SockAddr) s.recv_from([]mut u8, u1 peek)`, `usize s.send_to([]u8, SockAddr)` | datagrams |
| `s.shutdown(Shutdown)`, `SockAddr s.local_addr()`, `s.peer_addr()` | |
| `s.set_option(Opt, i64)`, `i64 s.option(Opt)` | switches 0/1, timeouts in nanoseconds (0: none), counts |
| `?NetErr s.take_error()` | the pending error (`SO_ERROR`), cleared |
| `s.membership(u1 join, SockAddr group, SockAddr iface)` | multicast groups (IPv6: the interface index in `iface.scope_id`) |
| `i32 s.fd()`, `i32 s->into_fd()`, `unsafe Socket from_fd(i32)` | raw descriptors |
| `s->try_close()` | consumes the handle (released also on failure) |
| `usize poll([]i32 fds, []u8 interest, []mut u8 ready, i64 timeout_ns)` | readiness of several descriptors (`READABLE`, `WRITABLE`; `HANGUP`, `ERROR` in `ready`) |
| `Lookup resolve([]char host, u16 port, Kind)`, `?SockAddr l.next()`, `l->close()` | name resolution (`getaddrinfo`), read address by address |

`SockAddr` is the port-independent form of an address: `family` 4 or 6 (0: none, as for the peer of a Unix socket),
the IP address in `hi` and `lo` (IPv4 in the low 32 bits of `lo`). The functions that cannot wait (`open`, `bind`,
`listen`, `shutdown`, the addresses and options, `try_close`) are `@nowait @nopanic @noalloc`; `accept`, `connect`, the
transfers, `poll` and `resolve` may wait.

The port maps the differences between Linux and macOS in a C helper (`sal_posix_net.c`, compiled only into programs
that use sockets): socket addresses (BSD systems have a length byte `sin_len`), `SOCK_CLOEXEC`/`SOCK_NONBLOCK` and
`accept4` where they exist and `fcntl` otherwise, and SIGPIPE: a write to a connection whose peer has closed fails
with `BROKEN_PIPE` and never kills the process (`MSG_NOSIGNAL` on Linux, the socket option `SO_NOSIGPIPE` on macOS).
A read or write timeout on a blocking socket is reported as `TIMED_OUT`, `WOULD_BLOCK` only for non-blocking sockets.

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

The modules `sal.shm` (shared memory) and `sal.vmem` (reserving and protecting pages), more of
`sal.thread`, and the ports `none` (bare metal), `wasi` and `windows`.
