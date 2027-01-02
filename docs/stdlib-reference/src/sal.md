# sal: the system abstraction layer

The functions through which the library reaches the operating system. Each one does roughly what one call of the system
does: it does not buffer, retry or format anything. Programs normally use the modules of `std` that are built on it,
such as [`std.io`](io.md), [`std.fs`](fs.md) and [`std.net`](net.md). Use `sal` directly for low-level code, or if you
need exactly one call of the system.

```oof
use std.io
use sal.console
use sal.time

u8 main() {
    discard console::write_out("written by sal.console\n") catch { 0 }
    start := time::monotonic_ns()
    time::sleep_ns(1_000_000) catch {}
    io::println(time::monotonic_ns() - start >= 1_000_000)
    0
}
```

```text
written by sal.console
true
```

## Common rules

- Every module has an enum for its errors, such as `FsErr`. The errors of the system are translated to its variants;
  those without a counterpart become `Other`. `std` re-exports these types, so an error looks the same everywhere.
- Functions with a buffer exist for text (`[]char`) and for bytes (`[]u8`).
- Files, directories and sockets are closed when they go out of scope; an error is ignored then. `try_close` returns it. A
  started program is a [linear type](../../language-reference/book/ownership/lifecycle.html) and must be waited for.
- Functions that can only be used correctly if the caller keeps certain rules are
  [`unsafe`](../../language-reference/book/unsafe.html).

## Ports

The interface described here is the same on every system. What is behind it is called a *port*. There is one port, `posix`,
for Linux, macOS and Windows; it uses the C library, and on Windows also the functions of the system. The compiler selects it
by itself, and checks that it offers exactly this interface.

Unix sockets, owners and groups of files, and permissions other than read-only do not exist on Windows.

## sal.console

Standard input, standard output, standard error and the terminal. Programs use [`std.io`](io.md) and
[`std.io`](io.md#the-terminal).

### `ConsoleErr` {#console-ConsoleErr}

```oof,item
@copy
pub enum ConsoleErr(
    /// The other end of the stream is closed (a pipe whose reader has exited).
    BrokenPipe,
    /// A signal interrupted the operation before anything was transferred.
    Interrupted,
    /// The device or file behind the stream is full.
    NoSpace,
    /// The stream is not open or does not allow the operation.
    Invalid,
    /// Standard input or output is not a terminal, so terminal control (raw mode, the size) is not available.
    NotTerminal,
    /// The terminal is already in raw mode.
    Busy,
    /// Any other failure of the system.
    Other,
)
```

Why console input or output failed. `std.io` re-exports it as `io::ConsoleErr`.

### `write_out` {#console-write_out}

```oof,item
pub usize write_out([]u8 bytes) !ConsoleErr
pub usize write_out([]char text) !ConsoleErr
```

Writes `bytes` to standard output (buffered, see `flush`). Returns the number of bytes written, which may be smaller
than `bytes.len`: call it again with the rest. The slice is only read during the call.

### `write_err` {#console-write_err}

```oof,item
pub usize write_err([]u8 bytes) !ConsoleErr
pub usize write_err([]char text) !ConsoleErr
```

Writes `bytes` to standard error (unbuffered). Returns the number of bytes written, which may be smaller than
`bytes.len`.

### `flush` {#console-flush}

```oof,item
pub u0 flush() !ConsoleErr
```

Writes the buffered standard output. Standard output is also flushed when the program ends normally (not after a
panic) and before every `read`.

### `print_result` {#console-print_result}

```oof,item
@nopanic pub u0 print_result() !ConsoleErr
```

The first write error of the `try_` prints of this thread (`io::try_println` and its friends) since the last call,
which forgets it. The compiler ends every `try_` print with it.

### `read` {#console-read}

```oof,item
pub usize read([]mut u8 buf) !ConsoleErr
pub usize read([]mut char buf) !ConsoleErr
```

Reads from standard input into the start of `buf`, after flushing standard output. Returns the number of bytes read
(at most `buf.len`), 0 at the end of the input; it may return fewer bytes than are available.

### `is_terminal` {#console-is_terminal}

```oof,item
pub u1 is_terminal()
```

Whether standard input and standard output are both terminals.

### `size` {#console-size}

```oof,item
pub (u16, u16) size() !ConsoleErr
```

The size of the terminal in columns and rows: `NotTerminal` if standard output and input are no terminals.

### `enter_raw` {#console-enter_raw}

```oof,item
pub u0 enter_raw([]char leave) !ConsoleErr
```

Switches the terminal to raw mode: input byte by byte without echo and line editing, keys like Ctrl-C as bytes,
output without processing. `leave` (at most `LEAVE_CAP` bytes, else `Invalid`) is written to standard output when
raw mode ends, before the saved mode is restored: the escape sequence that undoes what the program set up, such as
an alternate screen. `NotTerminal` without a terminal, `Busy` if raw mode is already on.

### `leave_raw` {#console-leave_raw}

```oof,item
pub u0 leave_raw()
```

Writes the buffered output and the `leave` bytes of `enter_raw` and restores the mode saved by it; nothing if raw
mode is off.

### `LEAVE_CAP` {#console-LEAVE_CAP}

```oof,item
pub usize LEAVE_CAP = 256
```

The largest number of `leave` bytes `enter_raw` accepts.

### `wait_input` {#console-wait_input}

```oof,item
pub u1 wait_input(i64 timeout_ns) !ConsoleErr
```

Waits until standard input has bytes to read (or is at its end), at most `timeout_ns` nanoseconds (negative: no
limit), after flushing standard output. False after the timeout, and when a signal interrupted the wait, such as a
change of the terminal's size in raw mode (see `take_resized`).

### `take_resized` {#console-take_resized}

```oof,item
pub u1 take_resized()
```

Whether the size of the terminal changed since the last call, while raw mode was on; resets the flag.

## sal.env

The environment of the program. Programs use [`std.process`](process.md).

### `EnvErr` {#env-EnvErr}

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

Why the current directory cannot be determined. `std.process` re-exports it as `process::EnvErr`.

### `arg_count` {#env-arg_count}

```oof,item
pub usize arg_count()
```

The number of command-line arguments, including the program name (so at least 1 on POSIX).

### `arg` {#env-arg}

```oof,item
pub ?[char] arg(usize i)
```

A copy of the command-line argument `i` (0: the program name as it was started), or `none` if there are fewer
arguments. The caller owns the returned text.

### `var` {#env-var}

```oof,item
pub ?[char] var([]char name)
```

A copy of the value of the environment variable `name`, or `none` if it is not set (or `name` is not a valid name,
for example because it contains `=` or a zero byte).

### `current_dir` {#env-current_dir}

```oof,item
@nopanic pub [char] current_dir() !EnvErr | HeapErr
```

The absolute path of the current working directory, as a new string.

Errors: `NotFound` if the directory was removed, `Denied` if a directory on its path cannot be read, `Other`
otherwise; `HeapErr::OutOfMemory` if no memory is left for the path.

## sal.fs

Files and directories. Programs use [`std.fs`](fs.md). Paths are plain texts here and are passed to the system unchanged.

### `FsErr` {#fs-FsErr}

```oof,item
@copy
pub enum FsErr(
    /// The path, or a directory on it, does not exist.
    NotFound,
    /// Permission denied, or the file system is read-only.
    Denied,
    /// The path exists already (`create_new`, `create_dir`).
    Exists,
    /// The path names a directory where a file is needed.
    IsDir,
    /// A component of the path is not a directory, or the path is not one where a directory is needed.
    NotDir,
    /// The directory to remove is not empty.
    NotEmpty,
    /// The device is full, or the quota is exhausted.
    NoSpace,
    /// The file or directory is in use by the system.
    Busy,
    /// Too many files are open in the process or the system.
    TooMany,
    /// A signal interrupted the operation.
    Interrupted,
    /// An invalid argument: a path longer than 4095 bytes or containing a zero byte, a closed handle, a name buffer
    /// that is too small.
    Invalid,
    /// The file system or the system does not support the operation.
    Unsupported,
    /// Any other failure of the system.
    Other,
)
```

Why a file system operation failed. `std.fs` and `std.process` re-export it.

### `OpenFlags` {#fs-OpenFlags}

```oof,item
@copy
pub struct OpenFlags(
    /// Open for reading.
    pub u1 read,
    /// Open for writing.
    pub u1 write,
    /// Create the file if it is missing.
    pub u1 create,
    /// Create the file, `Exists` if it exists already; checking and creating are one step.
    pub u1 create_new,
    /// Empty an existing file.
    pub u1 truncate,
    /// Open for writing, every write going to the end.
    pub u1 append,
    /// The permissions of a file that `open` creates (usually `0o666`), minus those of the process's umask.
    pub Permissions permissions,
)
```

How `open` opens a file. `File::open`, `File::create` and `File::append` of `std.fs` choose the usual
combinations, `std.fs::OpenOptions` any other.

### `Permissions` {#fs-Permissions}

```oof,item
@copy @impl(Fmt, Eq)
pub struct Permissions
```

The permissions of a file: which classes of users (`Who`) may read, write and execute it. Every port maps them
onto its system; on POSIX systems they are the permission bits of the file mode (`0o644`: the owner may read and
write, everyone else may read), which `from_mode` and `mode` convert from and to. A copy: the setters change only
the value, `set_permissions` of a file or path applies it.

### `Who` {#fs-Who}

```oof,item
@copy @impl(Eq)
pub enum Who(
    /// The owner of the file.
    Owner,
    /// The members of the file's group.
    Group,
    /// Everyone else.
    Others,
)
```

A class of users that permissions apply to.

### `Permissions::from_mode` {#fs-Permissions-from_mode}

```oof,item
pub Permissions from_mode(u32 mode)
```

The permissions with the POSIX permission bits `mode` (e.g. `0o644`; bits above `0o7777` are ignored).

### `Permissions::mode` {#fs-Permissions-mode}

```oof,item
pub u32 .mode()
```

The POSIX permission bits (e.g. `0o644`).

### `Permissions::readonly` {#fs-Permissions-readonly}

```oof,item
pub u1 .readonly()
```

Whether nobody may write the file.

### `Permissions::set_readonly` {#fs-Permissions-set_readonly}

```oof,item
pub u0 mut.set_readonly(u1 readonly)
```

Makes the file writable by nobody (`true`) or by its owner (`false`; the others' write permissions stay as
they are).

### `Permissions::readable` {#fs-Permissions-readable}

```oof,item
pub u1 .readable(Who who)
```

Whether `who` may read the file.

### `Permissions::writable` {#fs-Permissions-writable}

```oof,item
pub u1 .writable(Who who)
```

Whether `who` may write the file.

### `Permissions::executable` {#fs-Permissions-executable}

```oof,item
pub u1 .executable(Who who)
```

Whether `who` may execute the file (or, for a directory, enter it).

### `Permissions::set_readable` {#fs-Permissions-set_readable}

```oof,item
pub u0 mut.set_readable(Who who, u1 on)
```

Allows (`true`) or forbids (`false`) `who` to read the file.

### `Permissions::set_writable` {#fs-Permissions-set_writable}

```oof,item
pub u0 mut.set_writable(Who who, u1 on)
```

Allows (`true`) or forbids (`false`) `who` to write the file.

### `Permissions::set_executable` {#fs-Permissions-set_executable}

```oof,item
pub u0 mut.set_executable(Who who, u1 on)
```

Allows (`true`) or forbids (`false`) `who` to execute the file (or, for a directory, to enter it).

### `Seek` {#fs-Seek}

```oof,item
@copy
pub enum Seek(
    /// `offset` bytes from the start of the file.
    Start(u64 offset),
    /// `offset` bytes from the current position (negative: backwards).
    Current(i64 offset),
    /// `offset` bytes from the end of the file (negative: before the end).
    End(i64 offset),
)
```

A position for `File::seek`: an offset from the start, from the current position or from the end.

### `FileKind` {#fs-FileKind}

```oof,item
@copy @impl(Eq)
pub enum FileKind(
    /// A regular file.
    File,
    /// A directory.
    Dir,
    /// A symbolic link (only reported where links are not followed: `symlink_metadata`, directory entries).
    Symlink,
    /// Anything else: a device, a pipe, a socket.
    Other,
)
```

What a path names. `std.fs` re-exports it as `fs::Kind`.

### `Metadata` {#fs-Metadata}

```oof,item
@copy @impl(Fmt)
pub struct Metadata(
    /// The size in bytes.
    pub u64 size,
    /// What the path names: a file, a directory, a symbolic link or something else.
    pub FileKind kind,
    /// Who may read, write and execute the file.
    pub Permissions permissions,
    /// The time of the last modification: the seconds since 1970-01-01 00:00 UTC.
    pub i64 modified_s,
    /// The nanoseconds after `modified_s`.
    pub u32 modified_ns,
    /// The number of the user who owns the file, on a POSIX system.
    pub u32 uid,
    /// The number of the group of the file, on a POSIX system.
    pub u32 gid,
)
```

The metadata of a file: its size in bytes, its kind, its permissions (`permissions.mode()` gives the POSIX bits,
e.g. `0o644`), the time of its last modification (`modified_s` seconds and `modified_ns` nanoseconds since
1970-01-01 00:00 UTC), and the numbers of its owner (`uid`) and group (`gid`) on a POSIX system. A copy: it does not
change when the file does.

### `File` {#fs-File}

```oof,item
pub struct File
```

An open file, or one end of a pipe. Affine: a file is closed when it goes out of scope, ignoring a failure to close;
`f->try_close()` closes it earlier and returns that failure (`f->close()` of `std.fs` panics on it), which matters
for a written file: data may be lost. Only one handle owns the descriptor, so a `File` cannot be copied.

### `open` {#fs-open}

```oof,item
pub File open([]char path, OpenFlags flags) !FsErr
```

Opens the file `path` as `flags` say. The path is a byte string passed to the system unchanged. The caller owns the
returned file, which is closed when it goes out of scope.

Errors: `NotFound`, `Denied`, `Exists` (with `create_new`), `IsDir` (a directory opened for writing), `NotDir`,
`TooMany`, `NoSpace`, `Invalid` (path too long or containing a zero byte), `Other`.

### `File::from_fd` {#fs-File-from_fd}

```oof,item
pub unsafe File from_fd(i32 fd)
```

The file with the open file descriptor `fd`, which it owns from now on (it closes it). Unsafe: nothing else may
use or close the descriptor afterwards.

### `File::read` {#fs-File-read}

```oof,item
pub usize mut.read([]mut u8 buf) !FsErr
pub usize mut.read([]mut char buf) !FsErr
```

Reads into the start of `buf` from the current position. Returns the number of bytes read, 0 at the end of the
file; it may be fewer than `buf.len` even before the end.

### `File::write` {#fs-File-write}

```oof,item
pub usize mut.write([]u8 bytes) !FsErr
pub usize mut.write([]char text) !FsErr
```

Writes `bytes` at the current position (at the end in append mode). Returns the number of bytes written, which
may be smaller than `bytes.len`: `write_all` of `std.io::Write` repeats until everything is written.

### `File::read_at` {#fs-File-read_at}

```oof,item
pub usize .read_at([]mut u8 buf, u64 offset) !FsErr
pub usize .read_at([]mut char buf, u64 offset) !FsErr
```

Reads into the start of `buf` from the byte `offset` of the file, without moving the position for `read` and
`write`. Returns the number of bytes read, 0 at or after the end of the file; it may be fewer than `buf.len`
even before the end. Pipes have no offsets (`Other` or `Invalid`); `Invalid` for an offset beyond `i64::MAX`.

### `File::write_at` {#fs-File-write_at}

```oof,item
pub usize mut.write_at([]u8 bytes, u64 offset) !FsErr
pub usize mut.write_at([]char text, u64 offset) !FsErr
```

Writes `bytes` at the byte `offset` of the file, without moving the position for `read` and `write`; a gap
after the end reads as zeros. Returns the number of bytes written, which may be smaller than `bytes.len`. In
append mode, Linux writes at the end instead. Pipes have no offsets (`Other` or `Invalid`).

### `File::seek` {#fs-File-seek}

```oof,item
pub u64 mut.seek(Seek to) !FsErr
```

Moves the position for the next read or write. Returns the new position, counted from the start. `Invalid` for a
position before the start; pipes cannot seek (`Other` or `Invalid`).

### `File::position` {#fs-File-position}

```oof,item
pub u64 .position() !FsErr
```

The position for the next read or write, counted from the start. Pipes have none (`Other` or `Invalid`).

### `File::set_len` {#fs-File-set_len}

```oof,item
pub u0 mut.set_len(u64 len) !FsErr
```

Truncates the file to `len` bytes, or extends it with zeros. The position does not change, also when it lies
beyond the new end. Errors: `Invalid` (not open for writing, or `len` beyond `i64::MAX`), `NoSpace`, `Other`.

### `File::sync` {#fs-File-sync}

```oof,item
pub u0 mut.sync() !FsErr
```

Writes the file's data and metadata through to the storage device and waits until it is there, also out of the
drive's own cache where the system can ask for that (macOS).

### `File::sync_data` {#fs-File-sync_data}

```oof,item
pub u0 mut.sync_data() !FsErr
```

Writes the file's data through to the storage device, like `sync`, but its metadata only as far as needed to
read the data back (the size, not the modification time). Faster than `sync` where the system distinguishes
the two (Linux; macOS does not).

### `File::metadata` {#fs-File-metadata}

```oof,item
pub Metadata .metadata() !FsErr
```

The size, kind, permissions, modification time, owner and group of the open file. Errors: `Other`.

### `File::set_permissions` {#fs-File-set_permissions}

```oof,item
pub u0 mut.set_permissions(Permissions p) !FsErr
```

Sets the permissions of the open file to `p`. Errors: `Denied` (not the owner), `Other`.

### `File::copy_range_to` {#fs-File-copy_range_to}

```oof,item
pub usize mut.copy_range_to(&mut File to, usize max) !FsErr
```

Copies at most `max` bytes from the position of this file to the position of `to` inside the system, without
passing them through the program, and moves both positions; the file system may share the data between the
files instead of copying it (reflinks on Btrfs and XFS). Returns the number of bytes copied, 0 at the end of
this file, but also for files whose size the system does not know (those of `/proc` on Linux): a caller that
copies a whole file finishes the copy through a buffer after a 0, which then ends at once at a real end.
`Unsupported` where the system cannot copy between these files this way (every system but Linux; on Linux
special files, a destination in append mode, different file systems before Linux 5.19): copy through a
buffer instead, from the positions where this stopped. Errors besides: `NoSpace`, `IsDir`, `Invalid`,
`Other`.

### `File::try_clone` {#fs-File-try_clone}

```oof,item
@nopanic pub File .try_clone() !FsErr
```

A second handle to the same open file, which the caller owns: both share the position, so a
read or seek through one moves it for the other, and the open flags (append mode). The file stays open until
both are closed. The new descriptor is not inherited by started programs. Errors: `TooMany`, `Other`.

### `File::try_close` {#fs-File-try_close}

```oof,item
@nopanic pub u0 try_close(Self f) !FsErr
```

Closes the file: `f->try_close()`. Consumes the handle, which is released also when closing fails; an error
then means that written data may be lost. `std.fs` adds `f->close()`, which panics on that rare failure.

### `File::drop` {#fs-File-drop}

```oof,item
@implicit pub u0 drop(Self self)
```

Closes the file and ignores a failure: runs by itself wherever a file is destroyed (it goes out of scope, is
overwritten or given up with `discard f`), also where an error leaves a function. Use `try_close` where the
result matters: a failed close of a written file means that data may be lost.

### `wait_readable` {#fs-wait_readable}

```oof,item
pub u8 wait_readable(&File a, &File b) !FsErr
```

Waits until `a` or `b` can be read without blocking (data is there, the end of the file, or an error to report).
Returns a bit set: bit 0 for `a`, bit 1 for `b`. For reading two pipes at once without one of them filling up while
the reader waits on the other; `Interrupted` if a signal ends the wait.

### `is_separator` {#fs-is_separator}

```oof,item
pub u1 is_separator(char c)
```

Whether `c` separates the components of a path: `/`, and on Windows also `\`.

### `root_len` {#fs-root_len}

```oof,item
pub usize root_len([]char path)
```

The length of the root at the start of `path`, the part above which there is no directory; 0 if it has none. The
root is `/`, and on Windows also a drive (`C:/`, or `C:` alone) or a share of another computer (`//server/share/`).

### `is_absolute` {#fs-is_absolute}

```oof,item
pub u1 is_absolute([]char path)
```

Whether `path` starts at a root that does not depend on the current directory. On Windows, this needs a drive or a
share: `/dir` is on the current drive.

### `metadata` {#fs-metadata}

```oof,item
pub Metadata metadata([]char path) !FsErr
```

The metadata of `path`, following symbolic links. Errors: `NotFound`, `Denied`, `NotDir`, `Invalid`, `Other`.

### `symlink_metadata` {#fs-symlink_metadata}

```oof,item
pub Metadata symlink_metadata([]char path) !FsErr
```

The metadata of `path` itself: for a symbolic link, the link (`kind` is `Symlink`), not its target.

### `user_name` {#fs-user_name}

```oof,item
pub usize user_name(u32 uid, []mut char buf) !FsErr
```

Writes the name of the user `uid` of a POSIX system into the start of `buf`; returns its length. `buf` also holds what
the system reads besides the name, so 1024 bytes are a good start. The names can come from a server on the network.
Errors: `NotFound` (no user has this number), `Invalid` (`buf` is too small), `Other`.

### `group_name` {#fs-group_name}

```oof,item
pub usize group_name(u32 gid, []mut char buf) !FsErr
```

Writes the name of the group `gid` of a POSIX system into the start of `buf`, like `user_name`. The system reads the
members of the group too, so a large group needs a large `buf`.

### `set_permissions` {#fs-set_permissions}

```oof,item
pub u0 set_permissions([]char path, Permissions p) !FsErr
```

Sets the permissions of `path`, following symbolic links, to `p`. Errors: `NotFound`, `Denied` (not the owner),
`NotDir`, `Invalid`, `Other`.

### `real_path` {#fs-real_path}

```oof,item
pub usize real_path([]char path, []mut char buf) !FsErr
```

Writes the absolute form of `path` without symbolic links, `.` and `..` components to the start of `buf` and
returns its length; `Invalid` if it does not fit (4096 bytes always suffice). The path must exist. Errors:
`NotFound`, `Denied`, `NotDir`, `Invalid`, `Other`.

### `symlink` {#fs-symlink}

```oof,item
pub u0 symlink([]char target, []char link) !FsErr
```

Creates the symbolic link `link` pointing to `target`. The target is stored as given: a relative target is
resolved from the directory of the link when the link is followed, and it need not exist. Errors: `Exists`,
`NotFound` (missing directory of `link`), `Denied`, `NotDir`, `NoSpace`, `Invalid`, `Unsupported`, `Other`.

### `hard_link` {#fs-hard_link}

```oof,item
pub u0 hard_link([]char target, []char link) !FsErr
```

Creates the hard link `link` to the existing file `target`: a second name for the same file, which stays until
every name is removed. A symbolic link `target` is linked itself, not followed; a directory cannot be linked.
Errors: `Exists`, `NotFound`, `Denied` (also for a directory), `NotDir`, `NoSpace`, `Invalid`, `Unsupported`
(the file system has no hard links), `Other` (`target` on another file system, or with the most links the file
system allows).

### `read_link` {#fs-read_link}

```oof,item
pub usize read_link([]char path, []mut char buf) !FsErr
```

Writes the target of the symbolic link `path`, as it was stored, to the start of `buf` and returns its length;
`Invalid` if `path` is no symbolic link or the target does not fit (4096 bytes always suffice). Errors:
`NotFound`, `Denied`, `NotDir`, `Invalid`, `Other`.

### `remove_file` {#fs-remove_file}

```oof,item
pub u0 remove_file([]char path) !FsErr
```

Removes the file `path`. `IsDir` (or `Denied` on some systems) for a directory: use `remove_dir`.

### `remove_dir` {#fs-remove_dir}

```oof,item
pub u0 remove_dir([]char path) !FsErr
```

Removes the empty directory `path`. `NotEmpty` if it has entries, `NotDir` if it is no directory.

### `rename` {#fs-rename}

```oof,item
pub u0 rename([]char from, []char to) !FsErr
```

Renames `from` to `to`, replacing a file `to` if it exists. Both must be on the same file system (`Other`
otherwise).

### `create_dir` {#fs-create_dir}

```oof,item
pub u0 create_dir([]char path) !FsErr
```

Creates the directory `path`; its parent must exist (`NotFound` otherwise). `Exists` if `path` exists already.

### `Dir` {#fs-Dir}

```oof,item
pub struct Dir
```

An open directory, read entry by entry with `next`. Affine: it is closed when it goes out of scope, ignoring a
failure to close; `d->try_close()` closes it earlier and returns that failure.

### `DirEntry` {#fs-DirEntry}

```oof,item
@copy
pub struct DirEntry(pub usize name_len, pub ?FileKind kind)
```

An entry of a directory, from `Dir::next`: the length of its name, which `next` wrote into the caller's buffer, and
its kind as the listing reports it (a symbolic link is not followed), or `none` where the file system does not
report kinds in listings: `symlink_metadata` tells it then.

### `open_dir` {#fs-open_dir}

```oof,item
pub Dir open_dir([]char path) !FsErr
```

Opens the directory `path` for reading its entries. The caller owns the returned handle, which is closed when it
goes out of scope. Errors:
`NotFound`, `Denied`, `NotDir`, `TooMany`, `Invalid`, `Other`.

### `Dir::next` {#fs-Dir-next}

```oof,item
pub ?DirEntry mut.next([]mut char name) !FsErr
```

The next entry other than `.` and `..`, or `none` after the last one. Its name is written to the start of `name`
(the entry says how long it is); `Invalid` if it does not fit. 768 bytes always suffice.

### `Dir::try_close` {#fs-Dir-try_close}

```oof,item
@nopanic pub u0 try_close(Self d) !FsErr
```

Closes the directory: `d->try_close()`. Consumes the handle, which is released also when closing fails.

### `Dir::drop` {#fs-Dir-drop}

```oof,item
@implicit pub u0 drop(Self self)
```

Closes the directory and ignores a failure: runs by itself wherever a directory is destroyed (it goes out of
scope, is overwritten or given up with `discard d`), also where an error leaves a function.

### `DirHandle` {#fs-DirHandle}

```oof,item
pub struct DirHandle
```

An open directory by which its entries are listed, opened and removed: names given to its methods are resolved in
this directory, whatever happens to the path it was opened by. A name is a single entry: not empty, not `.` or `..`,
without `/` (`Invalid` otherwise), so a handle never reaches outside its directory, and symbolic links are never
followed. For walking a tree that another process may change at the same time (`Path::remove_dir_all`). Affine: it
is closed when it goes out of scope, ignoring a failure to close; `h->try_close()` closes it earlier and returns
that failure.

### `open_dir_handle` {#fs-open_dir_handle}

```oof,item
pub DirHandle open_dir_handle([]char path) !FsErr
```

Opens the directory `path` as a handle, not through a symbolic link at its last component (links on the way to it
are followed). The caller owns the returned handle, which is closed when it goes out of scope. Errors: `NotDir`
(also for a symbolic link), `NotFound`, `Denied`, `TooMany`, `Invalid`, `Other`.

### `DirHandle::open_subdir` {#fs-DirHandle-open_subdir}

```oof,item
pub DirHandle .open_subdir([]char name) !FsErr
```

Opens the subdirectory `name` of this directory as a handle, not following a symbolic link: `NotDir` if the
entry is no directory, also when it is a link to one. The caller owns the returned handle. Errors: `NotDir`,
`NotFound`, `Denied`, `TooMany`, `Invalid` (no single entry name), `Other`.

### `DirHandle::entries` {#fs-DirHandle-entries}

```oof,item
pub Dir .entries() !FsErr
```

A stream over the entries of this directory, from the first one, which the caller owns. It reads
through a duplicate of the handle's descriptor, so the handle stays usable while and after it is read. Errors:
`TooMany`, `Other`.

### `DirHandle::remove_file` {#fs-DirHandle-remove_file}

```oof,item
pub u0 mut.remove_file([]char name) !FsErr
```

Removes the entry `name` of this directory that is no directory: a file, or a symbolic link itself, never its
target. Errors: `IsDir` for a directory, `NotFound`, `Denied`, `Busy`, `Invalid` (no single entry name),
`Other`.

### `DirHandle::remove_dir` {#fs-DirHandle-remove_dir}

```oof,item
pub u0 mut.remove_dir([]char name) !FsErr
```

Removes the empty subdirectory `name` of this directory. Errors: `NotEmpty`, `NotDir` (also for a symbolic
link), `NotFound`, `Denied`, `Busy`, `Invalid` (no single entry name), `Other`.

### `DirHandle::try_close` {#fs-DirHandle-try_close}

```oof,item
@nopanic pub u0 try_close(Self h) !FsErr
```

Closes the handle: `h->try_close()`. Consumes it, which is released also when closing fails.

### `DirHandle::drop` {#fs-DirHandle-drop}

```oof,item
@implicit pub u0 drop(Self self)
```

Closes the handle and ignores a failure: runs by itself wherever a handle is destroyed (it goes out of scope, is
overwritten or given up with `discard h`), also where an error leaves a function.

## sal.heap

Memory for values whose number is only known when the program runs. Programs use
[growable arrays](builtin-types.md#growable-arrays-t) or owners (`*T`); these functions are for writing new containers.

A block belongs to its [owning raw pointer](../../language-reference/book/types/indirection.html#owning-raw-pointers)
`#own T`. The compiler rejects a program that forgets to give a block back.

```oof
use std.io
use sal.heap

u8 main() {
    numbers := unsafe heap::alloc[u64](2) catch e {
        io::eprintln(f"no memory: {e}")
        return 1
    }
    unsafe {
        *numbers[0] = 20
        *numbers[1] = 22
        io::println(*numbers[0] + *numbers[1])
        heap::dealloc(numbers)
    }
    0
}
```

```text
42
```

### `HeapErr` {#heap-HeapErr}

```oof,item
@copy
pub enum HeapErr(
    /// No memory is left, or the size of the block (`count * sizeof(T)`) does not fit into a `usize`.
    OutOfMemory,
)
```

Why the heap could not hand out a block.

### `alloc` {#heap-alloc}

```oof,item
pub unsafe #own T alloc[T](usize count) !HeapErr
```

A new uninitialized block for `count` values of type `T`, aligned for `T`. The caller owns the block (`#own T`,
linear): it must give it back with `dealloc` (or hand it on), the compiler rejects a block that is forgotten. A
block for no bytes (`count` 0, or a zero-sized `T`) is a real block too and is given back the same way.
`OutOfMemory` if no memory is left or `count * sizeof(T)` overflows.

### `realloc` {#heap-realloc}

```oof,item
pub unsafe u0 realloc[T](&mut #own T p, usize count) !HeapErr
```

Resizes the block `p` (from `alloc`) in place to hold `count` values of type `T`, keeping its contents up to the
smaller size; the block may move, `p` then owns the moved one. `OutOfMemory` if no memory is left or
`count * sizeof(T)` overflows: `p` is unchanged then and still owns the old block. Panics if a link leads into the block,
unless the compiler proves that there is none.

### `dealloc` {#heap-dealloc}

```oof,item
pub unsafe u0 dealloc[T](#own T p)
```

Releases the block `p`, which came from `alloc` (possibly resized by `realloc`), and consumes it. Addresses derived
from it must not be used afterwards. Panics if a link leads into the block, unless
the compiler proves that there is none; links stored in the block itself don't count. The values in the block are not
destroyed: values that are still there are leaked, also linear ones. Destroy them before with
[`mem::destroy_all`](mem.md#put).

## sal.net

Sockets. Programs use [`std.net`](net.md), which has a type for each kind of socket. Functions that never wait are marked
`@nowait`; the others may wait.

### `NetErr` {#net-NetErr}

```oof,item
@copy
pub enum NetErr(
    Refused, Reset, Aborted, TimedOut, AddrInUse, AddrNotAvailable, Unreachable, NotConnected, BrokenPipe,
    WouldBlock, Interrupted, NotFound, Denied, TooMany, Invalid, Unsupported, Other,
)
```

Why a network operation failed.

`Refused`: nobody listens at the address; `Reset`/`Aborted`: the peer or the network dropped the connection;
`TimedOut`: a timeout expired (connecting, reading or writing with a timeout, or a name server did not answer);
`AddrInUse`: another socket is bound to the address; `AddrNotAvailable`: the address is not one of this
machine; `Unreachable`: no route to the host or network; `NotConnected`: the socket is not connected;
`BrokenPipe`: writing after the peer closed (never a SIGPIPE); `WouldBlock`: a non-blocking socket has nothing
to do now; `Interrupted`: a signal ended the wait; `NotFound`: a host name does not resolve, or a Unix socket
path does not exist; `Denied`: not permitted (a port below 1024, a broadcast without the option); `TooMany`: the
process or system has too many open descriptors; `Invalid`: an argument the system rejects (a malformed address,
a datagram that is too large); `Unsupported`: an address family or option the system lacks; `Other`: anything else.

### `Domain` {#net-Domain}

```oof,item
@copy
pub enum Domain(V4, V6, Unix)
```

The address family of a new socket: IPv4, IPv6 or a Unix domain socket (a path in the file system).

### `Kind` {#net-Kind}

```oof,item
@copy
pub enum Kind(Stream, Datagram)
```

The type of a new socket: a byte stream (TCP, or a Unix stream socket) or datagrams (UDP).

### `SockAddr` {#net-SockAddr}

```oof,item
@copy
pub struct SockAddr(pub u8 family, pub u64 hi, pub u64 lo, pub u16 port, pub u32 flowinfo, pub u32 scope_id)
```

A socket address in the form every port understands. `family` is 4 or 6 (0: no address, as for the peer of a
Unix socket); the IP address is 128 bits big-endian in `hi` (the first 8 bytes) and `lo` (the last 8; an IPv4
address is the low 32 bits of `lo`, `hi` is 0); `flowinfo` and `scope_id` are used by IPv6 only.

### `Shutdown` {#net-Shutdown}

```oof,item
@copy
pub enum Shutdown(Read, Write, Both)
```

Which direction of a connection `Socket::shutdown` ends.

### `Opt` {#net-Opt}

```oof,item
@copy
pub enum Opt(
    NoDelay, KeepAlive, ReuseAddr, Broadcast, NonBlocking, ReadTimeout, WriteTimeout, Ttl, V6Only, MulticastLoop,
    MulticastTtl, RecvBuffer, SendBuffer,
)
```

A socket option for `Socket::set_option` and `Socket::option`. The switches (`NoDelay`, `KeepAlive`,
`ReuseAddr`, `Broadcast`, `NonBlocking`, `V6Only`, `MulticastLoop`) take 0 or 1, the timeouts nanoseconds (0: no
timeout), the others a count (`Ttl` and `MulticastTtl` in hops, the buffers in bytes). `Ttl`, `MulticastLoop`
and `MulticastTtl` act on IPv4 or IPv6 as the socket is.

### `Socket` {#net-Socket}

```oof,item
pub struct Socket
```

An open socket. Affine: it is closed when it goes out of scope, ignoring a failure to close; `s->try_close()`
closes it earlier and returns that failure.

### `open` {#net-open}

```oof,item
@nowait @nopanic @noalloc
pub Socket open(Domain domain, Kind kind, u1 nonblocking) !NetErr
```

A new socket of the family `domain` and the type `kind`; non-blocking if `nonblocking`. It is not inherited by
started programs, and writing to it after the peer closed fails with `BrokenPipe` instead of raising SIGPIPE.

### `Socket::from_fd` {#net-Socket-from_fd}

```oof,item
@nowait @nopanic @noalloc pub unsafe Socket from_fd(i32 fd)
```

The socket with the open descriptor `fd`, which it owns from now on (it closes it): nothing else may use or
close the descriptor. Unsafe: `fd` must be a socket that no other handle owns, without `SO_LINGER` (so that
closing never blocks).

### `Socket::fd` {#net-Socket-fd}

```oof,item
@nowait @nopanic @noalloc pub i32 .fd()
```

The socket's descriptor, still owned by the socket.

### `Socket::into_fd` {#net-Socket-into_fd}

```oof,item
@nowait @nopanic @noalloc pub i32 into_fd(Self s)
```

Gives up the socket without closing it: the caller owns the returned descriptor.

### `Socket::bind` {#net-Socket-bind}

```oof,item
@nowait @nopanic @noalloc pub u0 mut.bind(SockAddr a) !NetErr
```

Binds the socket to the local address `a` (port 0: a free port the system picks).

### `Socket::bind_unix` {#net-Socket-bind_unix}

```oof,item
@nopanic @noalloc pub u0 mut.bind_unix([]char path) !NetErr
```

Binds a Unix domain socket to the path `path`, which it creates (`AddrInUse` if it exists).

### `Socket::listen` {#net-Socket-listen}

```oof,item
@nowait @nopanic @noalloc pub u0 mut.listen(u32 backlog) !NetErr
```

Lets a bound stream socket accept connections, at most `backlog` of them waiting at once.

### `Socket::accept` {#net-Socket-accept}

```oof,item
@nopanic @noalloc pub (Socket, SockAddr) mut.accept() !NetErr
```

Waits for a connection (unless the socket is non-blocking: `WouldBlock`) and returns its new socket, which
is blocking, and the peer's address.

### `Socket::connect` {#net-Socket-connect}

```oof,item
@nopanic @noalloc pub u1 mut.connect(SockAddr to, i64 timeout_ns) !NetErr
```

Connects to `to`. With `timeout_ns >= 0` it waits at most that long (`TimedOut`). With a negative timeout
a blocking socket waits until the connection is made or fails, and a non-blocking socket returns `false`
while it is still being made (it is writable once done; `take_error` then tells how it went). `true` once
connected.

### `Socket::connect_unix` {#net-Socket-connect_unix}

```oof,item
@nopanic @noalloc pub u0 mut.connect_unix([]char path) !NetErr
```

Connects a Unix domain socket to the socket at `path`.

### `Socket::recv` {#net-Socket-recv}

```oof,item
@nopanic @noalloc pub usize mut.recv([]mut u8 buf, u1 peek) !NetErr
@nopanic @noalloc pub usize mut.recv([]mut char buf, u1 peek) !NetErr
```

Receives into `buf`; returns the number of bytes, 0 at the end of a stream. With `peek` the data stays
queued for the next receive.

### `Socket::send` {#net-Socket-send}

```oof,item
@nopanic @noalloc pub usize mut.send([]u8 bytes) !NetErr
@nopanic @noalloc pub usize mut.send([]char text) !NetErr
```

Sends `bytes`; returns the number of bytes sent, which may be smaller than `bytes.len` on a stream.

### `Socket::recv_from` {#net-Socket-recv_from}

```oof,item
@nopanic @noalloc pub (usize, SockAddr) mut.recv_from([]mut u8 buf, u1 peek) !NetErr
```

Receives a datagram into `buf` (the part that does not fit is lost); returns its length and its sender.

### `Socket::send_to` {#net-Socket-send_to}

```oof,item
@nopanic @noalloc pub usize mut.send_to([]u8 bytes, SockAddr to) !NetErr
```

Sends `bytes` as one datagram to `to`; returns the number of bytes sent.

### `Socket::shutdown` {#net-Socket-shutdown}

```oof,item
@nowait @nopanic @noalloc pub u0 mut.shutdown(Shutdown how) !NetErr
```

Ends reading, writing or both on a connection; the peer sees the end of the stream after a write shutdown.

### `Socket::local_addr` {#net-Socket-local_addr}

```oof,item
@nowait @nopanic @noalloc pub SockAddr .local_addr() !NetErr
```

The local address of the socket.

### `Socket::peer_addr` {#net-Socket-peer_addr}

```oof,item
@nowait @nopanic @noalloc pub SockAddr .peer_addr() !NetErr
```

The address of the connected peer (`NotConnected` if there is none).

### `Socket::set_option` {#net-Socket-set_option}

```oof,item
@nowait @nopanic @noalloc pub u0 mut.set_option(Opt o, i64 value) !NetErr
```

Sets the option `o` to `value` (see `Opt` for the units).

### `Socket::option` {#net-Socket-option}

```oof,item
@nowait @nopanic @noalloc pub i64 .option(Opt o) !NetErr
```

The value of the option `o`.

### `Socket::take_error` {#net-Socket-take_error}

```oof,item
@nowait @nopanic @noalloc pub ?NetErr mut.take_error() !NetErr
```

The pending error of the socket, which it clears (`none` if there is none): how a non-blocking connect
ended, or an error a datagram socket received.

### `Socket::membership` {#net-Socket-membership}

```oof,item
@nowait @nopanic @noalloc
pub u0 mut.membership(u1 join, SockAddr group, SockAddr iface) !NetErr
```

Joins (`join`) or leaves the multicast group `group`: IPv4 on the interface with the address `iface` (0.0.0.0:
the system's choice), IPv6 on the interface with the index `iface.scope_id` (0: the system's choice).

### `Socket::try_close` {#net-Socket-try_close}

```oof,item
@nowait @nopanic @noalloc pub u0 try_close(Self s) !NetErr
```

Closes the socket: `s->try_close()`. The handle is released also when closing fails.

### `Socket::drop` {#net-Socket-drop}

```oof,item
@nowait @nopanic @noalloc @implicit pub u0 drop(Self self)
```

Closes the socket and ignores a failure: runs by itself wherever a socket is destroyed (it goes out of scope,
is overwritten or given up with `discard s`), also where an error leaves a function.

### `READABLE` {#net-READABLE}

```oof,item
pub u8 READABLE = 1
```

Interest and readiness for `poll`: readable (data, a connection to accept, or the end of the stream).

### `WRITABLE` {#net-WRITABLE}

```oof,item
pub u8 WRITABLE = 2
```

Interest and readiness: writable.

### `HANGUP` {#net-HANGUP}

```oof,item
pub u8 HANGUP = 4
```

Readiness: the peer hung up.

### `ERROR` {#net-ERROR}

```oof,item
pub u8 ERROR = 8
```

Readiness: an error is pending or the descriptor is not open.

### `poll` {#net-poll}

```oof,item
@nopanic pub usize poll([]i32 fds, []u8 interest, []mut u8 ready, i64 timeout_ns) !NetErr
```

Waits until one of the descriptors `fds` is ready for what `interest` asks (`READABLE`, `WRITABLE`), at most
`timeout_ns` (negative: no limit). Writes the readiness bits of each descriptor to `ready` and returns how many
are ready, 0 after the timeout. The three slices must have the same length (`Invalid` otherwise); a negative
descriptor is skipped.

### `Lookup` {#net-Lookup}

```oof,item
pub struct Lookup
```

The addresses a host name resolved to, read one by one with `next`. Affine: the list is released when it goes out
of scope; `l->close()` releases it earlier.

### `resolve` {#net-resolve}

```oof,item
@nopanic pub Lookup resolve([]char host, u16 port, Kind kind) !NetErr
```

Resolves the host name or numeric address `host` for sockets of the type `kind`; the addresses carry the port
`port`. Blocks while name servers are asked.

### `Lookup::next` {#net-Lookup-next}

```oof,item
@nowait @nopanic @noalloc pub ?SockAddr mut.next()
```

The next address, `none` after the last.

### `Lookup::close` {#net-Lookup-close}

```oof,item
@nowait @nopanic @noalloc pub u0 close(Self l)
```

Releases the list.

### `Lookup::drop` {#net-Lookup-drop}

```oof,item
@nowait @nopanic @noalloc @implicit pub u0 drop(Self self)
```

Releases the list like `close`; runs by itself wherever a lookup is destroyed (it goes out of scope, is
overwritten or given up with `discard l`), also where an error leaves a function.

## sal.process

Starting other programs. Programs use [`std.process`](process.md).

### `ProcessErr` {#process-ProcessErr}

```oof,item
@copy
pub enum ProcessErr(
    /// The program was not found (in `PATH`, or at the given path).
    NotFound,
    /// The program is not executable, or permission was denied.
    Denied,
    /// A signal interrupted the operation.
    Interrupted,
    /// An invalid argument, for example an argument list that is not zero-terminated.
    Invalid,
    /// Too many processes or open files.
    TooMany,
    /// Any other failure of the system.
    Other,
)
```

Why starting or waiting for a program failed. `std.process` re-exports it.

### `pid` {#process-pid}

```oof,item
@nowait @nopanic @noalloc pub u32 pid()
```

The id of the running process.

### `exit` {#process-exit}

```oof,item
pub never exit(u8 code)
```

Ends the process with the exit status `code`, like `sal.rt::exit`: flushes standard output, runs no destructors.

### `ExitStatus` {#process-ExitStatus}

```oof,item
@copy @impl(Fmt, Eq)
pub enum ExitStatus(
    /// The process exited with the status `code` (0 means success).
    Exited(u8 code),
    /// The process was killed by the signal number `signal`.
    Signaled(u8 signal),
)
```

How a process ended: with an exit status, or killed by a signal. Formats as `Exited(code: 0)` or
`Signaled(signal: 9)`.

### `ExitStatus::success` {#process-ExitStatus-success}

```oof,item
pub u1 .success()
```

Whether the process exited with status 0.

### `Child` {#process-Child}

```oof,item
@linear
pub struct Child
```

A started process. Linear: it must be waited for with `c->wait()`, so that no process is left behind unnoticed.

### `Spawned` {#process-Spawned}

```oof,item
@linear
pub struct Spawned(pub Child child, pub ?fs::File stdin, pub ?fs::File stdout, pub ?fs::File stderr)
```

What `spawn` returns: the started process and the parent's ends of the pipes connected to its standard streams
(`none` for a stream it inherits). Linear: take it apart with `child, stdin, stdout, stderr := s`; the pipes are
owned by the caller and must be closed.

### `Pipes` {#process-Pipes}

```oof,item
@copy
pub struct Pipes(pub u1 stdin, pub u1 stdout, pub u1 stderr)
```

Which standard streams of a new process are connected to pipes (`true`) instead of being inherited from this
process.

### `spawn` {#process-spawn}

```oof,item
pub Spawned spawn([]char argv, usize argc, Pipes pipes) !ProcessErr
```

Starts the program `argv[0]` (searched in `PATH` unless it contains a `/`) with the `argc` arguments in `argv`, each
followed by a zero byte (`"ls\0-l\0"`, `argc` 2); `argv[0]` is also the program's name for itself. Standard output
is flushed first. The pipes `pipes` asks for are created.

Errors: `NotFound`, `Denied`, `TooMany`, `Invalid`, `Other`.

### `Child::pid` {#process-Child-pid}

```oof,item
pub u32 .pid()
```

The id of the process.

### `Child::wait` {#process-Child-wait}

```oof,item
pub ExitStatus wait(Self c) !ProcessErr
```

Waits for the process to end, also across interruptions by signals, and releases it: `c->wait()`. Consumes the
handle.

## sal.random

Random bytes. Programs use [`std.random`](random.md).

### `RandomErr` {#random-RandomErr}

```oof,item
@copy
pub enum RandomErr(
    /// The system has no source of randomness.
    Unsupported,
    /// Any other failure of the system.
    Other,
)
```

Why no random bytes could be obtained. `std.random` re-exports it.

### `fill` {#random-fill}

```oof,item
pub u0 fill([]mut u8 buf) !RandomErr
```

Fills all of `buf` with random bytes of the operating system (`getentropy` on POSIX), suitable for keys and seeds.

## sal.rt

What the compiler needs from the system in every program.

### `abort` {#rt-abort}

```oof,item
pub never abort()
```

Ends the program at once, without running destructors or flushing buffered output (`SIGABRT` on POSIX).

### `exit` {#rt-exit}

```oof,item
pub never exit(u8 code)
```

Ends the program with the exit status `code`. Runs no destructors; standard output buffered by the C library is
flushed.

### `panic_write` {#rt-panic_write}

```oof,item
pub u0 panic_write([]char bytes)
```

Writes `bytes` to the panic output (standard error) as far as possible; failures are ignored. Used for panic
messages.

## sal.sync

Waiting for a change of a value in memory, the basis of locks.

### `wait` {#sync-wait}

```oof,item
@nopanic @noalloc pub unsafe u0 wait(#mut u32 addr, u32 expected, u64 timeout_ns)
```

Blocks while `*addr == expected`, until a `wake_one` or `wake_all` on `addr`, at most `timeout_ns` nanoseconds (0:
no limit), or spuriously: the caller checks its condition again after every return. Unsafe: `addr` must be valid and
aligned for the whole call. A futex on Linux, `os_sync_wait_on_address` or `__ulock_wait` on macOS.

### `wake_one` {#sync-wake_one}

```oof,item
@nowait @nopanic @noalloc pub unsafe u0 wake_one(#mut u32 addr)
```

Wakes one thread waiting on `addr` in `wait`, if there is one.

### `wake_all` {#sync-wake_all}

```oof,item
@nowait @nopanic @noalloc pub unsafe u0 wake_all(#mut u32 addr)
```

Wakes all threads waiting on `addr` in `wait`.

## sal.thread

### `yield_now` {#thread-yield_now}

```oof,item
@nopanic @noalloc pub u0 yield_now()
```

Lets another thread run, if one is ready. Threads are started with [`thread::spawn`](thread.md).

## sal.time

The clocks of the system. Programs use [`std.time`](time.md).

### `TimeErr` {#time-TimeErr}

```oof,item
@copy
pub enum TimeErr(
    /// A signal ended the sleep early.
    Interrupted,
    /// Any other failure of the system.
    Other,
)
```

Why sleeping ended early.

### `monotonic_ns` {#time-monotonic_ns}

```oof,item
@nowait @nopanic @noalloc pub i64 monotonic_ns()
```

Nanoseconds of the monotonic clock: it never goes backwards and is not changed by setting the system time; its
starting point is unspecified (usually the boot of the system).

### `wall_ns` {#time-wall_ns}

```oof,item
@nowait @nopanic @noalloc pub i64 wall_ns()
```

Nanoseconds since 1970-01-01 00:00 UTC by the system's wall clock (which may jump when the time is set).

### `sleep_ns` {#time-sleep_ns}

```oof,item
@nopanic @noalloc pub u0 sleep_ns(u64 ns) !TimeErr
```

Sleeps for `ns` nanoseconds. `Interrupted` if a signal ended the sleep early; `d.sleep()` of `std.time` continues
sleeping in that case.
