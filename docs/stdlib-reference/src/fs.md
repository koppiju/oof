# std.fs

Reading and writing files, and working with directories and paths.

```oof
use std.io
use std.fs::{ File, Path }

u8 main() {
    Path p = "notes.txt"
    mut w := File::create(p)!!
    w.write_text("first line\nsecond line\n")
    w->close()

    mut r := File::open(p)!!
    io::print(r.read_text())
    io::println(p.metadata()!!.size)

    p.remove_file()!!
    0
}
```

```text
first line
second line
23
```

There are two main types:

- A [`File`](#File) is an open file. Its contents are read and written through it.
- A [`Path`](#Path) is the name of a file or a directory. Its methods do everything that needs no open file: `p.exists()`,
  `p.copy(to)`, `p.create_dir()`, `p.read_dir()`, `p.parent()`.

`!!` stops the program with a message if an operation fails. To handle errors, use `catch`, or pass them on with `!`
([error handling](../../language-reference/book/errors.html)):

```oof
use std.io
use std.fs::{ File, FsErr, Path }

usize text_len(Path p) !FsErr {
    mut f := File::open(p)!
    f.read_text().len
}

u8 main() {
    n := text_len("no-such-file") catch e {
        io::println(f"error: {e}")
        0
    }
    io::println(n)
    0
}
```

```text
error: NotFound
0
```

## Opening files

### `File::open` {#file-open}

```oof,item
pub File open(Path p) !FsErr
```

Opens an existing file for reading. Common errors: `NotFound`, `Denied`.

### `File::create` {#file-create}

```oof,item
pub File create(Path p) !FsErr
```

Opens a file for writing. If it does not exist, it is created; if it does, its **previous contents are removed**. The
directory must exist, otherwise the error is `NotFound`.

### `File::append` {#file-append}

```oof,item
pub File append(Path p) !FsErr
```

Opens a file for writing at its end. If it does not exist, it is created.

### `File` {#File}

```oof,item
pub struct File
```

An open file. The file is closed when the variable goes out of scope, also when a function is left because of an error.
See [`close`](#file-close) for when to do it yourself.

`File` implements [`Read`](io.md#Read) and [`Write`](io.md#Write), so it works with `BufReader`, and has methods such as
`write_line`.

## Reading and writing everything

These methods read or write all of the data at once. Errors are rare once a file is open, so each method has a form that
panics if there is one, and a `try_` form that returns it.

### `read_text`, `try_read_text` {#file-read_text}

```oof,item
pub [char] mut.read_text()
@nopanic pub [char] mut.try_read_text() !FsErr | HeapErr
```

The contents of the file from the current position to the end, as text. The text is not checked to be valid UTF-8.

### `read_bytes`, `try_read_bytes` {#file-read_bytes}

```oof,item
pub [u8] mut.read_bytes()
@nopanic pub [u8] mut.try_read_bytes() !FsErr | HeapErr
```

The contents of the file from the current position to the end, as bytes.

### `write_text`, `try_write_text` {#file-write_text}

```oof,item
pub u0 mut.write_text([]char text)
@nopanic pub u0 mut.try_write_text([]char text) !FsErr
```

Writes all of `text`. If `try_write_text` fails, a part may have been written.

### `write_bytes`, `try_write_bytes` {#file-write_bytes}

```oof,item
pub u0 mut.write_bytes([]u8 bytes)
@nopanic pub u0 mut.try_write_bytes([]u8 bytes) !FsErr
```

Writes all of `bytes`, like `write_text`.

## Reading and writing piece by piece

An open file has a *position*, at which the next read or write takes place. It starts at 0 and moves forward with each of
them. A file opened with `append` always writes at its end.

### `read` {#file-read}

```oof,item
pub usize mut.read([]mut u8 buf) !FsErr
pub usize mut.read([]mut char buf) !FsErr
```

Reads what fits into `buf` and returns the number of bytes read, 0 at the end of the file. The result can also be smaller
than `buf.len` before the end.

### `write` {#file-write}

```oof,item
pub usize mut.write([]u8 bytes) !FsErr
pub usize mut.write([]char text) !FsErr
```

Writes from the start of the argument and returns the number of bytes written, which can be smaller than its length. Use
`write_text` or `write_bytes` to write everything.

### `read_at` {#file-read_at}

```oof,item
pub usize .read_at([]mut u8 buf, u64 offset) !FsErr
pub usize .read_at([]mut char buf, u64 offset) !FsErr
```

Like `read`, but reads from the byte `offset` and does not move the position.

### `write_at` {#file-write_at}

```oof,item
pub usize mut.write_at([]u8 bytes, u64 offset) !FsErr
pub usize mut.write_at([]char text, u64 offset) !FsErr
```

Like `write`, but writes at the byte `offset` and does not move the position. If `offset` lies behind the end of the file,
the gap is filled with zeros. On Linux, a file opened with `append` writes at its end anyway.

### `seek` {#file-seek}

```oof,item
pub u64 mut.seek(Seek to) !FsErr
```

Moves the position and returns the new one, counted from the start of the file:

```oof
use std.io
use std.fs
use std.fs::{ Path, Seek }

u8 main() {
    Path p = "seek.txt"
    mut f := fs::OpenOptions().read().write().create().truncate().open(p)!!
    f.write_text("hello world")
    discard f.seek(Seek::Start(6))!!
    io::println(f.read_text())
    p.remove_file()!!
    0
}
```

```text
world
```

### `Seek` {#Seek}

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

A position for `seek`, counted from the start, from the current position or from the end.

### `position` {#file-position}

```oof,item
pub u64 .position() !FsErr
```

The current position, counted from the start of the file.

## Closing

### `File::close`, `File::try_close` {#file-close}

```oof,item
pub u0 close(Self f)
@nopanic pub u0 try_close(Self f) !FsErr
```

Closes the file: `f->close()`. A file is closed by itself when it goes out of scope, but then an error is ignored. For a
file you have written to, such an error can mean that data was lost, so close it yourself. `close` panics if there is an
error, and `try_close` returns it. The file is closed in either case.

### `File::drop` {#file-drop}

```oof,item
@implicit pub u0 drop(Self self)
```

Runs where a file goes out of scope: closes it and ignores an error. To close a file early in this way, write
`discard f`.

## Other methods of files

### `metadata` {#file-metadata}

```oof,item
pub Metadata .metadata() !FsErr
```

The size, kind, permissions, time of the last change, owner and group of the open file.

### `set_len` {#file-set_len}

```oof,item
pub u0 mut.set_len(u64 len) !FsErr
```

Cuts the file off after `len` bytes, or makes it longer by adding zeros. The position stays where it is.

### `set_permissions` {#file-set_permissions}

```oof,item
pub u0 mut.set_permissions(Permissions p) !FsErr
```

Changes who may read, write and execute the file.

### `sync`, `sync_data` {#file-sync}

```oof,item
pub u0 mut.sync() !FsErr
pub u0 mut.sync_data() !FsErr
```

Waits until everything written is on the storage device, so that it survives a power failure. `sync_data` leaves out
information that is not needed to read the data, such as the time of the last change, and can be faster.

### `clone`, `try_clone` {#file-clone}

```oof,item
pub File .clone()
@nopanic pub File .try_clone() !FsErr
```

A second `File` for the same open file. Both share the position, and the file stays open until both are closed. If the
program has too many files open, `clone` panics and `try_clone` returns the error.

This is a method of `File`, not the trait [`Clone`](prelude.md#Clone): a `File` is not accepted where a `T: Clone` is
needed.

### `copy_range_to` {#file-copy_range_to}

```oof,item
pub usize mut.copy_range_to(&mut File to, usize max) !FsErr
```

Copies up to `max` bytes to another file inside the operating system, which is faster than reading and writing them. Both
positions move. Only Linux supports this, and not for all files; otherwise the error is `Unsupported`. The result 0 can
also mean that the system does not know the size of the file. Use [`Path::copy`](#path-copy) to copy a file; it takes care
of all that.

### `File::from_fd` {#file-from_fd}

```oof,item
pub unsafe File from_fd(i32 fd)
```

A `File` for a file descriptor obtained elsewhere, for example from a C library. The call is
[unsafe](../../language-reference/book/unsafe.html): nothing else may use or close the descriptor afterwards.

## Opening files in other ways

### `OpenOptions` {#OpenOptions}

```oof,item
@copy
pub struct OpenOptions
```

How to open a file, for the cases `File::open`, `File::create` and `File::append` don't cover. Start with `OpenOptions()`,
add what you need and call `open`:

```oof
use std.io
use std.fs
use std.fs::{ Path, Permissions }

u8 main() {
    // a new file that only its owner may read and write
    Path p = "secret.txt"
    mut f := fs::OpenOptions().write().create_new().mode(Permissions::from_mode(0o600)).open(p)!!
    f.write_text("secret")
    f->close()

    io::println(p.metadata()!!.permissions.mode() == 0o600)
    p.remove_file()!!
    0
}
```

```text
true
```

Each method returns new options and leaves its receiver unchanged.

### `OpenOptions()` {#openoptions-init}

```oof,item
pub Self init()
```

Options that ask for nothing yet. If neither `read`, `write` nor `append` is added, `open` opens the file for reading.

### `read`, `write` {#openoptions-read}

```oof,item
pub OpenOptions .read()
pub OpenOptions .write()
```

Allow reading and writing.

### `append` {#openoptions-append}

```oof,item
pub OpenOptions .append()
```

Allows writing, always at the end of the file, even if another program has made it longer in the meantime.

### `truncate` {#openoptions-truncate}

```oof,item
pub OpenOptions .truncate()
```

Removes the contents of an existing file. Needs `write`.

### `create` {#openoptions-create}

```oof,item
pub OpenOptions .create()
```

Creates the file if it does not exist.

### `create_new` {#openoptions-create_new}

```oof,item
pub OpenOptions .create_new()
```

Creates the file, and fails with `Exists` if there is one already. No other program can create the file in between, so this
is suitable for lock files.

### `mode` {#openoptions-mode}

```oof,item
pub OpenOptions .mode(Permissions p)
```

The permissions of the file if it is created. An existing file keeps its own. The system may remove some of them according
to the settings of the user (the *umask*).

### `open` {#openoptions-open}

```oof,item
pub File .open(Path p) !FsErr
```

Opens the file with these options.

## Paths

### `Path` {#Path}

```oof,item
@implicit pub ext []char as Path
```

The name of a file or directory. The parts are separated by `/`. A path is relative to the
[current directory](process.md#current_dir) unless it starts with `/`.

A text converts to a `Path` by itself where one is expected: `Path p = "notes.txt"`, `File::open("notes.txt")`, or `&name`
for a growable text. Everywhere else, `Path(..)` makes one: `p := fs::Path("notes.txt")`, `fs::Path("a/b").parent()`.

A `Path` is a view of the text it was made from, like a slice, and can only be used as long as that text exists.

### `SEPARATOR` {#SEPARATOR}

```oof,item
pub char SEPARATOR = '/'
```

The separator between the parts of a path. It is the same on Windows, where paths may contain `\` as well.

## Taking paths apart

These methods only look at the text and don't access the file system.

```oof
use std.io
use std.fs::{ Path }

u8 main() {
    Path p = "photos/2026/cat.jpg"
    io::println(p.file_name() else "")
    io::println(p.extension() else "")
    io::println(p.parent() else "")
    io::println(Path("photos").join("dog.jpg"))
    0
}
```

```text
cat.jpg
jpg
photos/2026
photos/dog.jpg
```

### `file_name` {#path-file_name}

```oof,item
pub ?Path .file_name()
```

The last part of the path, or `none` for an empty path and for `/`. A `/` at the end is ignored.

### `parent` {#path-parent}

```oof,item
pub ?Path .parent()
```

The path without its last part, or `none` for an empty path and for `/`. For a path with only one part, the result is an
empty path.

### `extension` {#path-extension}

```oof,item
pub ?Path .extension()
```

The end of the last part after its last dot, without the dot: `gz` for `a.tar.gz`. The result is `none` if there is no dot
or only one at the start, as in `.profile`.

### `join` {#path-join}

```oof,item
pub [char] .join(Path rest)
```

The path followed by `rest`, with a `/` in between if needed, as a new text. If `rest` starts with `/`, the result is
`rest` alone.

### `is_absolute` {#path-is_absolute}

```oof,item
pub u1 .is_absolute()
```

Whether the path starts with `/`. On Windows, an absolute path starts with a drive (`C:/`) or a share of another computer
(`//server/share/`): `/dir` is on the current drive there.

## Asking about files and directories

### `exists` {#path-exists}

```oof,item
pub u1 .exists()
```

Whether there is a file, a directory or anything else with this path. The result is also `false` if the program is not
allowed to find out. For a [symbolic link](#symbolic-and-hard-links), the target counts.

### `is_file`, `is_dir`, `is_symlink` {#path-is_file}

```oof,item
pub u1 .is_file()
pub u1 .is_dir()
pub u1 .is_symlink()
```

Whether the path names a regular file, a directory or a symbolic link. `is_file` and `is_dir` follow symbolic links. The
result is also `false` if the program is not allowed to find out.

### `metadata`, `symlink_metadata` {#path-metadata}

```oof,item
pub Metadata .metadata() !FsErr
pub Metadata .symlink_metadata() !FsErr
```

The size, kind, permissions, time of the last change, owner and group. For a symbolic link, `metadata` describes the
target and `symlink_metadata` the link itself.

### `canonicalize` {#path-canonicalize}

```oof,item
pub [char] .canonicalize() !FsErr
```

The absolute form of the path, without `.`, `..` and symbolic links. The path must exist.

## Changing files and directories

### `copy` {#path-copy}

```oof,item
pub u64 .copy(Path to) !FsErr
```

Copies the file, with its permissions, to `to`, and returns the number of bytes. An existing file `to` is replaced. The
copy is made inside the operating system where that is possible.

### `rename` {#path-rename}

```oof,item
pub u0 .rename(Path to) !FsErr
```

Renames or moves the file or directory to `to`. An existing file `to` is replaced. Both paths must be on the same file
system; otherwise the error is `Other`.

### `remove_file` {#path-remove_file}

```oof,item
pub u0 .remove_file() !FsErr
```

Removes the file. For a directory, the error is `IsDir` (`Denied` on macOS).

### `set_permissions` {#path-set_permissions}

```oof,item
pub u0 .set_permissions(Permissions p) !FsErr
```

Changes who may read, write and execute the file or directory.

### `create_dir`, `create_dir_all` {#path-create_dir}

```oof,item
pub u0 .create_dir() !FsErr
pub u0 .create_dir_all() !FsErr
```

Creates the directory. `create_dir` needs an existing parent directory and fails with `Exists` if there is something with
this path already. `create_dir_all` also creates missing parent directories, and it is not an error if the directory
exists.

### `remove_dir` {#path-remove_dir}

```oof,item
pub u0 .remove_dir() !FsErr
```

Removes an empty directory. If it is not empty, the error is `NotEmpty`.

### `remove_dir_all` {#path-remove_dir_all}

```oof,item
pub u0 .remove_dir_all() !FsErr
```

Removes the directory **with everything in it**. Symbolic links inside are removed, but what they point to stays, even if
another program changes the directory at the same time. The method stops at the first error. It fails with `NotDir` for a
file, and with `TooMany` if directories are nested more deeply than the program may have files open.

## Listing a directory

### `read_dir` {#path-read_dir}

```oof,item
pub [DirEntry] .read_dir() !FsErr
```

The entries of the directory, in no particular order:

```oof
use std.io
use std.fs
use std.fs::{ File, Path }

u8 main() {
    Path dir = "listing"
    dir.create_dir_all()!!
    File::create("listing/a.txt")!!->close()

    for e in dir.read_dir()!! {
        is_dir := e.kind()!! == fs::Kind::Dir
        io::println(f"{e.name()} {is_dir}")
    }
    dir.remove_dir_all()!!
    0
}
```

```text
a.txt false
```

### `DirEntry` {#DirEntry}

```oof,item
pub struct DirEntry
```

An entry of a directory at the time it was listed. The file may have been changed or removed since.

### `name` {#direntry-name}

```oof,item
pub Path .name()
```

The name without the directory, such as `notes.txt`.

### `path` {#direntry-path}

```oof,item
pub Path .path()
```

The path of the directory, as it was given to `read_dir`, followed by the name.

### `kind` {#direntry-kind}

```oof,item
pub Kind .kind() !FsErr
```

Whether the entry is a file, a directory, a symbolic link or something else. Links are not followed. With most file
systems the answer is part of the listing; otherwise the method has to look it up and can fail, for example with
`NotFound`.

### `metadata`, `symlink_metadata` {#direntry-metadata}

```oof,item
pub Metadata .metadata() !FsErr
pub Metadata .symlink_metadata() !FsErr
```

The size, kind, permissions, time of the last change, owner and group. For a symbolic link, `metadata` describes the
target and `symlink_metadata` the link itself.

## Symbolic and hard links

A *symbolic link* is a file that contains the path of another file; opening it opens the other one. A *hard link* is a
second name for the same file.

### `symlink_to` {#path-symlink_to}

```oof,item
pub u0 .symlink_to(Path target) !FsErr
```

Creates a symbolic link with this path that points to `target`. The target need not exist. If it is a relative path, it
counts from the directory of the link.

### `read_link` {#path-read_link}

```oof,item
pub [char] .read_link() !FsErr
```

The path a symbolic link points to. If the path is no symbolic link, the error is `Invalid`.

### `hard_link_to` {#path-hard_link_to}

```oof,item
pub u0 .hard_link_to(Path target) !FsErr
```

Creates a second name for the existing file `target`. The contents stay until all names are removed. Not possible for
directories (`Denied`) and for files on another file system (`Other`).

## Metadata and permissions

### `Metadata` {#Metadata}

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

What the system knows about a file: its size in bytes, its kind, its permissions, the time of the last change in
seconds and nanoseconds since 1 January 1970, 00:00 UTC, and its owner and group. `uid` and `gid` are the numbers that
POSIX systems such as Linux and macOS use for users and groups.

### `owner`, `group` {#metadata-owner}

```oof,item
pub ?[char] .owner()
pub ?[char] .group()
```

The name of the user who owns the file, and the name of its group:

```oof
use std.io
use std.fs::{ File, Path }

u8 main() {
    Path p = "notes.txt"
    File::create(p)!!->close()

    m := p.metadata()!!
    owner := m.owner() else f"user {m.uid}".to_str()
    group := m.group() else f"group {m.gid}".to_str()
    io::println(owner.len > 0 && group.len > 0)

    p.remove_file()!!
    0
}
```

```text
true
```

The result is `none` if the system knows no name for the number. This happens if the user was deleted, or if the file
comes from another computer or a container. It is also `none` if the system fails to look up the name. Every call asks
the system again, which can take a while if the names come from a server on the network. For many files, keep the names
in a [`Map`](collections.md) from `uid` to the name.

### `Kind` {#Kind}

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

What a path names. In `std.fs`, the type has the name `Kind`: `m.kind == fs::Kind::Dir`.

### `Permissions` {#Permissions}

```oof,item
@copy @impl(Fmt, Eq)
pub struct Permissions
```

Who may read, write and execute a file. Changing a `Permissions` value has no effect on the file until it is given to
`set_permissions`:

```oof
use std.io
use std.fs::{ File, Path, Permissions, Who }

u8 main() {
    Path p = "permissions.txt"
    File::create(p)!!->close()
    p.set_permissions(Permissions::from_mode(0o600))!!

    mut perm := p.metadata()!!.permissions
    io::println(perm.readable(Who::Group))
    perm.set_readable(Who::Group, true)
    p.set_permissions(perm)!!
    io::println(p.metadata()!!.permissions.readable(Who::Group))

    p.remove_file()!!
    0
}
```

```text
false
true
```

### `Permissions::from_mode`, `mode` {#permissions-from_mode}

```oof,item
pub Permissions from_mode(u32 mode)
pub u32 .mode()
```

Convert from and to the number that Unix systems use for permissions. The number is usually written in octal: `0o644`
means that the owner may read and write the file and everyone else may read it.

### `readable`, `writable`, `executable` {#permissions-readable}

```oof,item
pub u1 .readable(Who who)
pub u1 .writable(Who who)
pub u1 .executable(Who who)
```

Whether `who` may read, write or execute the file. For a directory, *execute* means to enter it.

### `set_readable`, `set_writable`, `set_executable` {#permissions-set_readable}

```oof,item
pub u0 mut.set_readable(Who who, u1 on)
pub u0 mut.set_writable(Who who, u1 on)
pub u0 mut.set_executable(Who who, u1 on)
```

Allow (`true`) or forbid (`false`) reading, writing or executing.

### `readonly`, `set_readonly` {#permissions-readonly}

```oof,item
pub u1 .readonly()
pub u0 mut.set_readonly(u1 readonly)
```

Whether nobody may write the file. `set_readonly(true)` forbids writing for everyone, `set_readonly(false)` allows it for
the owner.

### `Who` {#Who}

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

The users that permissions distinguish.

## Errors

### `FsErr` {#FsErr}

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

Why an operation on files failed. A path that is longer than 4095 bytes or contains a zero byte gives `Invalid`.
