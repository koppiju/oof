# std.fs and std.fs.path

Files, directories and paths. `std.fs` opens files, `File::open(p)`, and reads and writes their contents,
`f.read_text()`, built on [`sal.fs`](sal.md#salfs); its submodule `std.fs.path` declares the path type `Path`,
whose methods do everything else with a path: `p.exists()`, `p.copy(to)`, `p.create_dir_all()`, `p.read_dir()`,
`p.parent()`, `p.join("x")`. A path never reads or writes the contents of a file: a file is opened for that
(D219). `std.fs` re-exports `Path`:

```oof
use std.fs                   // fs::OpenOptions, fs::Kind, fs::FsErr, ...
use std.fs::{ File, Path }   // File::open, File::create, File::append; the path type and its methods
```

Paths are byte strings with `/` as separator (POSIX), passed to the system unchanged. String literals, slices
`[]char` and growable arrays `[char]` convert to `Path` implicitly, without a copy: `File::open("notes.txt")`,
`Path p = name`. A method call does not convert its receiver, so the methods of `Path` are called on a `Path`
value: declare one (`Path p = "notes.txt"`), then type `p.` to see everything a path can do, or convert in place
with `as`: `("a/b" as Path).parent()`. The error for `"a/b".parent()` says so.

## Ownership of files

A `File` is *linear*: every file a program opens must be closed, which consumes it. A program that can lose a file
(forgets to close it, or returns early on some path) does not compile. Closing rarely fails, but a failed close may
mean that written data is lost, so it is never ignored silently: `f->close()` panics with the error, and
`f->try_close()` returns it (*since 0.0.9*, D218; `close` returned the error before). The methods of `Path` that
open files or directories (`read_dir`, `copy`, `remove_dir_all`) close them themselves, on every path, also when
reading or writing fails.

An error that leaves a function closes its files (*since 0.0.9*): `File`, the directory handles and the sockets of
`std.net` have an [error-path destructor](../../language-reference/book/errors.html#error-path-destructors),
`@implicit(on_error) pub u0 drop(Self self)`, which closes the handle and ignores a failure. So `f.write_all(b)!`
needs no `catch` that closes `f` before passing the error on, while a function that succeeds must still close its
files itself. `f->drop()` gives a file up on purpose (closing it without reporting a failure), e.g. in a `catch`
block that handles the error.

## Errors

Every fallible function and method fails with [`FsErr`](sal.md#salfs), re-exported here:

`NOT_FOUND`, `DENIED`, `EXISTS`, `IS_DIR`, `NOT_DIR`, `NOT_EMPTY`, `NO_SPACE`, `BUSY`, `TOO_MANY`, `INTERRUPTED`,
`INVALID`, `UNSUPPORTED`, `OTHER`.

The port maps the system's error codes to these ids; codes without a portable meaning become `OTHER`. A path longer
than 4095 bytes or containing a zero byte is `INVALID`.

## Re-exported from `sal.fs`

```oof
pub use sal.fs::{ File, FsErr, Metadata, FileKind as Kind, Seek }
```

| Item | Description |
|---|---|
| `File` | An open file or pipe end (linear); its methods are listed below. Implements [`std.io`](io.md)'s `Read` and `Write`: `f.read_to_end(&mut out)`, `f.read_text_to_end(&mut text)`, `f.read_exact(buf)`, `f.write_all(bytes)`, `f.write_line(text)` (errors `IoErr`); its own `read_text`, `write_text`, ... ([below](#whole-contents)) take the place of the trait methods of the same names. |
| `FsErr` | Why a file system operation failed (above). |
| `Metadata` | `@copy struct Metadata(pub u64 size, pub FileKind kind, pub Permissions permissions, pub i64 modified_s, pub u32 modified_ns)`: the size in bytes, the kind, the permissions (*since 0.0.9*) and the time of the last modification (seconds and nanoseconds since 1970-01-01 00:00 UTC). |
| `Permissions` | Who may read, write and execute a file (*since 0.0.9*, see [Permissions](#permissions)). |
| `Who` | `Owner`, `Group` or `Others`: the classes of users that `Permissions` distinguish. |
| `Kind` | `FileKind` under the name `Kind`: what a path names, `Kind::File`, `Kind::Dir`, `Kind::Symlink` or `Kind::Other`. |
| `Seek` | A position for `f.seek`: `Seek::Start(u64)`, `Seek::Current(i64)` or `Seek::End(i64)`. *Re-exported since 0.0.9.* |

The methods of `File` (from [`sal.fs`](sal.md#salfs)); every one fails with `FsErr`:

| Method | Description |
|---|---|
| `usize f.read([]mut u8 buf)`, `f.read([]mut char buf)` | Reads into the start of `buf` from the position; the number of bytes read, 0 at the end, possibly fewer than `buf.len`. |
| `usize f.write([]u8 bytes)`, `f.write([]char text)` | Writes at the position (at the end in append mode); the number of bytes written, possibly fewer than given. |
| `usize f.read_at([]mut u8 buf, u64 offset)`, `f.read_at([]mut char buf, u64 offset)` | Reads from the byte `offset` without moving the position. *Since 0.0.9.* |
| `usize f.write_at([]u8 bytes, u64 offset)`, `f.write_at([]char text, u64 offset)` | Writes at the byte `offset` without moving the position (in append mode, Linux writes at the end). *Since 0.0.9.* |
| `u64 f.seek(Seek to)` | Moves the position; returns the new one, counted from the start. |
| `u64 f.position()` | The position, counted from the start. *Since 0.0.9.* |
| `u0 f.set_len(u64 len)` | Truncates the file to `len` bytes or extends it with zeros. *Since 0.0.9.* |
| `u0 f.sync()` | Writes data and metadata through to the storage device and waits for it (on macOS also out of the drive's cache). |
| `u0 f.sync_data()` | Like `sync`, but the metadata only as far as needed to read the data back; faster on Linux. *Since 0.0.9.* |
| `Metadata f.metadata()` | The size, kind, permissions and modification time of the open file. *Since 0.0.9.* |
| `u0 f.set_permissions(Permissions p)` | Sets the permissions of the open file, e.g. `Permissions::from_mode(0o600)`. *Since 0.0.9.* |
| `File f.try_clone()` | A second handle to the same open file, which must be closed as well: both share the position and the open flags; the file stays open until both are closed. Errors: `TOO_MANY`, `OTHER`. `std.fs` adds `f.clone()` ([below](#duplicating)). *Since 0.0.9.* |
| `u0 f->try_close()` | Closes the file, consuming the handle; an error means that written data may be lost. `std.fs` adds `f->close()` ([below](#closing)). |

## Opening, reading and writing files

The associated functions of `File` that `std.fs` declares (*since 0.0.9*; they replace the free functions
`fs::open`, `fs::create` and `fs::append`, and the error for an old call names the new one). `File` is a type of
`sal.fs`; these functions take a `Path` of `std`, so `std.fs`, which re-exports `File`, declares them
([the rule](../../language-reference/book/items/traits.html#rules-for-inherent-impls)):

| Function | Description |
|---|---|
| `pub File open(Path p) !FsErr` | Opens the existing file `p` for reading. The caller owns the file and must close it with `f->close()`. Errors: `NOT_FOUND`, `DENIED`, `IS_DIR`, `TOO_MANY`, `INVALID`, `OTHER`. |
| `pub File create(Path p) !FsErr` | Opens the file `p` for writing: creates it if it does not exist and empties it if it does. The caller must close it with `f->close()`. Errors: `NOT_FOUND` (missing parent directory), `DENIED`, `IS_DIR`, `NO_SPACE`, `OTHER`. |
| `pub File append(Path p) !FsErr` | Opens the file `p` for appending: creates it if it does not exist; every write goes to its end. The caller must close it with `f->close()`. Errors: those of `create`. |

Any other combination is built with `OpenOptions` (*since 0.0.9*): start from `OpenOptions()`, which asks for
nothing, add what is needed and call `open`. The options are a copy; each method returns new options.

```oof
mut f := fs::OpenOptions().read().write().create_new().mode(Permissions::from_mode(0o600)).open(p)!
```

| Item | Description |
|---|---|
| `@copy pub struct OpenOptions` | How to open a file, for the combinations that `File::open`, `File::create` and `File::append` do not cover. |
| `pub Self init()` | `OpenOptions()`: no access, no creation, new files with the permissions `0o666` minus the umask. Options that ask for neither `read`, `write` nor `append` open the file for reading (unlike Rust, where they are an error). |
| `pub OpenOptions .read()` | With reading allowed. |
| `pub OpenOptions .write()` | With writing allowed (at the position, which starts at 0). |
| `pub OpenOptions .append()` | With writing allowed and every write going to the end of the file. |
| `pub OpenOptions .truncate()` | With an existing file emptied when it is opened. Needs writing. |
| `pub OpenOptions .create()` | With a missing file created. |
| `pub OpenOptions .create_new()` | With the file created and `EXISTS` if it exists already, in one step (for lock files and temporary files). |
| `pub OpenOptions .mode(Permissions p)` | With `p` as the permissions of a created file (e.g. `Permissions::from_mode(0o600)`), minus the umask. An existing file keeps its permissions. A bare `u32` is an error whose fix wraps it in `Permissions::from_mode`. |
| `pub File .open(Path p) !FsErr` | Opens the file `p` with these options. Errors: `NOT_FOUND`, `DENIED`, `EXISTS` (`create_new`), `IS_DIR`, `NOT_DIR`, `TOO_MANY`, `NO_SPACE`, `INVALID`, `OTHER`. |

### Closing

| Function | Description |
|---|---|
| `pub u0 close(Self f)` | `f->close()`: closes the file, consuming the handle, which is released also when closing fails. Panics if closing fails, which rarely happens but means that written data may be lost. |
| `pub u0 try_close(Self f) !FsErr` | `f->try_close()`: the same, returning the error (from `sal.fs`). |
| `@implicit(on_error) pub u0 drop(Self self)` | `f->drop()`: closes the file and ignores a failure; runs by itself where an error leaves a function. |

A call of `close` with `!`, `!!` or `catch` is an error whose fix calls `try_close`.

### Duplicating

| Function | Description |
|---|---|
| `pub File .clone()` | `g := f.clone()`: a second handle to the same open file, which must be closed as well; both share the position and the open flags, and the file stays open until both are closed. Panics if the process has no descriptor left, which rarely happens (D218). *Since 0.0.9.* |
| `pub File .try_clone() !FsErr` | The same, returning the error (`TOO_MANY`, `OTHER`; from `sal.fs`). |

`clone` is an ordinary method, not the `Clone` trait: `File` is linear and does not implement `Clone`, since the
new handle shares the open file instead of being an independent copy, so generic code bounded by `T: Clone` does not
accept a `File`.

### Whole contents

*Since 0.0.9* (D219), the contents of a file are read and written through the open file, never through a path
(the methods `read_text`, `read_bytes`, `write_text` and `write_bytes` of `Path` are gone; calling one is an error
whose hint opens a `File`). Reading or writing a file that is open rarely fails, so each method comes in two forms
(D218): the plain one returns a plain value and panics if the system reports an error, naming the error and the
call; the `try_` form returns the error. Opening, which often fails, has only its error set.

```oof
use std.fs::{ File, Path }
use std.io

u8 main() {
    Path p = "contents.txt"
    mut w := File::create(p)!!
    w.write_text("one\ntwo\n")
    w->close()
    mut r := File::open(p)!!
    text := r.read_text()
    r->close()
    io::print(text)
    p.remove_file()!!
    0
}
```

```text
one
two
```

| Method | Description |
|---|---|
| `pub [char] mut.read_text()` | The rest of the file, from its position to its end, as text (not checked to be UTF-8); the position is at the end afterwards. Panics if reading fails. |
| `pub [u8] mut.read_bytes()` | The rest of the file, from its position to its end. Panics if reading fails. |
| `pub u0 mut.write_text([]char text)` | Writes all of `text` at the position (at the end in append mode), repeating partial writes. Panics if writing fails. |
| `pub u0 mut.write_bytes([]u8 bytes)` | Writes all of `bytes`, like `write_text`. Panics if writing fails. |
| `pub [char] mut.try_read_text() !FsErr` | Like `read_text`, returning the error (`IS_DIR`, `INVALID` for a file not open for reading, `OTHER`); the text read before it is lost. |
| `pub [u8] mut.try_read_bytes() !FsErr` | Like `read_bytes`, returning the error. |
| `pub u0 mut.try_write_text([]char text) !FsErr` | Like `write_text`, returning the error (`NO_SPACE`, `INVALID` for a file not open for writing, `OTHER`); an unknown part has been written then. |
| `pub u0 mut.try_write_bytes([]u8 bytes) !FsErr` | Like `write_bytes`, returning the error. |

### Streams

A file open for reading or writing is also read and written through its own methods (`f.read`, `f.write`, partial) and
those of the traits `std.io::Read` and `Write` (*since 0.0.9*; they replace the functions `fs::read_to_end(&mut f,
out)` and `fs::write_all(&mut f, bytes)` of earlier versions):

```oof
use std.fs::{ File, Path }
use std.io

// Writes a line into the file `p`, then reads the file back as text.
[char] round_trip(Path p) !io::IoErr {
    mut f := File::create(p)!
    f.write_line("first")!          // if this fails, `f` is closed by its error-path destructor
    f->try_close()!
    mut g := File::open(p)!
    mut [char] text = new [char]
    g.read_text_to_end(&mut text)!
    g->try_close()!
    text
}

u8 main() {
    Path p = "streams.txt"
    io::print(round_trip(p)!!)
    p.remove_file()!!
    0
}
```

```text
first
```

## Permissions

*Since 0.0.9* (Q99c), who may read, write and execute a file is a value of the copy type `Permissions` rather than
a `u32` mode, so that a port for a system without POSIX permission bits can map it onto its own model. On POSIX the
bits stay accessible: `Permissions::from_mode(0o644)` and `p.mode()`. A `Permissions` value is changed through its
setters and applied with `set_permissions` of a `File` or a `Path`; `Metadata::permissions` reads it.

| Method | |
|---|---|
| `pub Permissions from_mode(u32 mode)` | The permissions with the POSIX bits `mode`; bits above `0o7777` are ignored. |
| `pub u32 .mode()` | The POSIX bits. |
| `pub u1 .readonly()`, `pub u0 mut.set_readonly(u1 readonly)` | Whether nobody may write; `set_readonly(true)` takes every write permission away, `set_readonly(false)` gives it to the owner. |
| `pub u1 .readable(Who who)`, `.writable(Who)`, `.executable(Who)` | Whether the owner, the group or the others may read, write, execute (a directory: enter). |
| `pub u0 mut.set_readable(Who who, u1 on)`, `set_writable`, `set_executable` | Grant or take away one permission. |

```oof
use std.fs::{ File, Path, Permissions, Who }
use std.io

u8 main() {
    Path p = "permissions.txt"
    mut f := File::create(p)!!
    f.write_text("secret")
    f->close()
    p.set_permissions(Permissions::from_mode(0o600))!!
    mut perm := p.metadata()!!.permissions
    io::println(f"others may read: {perm.readable(Who::Others)}")
    perm.set_readable(Who::Group, true)
    p.set_permissions(perm)!!
    io::println(f"mode 0o640: {p.metadata()!!.permissions.mode() == 0o640}")
    p.remove_file()!!
    0
}
```

```text
others may read: false
mode 0o640: true
```

## Paths: `std.fs.path`

```oof
@implicit pub ext []char as Path
pub char SEPARATOR = '/'
```

`Path` is a borrowed path: a `[]char` of its own type ([`ext`](../../language-reference/book/items/ext.html)). It
converts implicitly to and from `[]char`, and string literals and growable arrays `[char]` convert to it as well,
without a copy. A `Path` is a view: it lives as long as the text it was made from. The methods that build a new
path (`join`) return an owned `[char]`, which converts back to `Path` where one is needed; the methods that take a
part of a path (`parent`, `file_name`, `extension`) return a slice of it.

| Item | Description |
|---|---|
| `pub char SEPARATOR = '/'` | The separator of path components, `/`. |

| Method | Description |
|---|---|
| `pub u1 .is_absolute()` | Whether the path starts with `/`. |
| `pub [char] .join(Path rest)` | The path and `rest` joined by one separator, as a new string; see `join`. |
| `pub ?Path .file_name()` | The last component, or `none` for `""` and `"/"`; see `file_name`. |
| `pub ?Path .parent()` | The path without its last component, or `none` for `""` and `"/"`; see `parent`. |
| `pub ?Path .extension()` | The extension of the last component, or `none`; see `extension`. |
| `pub u1 .exists()` | Whether the path names an existing file, directory or other entry, following symbolic links: `false` for a dangling link and also when the path cannot be examined. |
| `pub u1 .is_file()` | Whether the path names a regular file, following symbolic links; `false` also when it cannot be examined. *Since 0.0.9.* |
| `pub u1 .is_dir()` | Whether the path names a directory, following symbolic links; `false` also when it cannot be examined. *Since 0.0.9.* |
| `pub u1 .is_symlink()` | Whether the path names a symbolic link (dangling or not). *Since 0.0.9.* |
| `pub Metadata .metadata() !FsErr` | The size, kind, permissions and modification time of the file, following symbolic links. Errors: `NOT_FOUND`, `DENIED`, `NOT_DIR`, `INVALID`, `OTHER`. |
| `pub Metadata .symlink_metadata() !FsErr` | The metadata of the path itself: for a symbolic link, the link, not its target. *Since 0.0.9.* |
| `pub u0 .set_permissions(Permissions p) !FsErr` | Sets the permissions, following symbolic links (e.g. `Permissions::from_mode(0o644)`). *Since 0.0.9.* |
| `pub [char] .canonicalize() !FsErr` | The absolute form of the path with every symbolic link resolved and without `.` and `..`; the path must exist. *Since 0.0.9.* |
| `pub u0 .symlink_to(Path target) !FsErr` | Creates a symbolic link at this path pointing to `target`, stored as given (a relative target is resolved from the link's directory). *Since 0.0.9.* |
| `pub u0 .hard_link_to(Path target) !FsErr` | Creates a hard link at this path to the existing file `target`: a second name for the same file, whose contents stay until every name is removed. A symbolic link `target` is linked itself; a directory cannot be linked (`DENIED`); `OTHER` for another file system. *Since 0.0.9.* |
| `pub [char] .read_link() !FsErr` | The target of the symbolic link as it was stored; `INVALID` if the path is no link. *Since 0.0.9.* |
| `pub u0 .remove_file() !FsErr` | Removes the file. A directory is an error (`IS_DIR`, `DENIED` on macOS): use `remove_dir`. |
| `pub u0 .remove_dir() !FsErr` | Removes the empty directory; `NOT_EMPTY` if it has entries. |
| `pub u0 .rename(Path to) !FsErr` | Renames the file or directory to `to`, replacing a file `to` if it exists. Both must be on the same file system. |
| `pub u0 .create_dir() !FsErr` | Creates the directory. Its parent must exist (`NOT_FOUND` otherwise); `EXISTS` if the path exists. |
| `pub u0 .create_dir_all() !FsErr` | Creates the directory and every missing one on the way to it (`mkdir -p`); nothing to do if it exists. *Since 0.0.9.* |
| `pub u0 .remove_dir_all() !FsErr` | Removes the directory with everything in it (`rm -r`); links inside are removed, not followed, and a link given as the path is removed alone. `NOT_DIR` for a file. Safe when another process changes the tree at the same time: each directory is opened relative to its parent's handle without following links, and each entry removed relative to its directory, so a directory replaced by a link meanwhile is removed as a link and nothing outside the tree is reached. Holds one open descriptor per directory level (`TOO_MANY` beyond the process's limit of open files). *Since 0.0.9.* |
| `pub u64 .copy(Path to) !FsErr` | Copies the contents and permissions of the file to `to`, replacing it if it exists; returns the bytes copied. The system copies the data itself where it can, without passing it through the program (`copy_file_range` on Linux, which may share the data between the files on Btrfs and XFS); otherwise, and for the rest after the system stops, through a buffer. *Since 0.0.9.* |
| `pub [DirEntry] .read_dir() !FsErr` | The entries of the directory (without `.` and `..`), in the order the system lists them (not sorted), each with its name, path and kind (below). Opens and closes the directory itself. Errors: `NOT_FOUND`, `NOT_DIR`, `DENIED`, `TOO_MANY`, `OTHER`. *Entries since 0.0.9; before, the names only.* |

### Directory entries

`p.read_dir()` returns the entries of a directory as `fs::DirEntry` values (*since 0.0.9*), a snapshot of the
listing: an entry may have been removed or replaced since.

```oof
for e in dir.read_dir()! {
    if e.kind()! == fs::Kind::Dir { io::println(f"{e.name()}/") } else { io::println(e.name()) }
}
```

| Method | Description |
|---|---|
| `pub Path .name()` | The name of the entry in its directory, e.g. `"notes.txt"`. |
| `pub Path .path()` | The path of the directory, as given to `read_dir`, joined with the name. |
| `pub Kind .kind() !FsErr` | The kind of the entry itself, not following a symbolic link (`Kind::Symlink` for a link). Most file systems report it in the listing, which costs nothing; where one does not, every call looks it up by the path (`symlink_metadata`) and can fail like that (`NOT_FOUND` for an entry removed since). |
| `pub Metadata .metadata() !FsErr` | The metadata of the file the entry names, following symbolic links, looked up by its path. |
| `pub Metadata .symlink_metadata() !FsErr` | The metadata of the entry itself, not following a symbolic link. |

## Example

```oof
use std.fs
use std.fs::{ File, Path }
use std.io

// The length of the text of the file `p`.
usize text_len(Path p) !fs::FsErr {
    mut f := File::open(p)!
    n := f.read_text().len
    f->try_close()!
    n
}

u8 main() {
    Path dir = "example-dir/notes"
    dir.create_dir_all() catch e {
        io::eprintln(f"cannot create {dir}: {e}")
        return 1
    }
    name := dir.join("notes.txt")
    Path file = name
    mut w := File::create(file)!!
    w.write_text("first line\n")
    w->close()
    mut f := File::append(file)!!
    f.try_write_text("second line\n") catch e {
        f->drop()                   // gives the file up: closes it, ignoring a failure
        io::eprintln(f"cannot append: {e}")
        return 1
    }
    f->close()
    mut r := File::open(file)!!
    io::print(r.read_text())
    r->close()
    m := file.metadata()!!
    io::println(f"{m.size} bytes, a file: {m.kind == fs::Kind::File}")
    io::println(f"{file.file_name() else ""} in {file.parent() else ""}, extension {file.extension() else ""}")
    backup := dir.join("notes.bak")
    io::println(f"copied {file.copy(backup)!!} bytes")
    Path missing = "no-such-file"
    n := text_len(missing) catch e {
        io::println(f"error: {e}")
        0
    }
    io::println(n)
    Path top = "example-dir"
    top.remove_dir_all()!!
    io::println(top.exists())
    0
}
```

```text
first line
second line
23 bytes, a file: true
notes.txt in example-dir/notes, extension txt
copied 23 bytes
error: NOT_FOUND
0
false
```

## Planned

An `@affine` file type that closes itself (ignoring errors) for scripts; copy offload on macOS (`fcopyfile`,
`clonefile`), where `copy` goes through a buffer.
