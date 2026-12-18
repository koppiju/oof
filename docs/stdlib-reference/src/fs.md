# std.fs and std.fs.path

Files, directories and paths. `std.fs` is built on [`sal.fs`](sal.md#salfs); its submodule `std.fs.path` handles
paths as text and touches no file system. `std.fs` re-exports the items of `std.fs.path`, so most programs need only
one import:

```oof
use std.fs                   // fs::open, fs::read_text, fs::join, fs::Path, ...
use std.fs::{ Path }         // the path type by its own name
use std.fs.path              // the path module itself: path::join, path::parent, ...
```

Paths are byte strings with `/` as separator (POSIX), passed to the system unchanged. The functions take a
[`Path`](#paths-stdfspath): string literals, slices `[]char` and growable arrays `[char]` convert to it implicitly,
without a copy, so `fs::open("notes.txt")` and `fs::open(name)` both work.

## Ownership of files

A `File` is *linear*: every file a program opens must be closed with `f->close()`, which consumes it. A program
that can lose a file (forgets to close it, or returns early on some path) does not compile. Closing can fail, and
the error is reported, because a failed close may mean that written data is lost. The whole-file functions
(`read_all`, `read_text`, `write_file`, `read_dir`) open and close the file themselves, on every path, also when
reading or writing fails.

## Errors

Every fallible function fails with [`FsErr`](sal.md#salfs), re-exported here:

`NOT_FOUND`, `DENIED`, `EXISTS`, `IS_DIR`, `NOT_DIR`, `NOT_EMPTY`, `NO_SPACE`, `BUSY`, `TOO_MANY`, `INTERRUPTED`,
`INVALID`, `UNSUPPORTED`, `OTHER`.

The port maps the system's error codes to these ids; codes without a portable meaning become `OTHER`. A path longer
than 4095 bytes or containing a zero byte is `INVALID`.

## Re-exported from `sal.fs`

```oof
pub use sal.fs::{ File, FsErr, Metadata, FileKind as Kind }
```

| Item | Description |
|---|---|
| `File` | An open file or pipe end (linear). Its methods: `usize f.read([]mut u8 buf) !FsErr` and `f.read([]mut char buf)` (bytes read, 0 at the end), `usize f.write([]u8 bytes) !FsErr` and `f.write([]char text)` (bytes written, possibly fewer than given), `u64 f.seek(Seek to) !FsErr`, `u0 f.sync() !FsErr`, and `u0 f->close() !FsErr`. See [`sal.fs`](sal.md#salfs). |
| `FsErr` | Why a file system operation failed (above). |
| `Metadata` | `@copy struct Metadata(pub u64 size, pub FileKind kind, pub i64 modified_s, pub u32 modified_ns)`: the size in bytes, the kind and the time of the last modification (seconds and nanoseconds since 1970-01-01 00:00 UTC). |
| `Kind` | `FileKind` under the name `Kind`: what a path names, `Kind::File`, `Kind::Dir`, `Kind::Symlink` or `Kind::Other`. |

## Opening files

| Function | Description |
|---|---|
| `pub File open(Path p) !FsErr` | Opens the existing file `p` for reading. The caller owns the file and must close it. |
| `pub File create(Path p) !FsErr` | Opens the file `p` for writing: creates it if it does not exist and empties it if it does. |
| `pub File append(Path p) !FsErr` | Opens the file `p` for appending: creates it if it does not exist; every write goes to its end. |

## Reading and writing

| Function | Description |
|---|---|
| `pub u0 read_to_end(&mut File f, &mut [u8] out) !FsErr` | Reads `f` from its position to the end and appends the bytes to `out`. `f` stays open; on an error, `out` keeps what was read before. |
| `pub u0 read_to_end(&mut File f, &mut [char] out) !FsErr` | The same for text (the bytes are not checked to be UTF-8). |
| `pub [u8] read_all(Path p) !FsErr` | The whole contents of the file `p`, in a new array. |
| `pub [char] read_text(Path p) !FsErr` | The whole contents of the file `p` as text, not checked to be UTF-8. |
| `pub u0 write_all(&mut File f, []u8 bytes) !FsErr` | Writes all of `bytes` to `f`, repeating partial writes. `f` stays open. |
| `pub u0 write_all(&mut File f, []char text) !FsErr` | Writes all of `text` to `f`, repeating partial writes. |
| `pub u0 write_file(Path p, []u8 bytes) !FsErr` | Replaces the contents of the file `p` (created if missing) by `bytes`. |
| `pub u0 write_file(Path p, []char text) !FsErr` | Replaces the contents of the file `p` (created if missing) by `text`. |

## Metadata and directories

| Function | Description |
|---|---|
| `pub u1 exists(Path p)` | Whether `p` names an existing file, directory or other entry, following symbolic links. `false` also for a dangling link and when the path cannot be examined. |
| `pub Metadata metadata(Path p) !FsErr` | The metadata of `p`, following symbolic links. |
| `pub u0 remove(Path p) !FsErr` | Removes the file `p`. A directory is an error (`IS_DIR`, or `DENIED` on macOS): use `remove_dir`. |
| `pub u0 remove_dir(Path p) !FsErr` | Removes the empty directory `p`; `NOT_EMPTY` if it has entries. |
| `pub u0 rename(Path from, Path to) !FsErr` | Renames `from` to `to`, replacing a file `to` if it exists. Both must be on the same file system. |
| `pub u0 create_dir(Path p) !FsErr` | Creates the directory `p`. Its parent must exist (`NOT_FOUND` otherwise); `EXISTS` if `p` exists. |
| `pub [[char]] read_dir(Path p) !FsErr` | The names of the entries of the directory `p`, without `.` and `..`, in the order the system lists them (not sorted). |

## Paths: `std.fs.path`

```oof
@implicit pub ext []char as Path
pub char SEPARATOR = '/'
```

`Path` is a borrowed path: a `[]char` of its own type ([`ext`](../../language-reference/book/items/ext.html)). It
converts implicitly to and from `[]char`, and string literals and growable arrays `[char]` convert to it as well,
without a copy. A `Path` is a view: it lives as long as the text it was made from. The functions that build a new
path return an owned `[char]`, which converts back to `Path` where one is needed.

| Item | Description |
|---|---|
| `pub char SEPARATOR` | The separator of path components, `'/'`. |
| `pub u1 is_absolute(Path p)` | Whether `p` starts with `/`. |
| `pub [char] join(Path base, Path rest)` | `base` and `rest` joined by one separator, as a new string; `rest` alone if it is absolute or `base` is empty. `join("a", "b")` and `join("a/", "b")` are `"a/b"`, `join("a", "/b")` is `"/b"`. |
| `pub ?Path file_name(Path p)` | The last component, ignoring trailing separators (`"a/b.txt"` → `"b.txt"`, `"a/b/"` → `"b"`), or `none` for `""` and `"/"`. A slice of `p`. |
| `pub ?Path parent(Path p)` | `p` without its last component (`"a/b/c"` → `"a/b"`, `"/a"` → `"/"`, `"a"` → `""`), or `none` for `""` and `"/"`. A slice of `p`. |
| `pub ?Path extension(Path p)` | The extension of the last component without the dot (`"a/b.tar.gz"` → `"gz"`), or `none`; a leading dot (`".profile"`) starts no extension. A slice of `p`. |

The same operations are methods of `Path`, for a value that already is a `Path`:

| Method | Description |
|---|---|
| `pub u1 .is_absolute()` | `is_absolute(p)`. |
| `pub [char] .join(Path rest)` | `join(p, rest)`. |
| `pub ?Path .file_name()` | `file_name(p)`. |
| `pub ?Path .parent()` | `parent(p)`. |
| `pub ?Path .extension()` | `extension(p)`. |

A string literal or a `[]char` has no `Path` methods (method calls do not convert their receiver); call the
functions, or declare a `Path` first: `Path p = name`.

## Example

```oof
use std.fs
use std.fs::{ Path }
use std.io

u8 main() {
    dir := "example-dir"
    fs::create_dir(dir) catch e {
        io::eprintln(f"cannot create {dir}: {e}")
        return 1
    }
    file := fs::join(dir, "notes.txt")
    fs::write_file(file, "first line\n")!!
    mut f := fs::append(file)!!
    fs::write_all(&mut f, "second line\n") catch e {
        f->close() catch {}
        io::eprintln(f"cannot append: {e}")
        return 1
    }
    f->close()!!
    text := fs::read_text(file)!!
    io::print(text)
    m := fs::metadata(file)!!
    io::println(f"{m.size} bytes, a file: {m.kind == fs::Kind::File}")
    Path p = file
    io::println(f"{p.file_name() ?? ""} in {p.parent() ?? ""}, extension {p.extension() ?? ""}")
    missing := fs::read_text("no-such-file") catch e {
        io::println(f"error: {e}")
        "".to_str()
    }
    io::println(missing.len)
    fs::remove(file)!!
    fs::remove_dir(dir)!!
    io::println(fs::exists(dir))
    0
}
```

```text
first line
second line
23 bytes, a file: true
notes.txt in example-dir, extension txt
error: NOT_FOUND
0
false
```

## Planned

Buffered files, and an `@affine` file type that closes itself (ignoring errors) for scripts.
