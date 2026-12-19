# std.fs and std.fs.path

Files, directories and paths. `std.fs` opens files and reads and writes them as a whole, built on
[`sal.fs`](sal.md#salfs); its submodule `std.fs.path` declares the path type `Path`, whose methods do everything
else with a path: `p.read_text()`, `p.exists()`, `p.parent()`, `p.join("x")`. `std.fs` re-exports `Path`:

```oof
use std.fs                   // fs::open, fs::create, fs::append, ...
use std.fs::{ Path }         // the path type and, with it, its methods
```

Paths are byte strings with `/` as separator (POSIX), passed to the system unchanged. String literals, slices
`[]char` and growable arrays `[char]` convert to `Path` implicitly, without a copy: `fs::open("notes.txt")`,
`Path p = name`. A method call does not convert its receiver, so the methods of `Path` are called on a `Path`
value: declare one (`Path p = "notes.txt"`), then type `p.` to see everything a path can do, or convert in place
with `as`: `("a/b" as Path).parent()`. The error for `"a/b".parent()` says so.

## Ownership of files

A `File` is *linear*: every file a program opens must be closed with `f->close()`, which consumes it. A program
that can lose a file (forgets to close it, or returns early on some path) does not compile. Closing can fail, and
the error is reported, because a failed close may mean that written data is lost. The whole-file methods of
`Path` (`read_bytes`, `read_text`, `write_bytes`, `write_text`, `read_dir`) open and close the file themselves, on
every path, also when reading or writing fails.

## Errors

Every fallible function and method fails with [`FsErr`](sal.md#salfs), re-exported here:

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
| `File` | An open file or pipe end (linear). Its methods: `usize f.read([]mut u8 buf) !FsErr` and `f.read([]mut char buf)` (bytes read, 0 at the end), `usize f.write([]u8 bytes) !FsErr` and `f.write([]char text)` (bytes written, possibly fewer than given), `u64 f.seek(Seek to) !FsErr`, `u0 f.sync() !FsErr`, and `u0 f->close() !FsErr`. See [`sal.fs`](sal.md#salfs). Implements [`std.io`](io.md)'s `Read` and `Write`: `f.read_to_end(&mut out)`, `f.read_text_to_end(&mut text)`, `f.read_exact(buf)`, `f.write_all(bytes)`, `f.write_text(text)` (errors `IoErr`). |
| `FsErr` | Why a file system operation failed (above). |
| `Metadata` | `@copy struct Metadata(pub u64 size, pub FileKind kind, pub i64 modified_s, pub u32 modified_ns)`: the size in bytes, the kind and the time of the last modification (seconds and nanoseconds since 1970-01-01 00:00 UTC). |
| `Kind` | `FileKind` under the name `Kind`: what a path names, `Kind::File`, `Kind::Dir`, `Kind::Symlink` or `Kind::Other`. |

## Opening, reading and writing files

| Function | Description |
|---|---|
| `pub File open(Path p) !FsErr` | Opens the existing file `p` for reading. The caller owns the file and must close it with `f->close()`. Errors: `NOT_FOUND`, `DENIED`, `IS_DIR`, `TOO_MANY`, `INVALID`, `OTHER`. |
| `pub File create(Path p) !FsErr` | Opens the file `p` for writing: creates it if it does not exist and empties it if it does. The caller must close it with `f->close()`. Errors: `NOT_FOUND` (missing parent directory), `DENIED`, `IS_DIR`, `NO_SPACE`, `OTHER`. |
| `pub File append(Path p) !FsErr` | Opens the file `p` for appending: creates it if it does not exist; every write goes to its end. The caller must close it with `f->close()`. |

A file open for reading or writing is read and written through its own methods (`f.read`, `f.write`, partial) and
those of the traits `std.io::Read` and `Write` (*since 0.0.8*; they replace the functions `fs::read_to_end(&mut f,
out)` and `fs::write_all(&mut f, bytes)` of earlier versions):

```oof
use std.fs
use std.fs::{ Path }
use std.io
use std.io::{ Read, Write }

// Writes a line into the file `p`, then reads the file back as text.
[char] round_trip(Path p) !io::IoErr {
    mut f := fs::create(p)!
    f.write_line("first") catch e {
        f->close() catch {}
        oof e
    }
    f->close()!
    mut g := fs::open(p)!
    mut [char] text = new [char]
    g.read_text_to_end(&mut text) catch e {
        g->close() catch {}
        oof e
    }
    g->close()!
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
| `pub Metadata .metadata() !FsErr` | The size, kind and modification time of the file, following symbolic links. Errors: `NOT_FOUND`, `DENIED`, `NOT_DIR`, `INVALID`, `OTHER`. |
| `pub [u8] .read_bytes() !FsErr` | The whole contents of the file. Opens and closes the file itself, also when reading fails. Errors: those of `fs::open` and of reading. |
| `pub [char] .read_text() !FsErr` | The whole contents of the file as text (not checked to be UTF-8). Opens and closes the file itself, also when reading fails. text := notes.read_text() catch e { .. } |
| `pub u0 .write_bytes([]u8 bytes) !FsErr` | Replaces the contents of the file (created if missing) by `bytes`. Opens and closes the file itself, also when writing fails. |
| `pub u0 .write_text([]char text) !FsErr` | Replaces the contents of the file (created if missing) by `text`. Opens and closes the file itself, also when writing fails. |
| `pub u0 .remove_file() !FsErr` | Removes the file. A directory is an error (`IS_DIR`, `DENIED` on macOS): use `remove_dir`. |
| `pub u0 .remove_dir() !FsErr` | Removes the empty directory; `NOT_EMPTY` if it has entries. |
| `pub u0 .rename(Path to) !FsErr` | Renames the file or directory to `to`, replacing a file `to` if it exists. Both must be on the same file system. |
| `pub u0 .create_dir() !FsErr` | Creates the directory. Its parent must exist (`NOT_FOUND` otherwise); `EXISTS` if the path exists. |
| `pub [[char]] .read_dir() !FsErr` | The names of the entries of the directory (without `.` and `..`), in the order the system lists them (not sorted). Opens and closes the directory itself. Errors: `NOT_FOUND`, `NOT_DIR`, `DENIED`, `OTHER`. |

## Example

```oof
use std.fs
use std.fs::{ Path }
use std.io
use std.io::{ Write }

u8 main() {
    Path dir = "example-dir"
    dir.create_dir() catch e {
        io::eprintln(f"cannot create {dir}: {e}")
        return 1
    }
    name := dir.join("notes.txt")
    Path file = name
    file.write_text("first line\n")!!
    mut f := fs::append(file)!!
    f.write_text("second line\n") catch e {
        f->close() catch {}
        io::eprintln(f"cannot append: {e}")
        return 1
    }
    f->close()!!
    io::print(file.read_text()!!)
    m := file.metadata()!!
    io::println(f"{m.size} bytes, a file: {m.kind == fs::Kind::File}")
    io::println(f"{file.file_name() ?? ""} in {file.parent() ?? ""}, extension {file.extension() ?? ""}")
    Path missing = "no-such-file"
    text := missing.read_text() catch e {
        io::println(f"error: {e}")
        "".to_str()
    }
    io::println(text.len)
    file.remove_file()!!
    dir.remove_dir()!!
    io::println(dir.exists())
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
