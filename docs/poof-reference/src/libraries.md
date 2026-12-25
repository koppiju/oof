# Libraries

A library is a project that other projects use as a [dependency](dependencies.md). It has no `main`.

```text
shapes/
  poof.toml
  src/lib.oof         the main module, `dep.shapes` for its users
  src/round.oof       another module, `dep.shapes.round`
  tests/area.oof      a program that tests the library
  tests/area.stdout   what this program must print
```

The file `poof.toml` says that this is a library:

```toml
[package]
name = "shapes"
kind = "lib"
```

`src/lib.oof` contains what users get with `use dep.shapes`. Only what is marked `pub` is visible to them:

```oof,test
@copy
pub struct Square(pub u32 side)

impl Square {
    pub u32 .area() => this.side * this.side
}

@test
u0 area_of_square() {
    area := Square(3).area()
    ensure area == 9
}
```

Inside the library, modules import each other with `use .round`, relative to the current file, or `use src.round`, starting at the
directory `src`.

## Testing a library

`poof test` first runs the functions marked with `@test`. Then it runs the *integration tests*: every file in the directory `tests` is a
program that uses the library like any other user. This is `tests/area.oof`:

```oof,item
use std.io
use dep.shapes::{ Square }

u8 main() {
    io::println(Square(4).area())
    0
}
```

```console
$ poof test
running 1 test
test area_of_square ... ok

test result: ok. 1 passed; 0 failed

running 1 integration test
…
test tests/area.oof ... ok

integration test result: ok. 1 passed; 0 failed
```

An integration test passes if its exit code is 0 and if it prints exactly what is in the file with the extension `.stdout`. Without
such a file, the output does not matter.

The tests of a library run only in the library itself, not in the projects that use it.

## Other commands

`poof check` checks all modules of the library. `poof build` and `poof run` are not possible, because there is no program. For
examples, create projects of their own in the library's directory, such as `examples/<name>/`, with the dependency
`shapes = { path = "../.." }`.

## Publishing a library

Put the library into a git repository. A repository can contain several libraries, each in its own directory; users then
add one of them with `poof add <repository>//<directory>`. With tags such as `v0.1.0`, users can choose a version:
`poof add <repository>//<directory> --tag v0.1.0`.
