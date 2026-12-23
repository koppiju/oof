# Libraries

*(preview, D237)*

A library is a package that other packages use as a [dependency](dependencies.md). It has no `main` and no
executable:

```text
tui/
  poof.toml           [package] name = "tui", kind = "lib"
  src/lib.oof         the root module (dep.tui for its users)
  src/widgets.oof     a submodule (dep.tui.widgets)
  tests/render.oof    an integration test: a program that uses dep.tui
  tests/render.stdout what it must print
```

```toml
[package]
name = "tui"
kind = "lib"

[dependencies]        # the library's own dependencies, if any
```

The root module is always `src/lib.oof`; every other file of `src/` is a submodule. Inside the library, the modules
refer to each other relative to the current file (`use .widgets`) or through `src` (`use src.widgets`), which in a
library names its own `src/` directory. A library never names itself through `dep`. A library's name must be an
identifier, since its integration tests use it as `dep.<name>`; its users may give it another name (`poof add
--as`).

## Commands in a library

- `poof check` (or its alias `poof report`) checks all modules of the library.
- `poof test` runs the `@test` functions of the library and then its *integration tests*: every `tests/<test>.oof`
  is built as a program that depends on the library (as `dep.<name>`, with the library's own dependencies) into
  `target/<mode>/tests/<test>` and run. A test passes if it exits with 0 and, if there is a file
  `tests/<test>.stdout`, prints exactly its contents.
- `poof build` and `poof run` are errors: there is nothing to run. Examples that use the library are programs of
  their own, e.g. `examples/<name>/` with a `poof.toml` that declares the library as `{ path = "../.." }`.

The `@test` functions of a library are not run by the `poof test` of programs that use it.

## Publishing

A git repository can hold one library or several, each in a directory of its own (like
`oof-cc-estd`, whose libraries are added as `poof add git@github.com:koppiju/oof-cc-estd.git//tui`). Tags give its
users fixed versions to pin (`poof add ... --tag v0.1.0`).
