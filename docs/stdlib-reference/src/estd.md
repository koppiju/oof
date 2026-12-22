# The extended standard library: estd

> **Preview** (D233): the layer is in place; its libraries are not part of a released version yet.

`std` holds the building blocks that nearly every program needs, and its interface changes rarely. Some libraries
are too large or too opinionated for that: a terminal user interface, for example, makes choices about drawing,
layout and input that another library could make differently. Such libraries live in the *extended standard
library*, the layer `estd`:

- They come with the compiler like `std`: `use estd.tui` works without installing anything, and a program that does
  not use a module pays nothing for it.
- They build on `std` (and `cix`) only, never on `sal` or on foreign functions, so they work on every target
  `std` supports. Whatever an `estd` library needs from the operating system first becomes part of `std`.
- They follow the rules of the whole library: no runtime checks in the instrumentation report, no operations that
  may panic, no warnings, a doc comment on every public item and a page in this book.
- Their interface may still change faster than that of `std` while they are in preview.

| Module | Contents |
|---|---|
| [`estd.tui`](estd-tui.md) | terminal user interfaces: frames drawn as a diff, styles and colours, key events, the terminal restored on exit and panic |
