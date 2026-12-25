# Comments

A comment is text for the reader, which the compiler ignores.

```oof
// a comment up to the end of the line

/* a comment over
   several lines /* with another one inside */ */

/// The number of seats in a car.
pub i32 SEATS = 5
```

```ebnf
line_comment  = "//" { any character except line feed } ;
block_comment = "/*" { any character } "*/" ;
```

Block comments nest: each `/*` inside needs a `*/` of its own.

A comment that starts with `///` documents the item, field or enum variant that follows it. Editors show it when the
mouse points at the name.
