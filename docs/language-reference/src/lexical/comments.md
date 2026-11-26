# Comments

```text
line_comment  = "//" { any character except line feed } ;
block_comment = "/*" { any character } "*/" ;
```

Block comments nest: `/* a /* b */ c */` is a single comment. A comment starting with `///` documents the item that
follows it (or the field or variant on the following line); the compiler treats it like any other comment, and the
language server shows it on hover.
