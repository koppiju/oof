# Appendix: Former error sets

*This appendix is informative.* Until 0.0.9-preview, errors were *error ids* declared by a separate kind of item,
the *error set*. D228 replaced them by ordinary values: a function declares an [error type](../errors.md#error-types)
after `!`, usually an enum, and a combination of enums is an [enum set](../items/enums.md#enum-sets). This page
says how old code maps to the current language.

| Former | Now |
|---|---|
| `errset IoErr ( NotFound, Denied )` | `@copy enum IoErr(NotFound, Denied)` |
| `pub errset AppErr = IoErr \| ParseErr` | `pub enum AppErr = IoErr \| ParseErr` (a [union enum](../items/enums.md#union-enums), D234) |
| error id `IoErr::NotFound` | variant `IoErr::NotFound` |
| `!empty` | no error clause |
| `!all` | a named error type, or a type parameter (`u32 retry[E](fn u32 () !E f) !E`) |
| error set type, `S ⊆ T` | enum set type, compared by its variants the same way |

`errset`, `empty` and `all` are ordinary identifiers now. A declaration in the old form is still a compile error,
with a fix that rewrites it as in the table (`errset X ( .. )` becomes `@copy enum X( .. )`, `pub` kept; a union
becomes a union enum). Everything an error set could do carries over:

- The variants of a payload-free enum are numbered program-wide as [variant ids](../items/enums.md#variant-ids), so a
  failed call still holds its error in one word, and a set of several enums never confuses two variants of the
  same name.
- Every enum without payloads implements `Fmt` automatically: `{e}` writes the variant, `{e:#}` the variant
  qualified by its enum.
- `match` on an error, `oof::V`, `!`, `!!` and `catch` work as before; variants are written through their enum or
  through a union enum that contains them (`AppErr::Denied`, or bare `Denied` in patterns).

Unlike error ids, errors may now carry data: `oof::Unexpected(c, at)` raises a variant with a payload, and any type
(text, a struct) can be an error type.
