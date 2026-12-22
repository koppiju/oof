# Error handling

oof distinguishes two kinds of failure:

- **Errors** are expected failures that the caller is meant to handle, such as a missing file or malformed input.
  A function declares the type of the errors it can return with an error clause `!E`, and every caller must
  handle them explicitly. Errors are ordinary return values: returning an error is as cheap as returning a value,
  and destroys the function's locals the same way.
- **Panics** are failures the program cannot reasonably continue from: violated assumptions, failed runtime checks,
  and errors that the program chose not to handle. A panic prints a message and aborts the process immediately.

## Fallible functions

A function with an error clause `!E` is *fallible*. `E` is its *error type*: usually a C-like enum whose variants
are the errors, or an [enum set](items/enums.md#enum-sets) of several enums such as `!ParseErr | RangeErr`, but
*since 0.0.9-preview (D228)* any type can be an error type ([below](#error-types)). Until then errors were the ids of
[error sets](appendix/errsets.md), which enums replace.

```oof
@copy
enum MathErr(DIV_ZERO, Overflow)

u32 div(u32 a, u32 b) !MathErr {
    if b == 0 { oof::DIV_ZERO }
    a / b
}
```

*Since 0.0.9-preview*, `T f(...) !E` is the same signature as `Result[T, E] f(...)`, which may be written instead
(see [Results](types/results.md)).

A call of a fallible function `T f(...) !E` completes in one of two ways: it *succeeds* and yields a value of type
`T`, or it *fails* and yields an error of type `E`. The caller decides what happens on failure, with one of
[`catch`](#catch), [`!`](#forwarding-errors), or [`!!`](#aborting-on-errors), usually at the call itself. *Since
0.0.9-preview*, the outcome can also be stored as a [result](types/results.md#results-as-values) (`r := div(x, y)`)
and handled later; where a plain value is expected, the call must be handled:

```oof
u32 a = div(x, y) catch 0           // handle: use 0 on failure
u32 b = div(x, y)!                  // forward the error to our caller
u32 c = div(x, y)!!                 // panic on failure
u32 d = div(x, y)                   // error: unhandled errors of `MathErr` from call to `div`
```

A function can return both an optional and an error: `?Record find([]char key) !IoErr`. The error is handled
first, and the result is a `?Record`. The operators for `none` mirror those for errors (*since 0.0.9*):
`find(k)! else return none` forwards the error and gives `none` back, `find(k)!!?!` panics on both, and
`find(k)! else default` handles `none` with a fallback.

This requirement applies to every kind of call to a fallible function: calls of functions, methods, associated
functions, and calls through [function pointers](#function-pointers).

## Error types

*Since 0.0.9-preview (D228).* Any type can be an error type: `u0 check(u32 n) ![char]` fails with text,
`char next() !ParseErr` with a value of an enum whose variants carry payloads, `u8 f() !Failed` with a struct.

```oof
u0 check(u32 n) ![char] {
    if n > 9 { oof f"{n} is too big".to_str() }
    if n == 0 { oof "zero" }                    // converted to `[char]`
}

check(12) catch e { io::println(f"failed: {e}") }    // e: [char], owned by the block
```

1. Enums and enum sets are compared as sets of variants: a function may forward or raise the errors of a subset of
   its error type. A [union enum](items/enums.md#union-enums) (`enum AppErr = FsErr | ParseErr`, *since
   0.0.9-preview*) takes the errors of its members, but is not taken by them. For every other error type, the error
   types must be the same, or `!` converts the error by one visible `@implicit` constructor of the function's error
   type (see [Implicit constructors](types/conversions.md#implicit-constructors)):

   ```oof
   @copy
   pub enum AppErr(Fs(FsErr e), Parse(ParseErr e))

   impl AppErr {
       @implicit pub Self init(FsErr e) { Self::Fs(e) }
       @implicit pub Self init(ParseErr e) { Self::Parse(e) }
   }

   Config load(Path p) !AppErr {
       text := fs::read_text(p)!        // FsErr → AppErr::Fs by `AppErr::init(FsErr)`
       return parse_config(text)!       // ParseErr → AppErr::Parse
   }

   cfg := load(p) catch e {
       match e {
           AppErr::Fs(FsErr::NotFound) => io::println("no configuration, using the defaults"),
           AppErr::Fs(f) => io::println(f"cannot read the configuration: {f}"),
           AppErr::Parse(err) => io::println(f"bad configuration: {err}"),
       }
       Config::defaults()
   }
   ```

   An enum with one variant per error type keeps the original errors intact for `match` (*preview*: [enum
   constructors](items/enums.md#constructors)); a struct with an `@implicit` constructor works the same way when the
   errors should be turned into something else, such as a message.
2. `oof e` converts `e` to the function's error type like a value is converted where that type is expected (a
   string literal to `[char]`, an `@implicit` constructor). `oof::V` needs an enum as error type: for an enum
   with payloads, `oof::V(args)` constructs a variant like `E::V(args)` (positional or named arguments) and
   `oof::V` raises a variant without payload; `oof::E::V(args)` names the variant through its enum.
3. `catch e { .. }` binds the error as an owned value of the error type; `catch { .. }` destroys it, which a linear
   error type does not allow (bind and consume it). `!!` names an error that is no variant by its type in the
   panic message and, if the type implements `Fmt`, writes its value after it: "unhandled error of type `[char]`
   from call to check: zero".
4. Error types must not be `u0`, or (for now) hold links or slices: an error leaves the function that raised it. A
   type parameter can be an error type (`u32 retry[E](fn u32 () !E f) !E`); each instance holds its errors as its
   type needs.
5. A failed call holds an error of an enum set or enum without payloads as its variant id in one word, as before;
   any other error is held next to that word, sharing its storage with the value of a success. A large error type
   enlarges every result that carries it, on the success path too, so keep errors small and put large details
   behind an owner.

## Error unions

*Since 0.0.20 (preview), D249.* An error type may join any types with `|`: `u32 load(Path p) ![char] | u32 |
ParseErr` fails with text, with a number or with an error of `ParseErr`. Such an *error union* generalizes the
[enum sets](items/enums.md#enum-sets): a union of enums alone is an enum set, as before.

```oof
@copy
enum ParseErr(Empty, BAD_DIGIT)

u32 load(u32 n, []char s) ![char] | u32 | ParseErr {
    if n == 1 { oof "one" }                 // a string literal becomes the `[char]` member
    if n == 2 { oof 42 }                    // an integer literal: `u32` is the only integer member
    parse(s)!                               // `ParseErr` is a member: forwarded as it is
}

u0 show(u32 n, []char s) {
    v := load(n, s) catch e {
        match e {
            [char] msg     => io::println(f"text: {msg}"),
            u32 code       => io::println(f"code {code}"),
            ParseErr::Empty => io::println("empty input"),
            ParseErr p     => io::println(f"parse error {p}"),
        }
        0
    }
    io::println(f"{v}")
}
```

1. A union is a set of its members: their order and repetitions do not matter (`!u32 | [char]` is
   `![char] | u32 | u32`). A member that is itself a set or union contributes its members; an enum member keeps its
   variants, which `oof::V` and patterns name as for enum sets.
2. `oof v` converts `v` to the union: a value whose type is a member becomes that member, and a value of another type
   becomes the one member it converts to (a string literal the `[char]` member). A value that converts to no member or
   to several (`oof 5` for `!u32 | i64`) is an error whose hint converts it first (`oof 5 as u32`).
3. `call!` forwards an error whose type is a member, or a union or enum set whose members are all members of the
   function's union (each enum's variants contained). Forwarding anything else is an error that names the union to
   declare instead.
4. A `match` on a union has *type patterns* `T name` (`T _` without a binding, `T mut name`) for its members, next to
   the variant patterns of its enums. A type pattern on an enum member matches all its variants. The arms must cover
   every member and every variant, or end with `_`; a missing one is named in the error (`` `u32 _` not covered ``).
   A type pattern on a value that is no union holding values, or naming a type that is no member, is an error that
   lists the members.
5. A union is laid out as a tag plus its largest member, like an enum with one variant per member. Values of move
   types (`[char]`, structs with destructors) are moved into and out of it and destroyed with it as usual: catching,
   matching and dropping an error union need no runtime checks.
6. `{e}` writes the value of the member the union holds by the member's own [`Fmt`](#printing-errors), so a union
   whose members all implement `Fmt` implements it too.
7. A bare type parameter cannot be a member next to others: `!T | u32` would be ambiguous once `T` is `u32`. The
   error suggests wrapping it in a type of its own (`struct Failed[T](T error)`, then `!Failed[T] | u32`). A
   parameter alone (`!E`) is still an error type.
8. Unions of types other than enums are error types only, after `!` and as the error type of `Result[T, A | B]`;
   elsewhere `A | B` combines enums. General union types may come later.

## Inferred error sets

*Since 0.0.20 (preview), D249.* A bare `!` lets the compiler infer the error type from the body: `T f(..) ! { .. }`
fails with the [error union](#error-unions) of everything its body forwards (`call!`), throws (`oof ..`) and returns
as the error of a stored result.

```oof
u32 load(u32 n, []char s) ! {               // inferred: ![char] | u32 | ParseErr
    if n == 1 { oof "one" }                 // a message is raised as `[char]`
    if n == 2 { oof 42u32 }
    parse(s)!
}
```

1. The set is the least one that the body needs. Functions that call each other are solved together: every set
   starts empty and grows by what the bodies forward and throw until nothing changes, so `even` and `odd` that call
   each other with `!` fail with exactly the errors one of them throws. Sets that still grow after many rounds
   (through error types that nest deeper each time) are an error that asks to write the type.
2. A throw names a variant through its enum (`oof::ParseErr::Empty`): an unqualified `oof::Empty` has no declared
   type to look in. A string literal is thrown as `[char]`, other values as their own type.
3. Callers see the inferred set like a written one: they handle it, forward it and match its members. Hover in the
   language server shows it, marked `// inferred error set`.
4. A bare `!` needs a body: it is an error in function types (`fn u32 () !`), in trait members (declarations and
   implementations) and in functions without a body, whose errors must be known without one; the hint says to write
   the set. A function returning `Result[T, E]` cannot have it either.
5. A set that stays empty gets a warning that the function cannot fail, with a fix that removes the `!`.
6. A `pub` function of a library (liboof, a dependency, or a program whose root module is `lib.oof`) gets the
   warning `inferred_error_set`: its callers would depend on a set that changes with the body. The fix writes the
   inferred set; `@allow(inferred_error_set)` silences it.

## `Fallible` and `FromError`

*Since 0.0.9-preview (D228).* The prelude traits connect other types to error handling:

```oof
pub trait Fallible[T, E] { Result[T, E] into_result(Self self) }
pub trait FromError[E] { Self from_error(E error) }
```

- `catch`, `!` and `!!` handle a value of any type implementing `Fallible[T, E]`: they call `into_result` and
  handle its outcome. `Result` implements it.
- `x!` in a function that cannot fail but returns a type `R` implementing `FromError[E]` returns
  `R::from_error(e)` when `x` fails with `e` (converted to `E` as for forwarding), instead of failing:

```oof
impl FromError[FsErr] for Response {
    Self from_error(FsErr error) { Response(404) }
}

Response serve(Path p) {
    text := fs::read_text(p)!          // on an error: return Response::from_error(e)
    Response(200, text)
}
```

A type may implement `FromError` once per error type (*since 0.0.9-preview*): `impl FromError[FsErr] for Response`
and `impl FromError[NetErr] for Response` both exist, and `x!` picks the impl by the error type `E` of `x`:

1. the impl for `E` itself;
2. else the impl for a type `E` widens into without a conversion function (an enum into a set containing it,
   `DnsErr` into `NetErr | DnsErr`, a set into a larger set);
3. else the impl for a type an `@implicit` constructor converts `E` to.

On the first of these levels that has an impl, there must be exactly one; several are an error that labels them
(`!` cannot choose how `Response` takes the error of type `DnsErr`), fixed by an impl for `E` itself or by handling
the error with `catch`. An explicit call `Response::from_error(e)` takes the impl for the type of `e` as it is.

## Throwing errors

```text
oof_expr  = "oof" "::" path [ "(" arguments ")" ] [ "!!" ]   // path: a variant, `V` or `Enum::V`
          | "oof" expression [ "!!" ] ;
```

`oof::V` *throws* the variant `V`: the current function fails with `V`.

1. `V` must be a variant of the current function's error type. An unqualified name is looked up among the variants
   of that type. If an enum set contains several variants of that name, the variant must be qualified by its enum:
   `oof::IoErr::NotFound`.
2. A function without an error clause cannot throw: `oof::V` there is a compile error. Use `oof::V!!` to
   panic instead.
3. Throwing behaves like `return`. The function's live locals and parameters are destroyed in the same order as on
   a `return`, and control returns to the caller, which receives the error.
4. `oof e` throws the error held by the expression `e`, which converts to the function's error type (for enums
   and enum sets: its type is a subset of the error type). This form rethrows a [bound error](#binding-the-error).
5. Like `return`, a throw cannot leave a [`context` block](concurrency.md): `oof::V` and `oof e` inside a task
   block are compile errors (`oof::V!!` is allowed).

An `oof` expression is a [diverging expression](expr/index.md#diverging-expressions). It is usually written as a
statement (`oof::V`), but it can also stand where a value is expected: `u32 n = opt else oof::MISSING`. Like the
operand of `return`, the operand of `oof e` extends as far to the right as possible. A `!!` that directly follows
the operand belongs to the `oof` expression and is not applied to the operand as a postfix operator.

```oof
@copy
enum ParseErr(Empty, BAD_DIGIT)

u32 parse([]char s) !ParseErr {
    if s.len == 0 { oof::Empty }
    mut u32 v = 0
    for i in 0..s.len {
        u8 c = s[i] as u8
        if c < '0' as u8 || c > '9' as u8 { oof::ParseErr::BAD_DIGIT }
        v = v * 10 + (c - '0' as u8) as u32
    }
    v
}
```

## `catch`

```text
catch_expr = operand "catch" ( identifier block | block | value ) ;   // a binary operator, see Operators
```

`call catch v` evaluates the fallible call. If the call succeeds, its value is the value of the `catch` expression.
If it fails, the handler is evaluated instead, and its value becomes the value of the `catch` expression. The
handler is a value without braces (*since 0.0.9-preview*, D241), or a block when it needs statements or the error:

- `catch e { .. }` (a name followed by a block) binds the error to `e` in the block;
- `catch { .. }` is a block without binding;
- anything else is the value, an expression: `catch 0`, `catch x` (with a variable `x`), `catch return 1`,
  `catch default_port()`.

1. The left operand must be a call of a fallible function or a value of a type implementing
   [`Fallible`](#fallible-and-fromerror), such as a stored `Result` (*since 0.0.9-preview*). `catch` applied to
   anything else is a compile error.
2. The type of the `catch` expression is determined as for `if c { v } else { b }`, where `v` is the call's
   success value (see [Control flow](expr/control-flow.md)). The block either produces a value that unifies with
   the call's result type, or it diverges: `return`, `break`, `continue`, `oof` (throw or panic), or a panic.
3. `catch` is a binary operator on the level of [`else`](expr/operators.md#chains-of-else-and-catch), below `||`,
   and associates to the left (*since 0.0.9-preview*; before, it was a postfix operator). Its left operand takes all
   tighter operators: in `a + f() catch 0` the `catch` handles `a + f()`, which is an error at the unhandled call,
   so the handled call is parenthesized, `a + (f() catch 0)`. The value after `catch` extends over the tighter
   operators too (`f() catch a + b` falls back to `a + b`), except for an `as` at its end, which converts the whole
   expression (`f() catch 0 as u64` is `(f() catch 0) as u64`). A block closes the handler: operators after it apply
   to the whole expression (`f() catch { 0 } + 1` is `(f() catch { 0 }) + 1`).
4. `catch` removes exactly one layer, the result. For a `Result[?T, E]` (a call that can fail and returns an
   optional), `r catch v` with `v: T` gives the `?T` value `some(v)`, and `r catch v else w` handles both layers;
   for an optional result `?Result[T, E]`, `o else v catch w` does (see
   [Chains of `else` and `catch`](expr/operators.md#chains-of-else-and-catch)).
5. A `catch` directly after another `catch` handles the errors of the handler before it (*since 0.0.9-preview*,
   D-2026-12-13c): `a catch b catch c` is `a catch (b catch c)`. The alternatives are tried in order, and the last
   one may forward its error: `parse_call(ts) catch parse_id(ts) catch parse_number(ts)!` tries `parse_call`, then
   `parse_id`, then `parse_number`. After a block, the next `catch` handles the block's last expression
   (`a catch e { log(e); b } catch c` is `a catch e { log(e); b catch c }`), so an error bound by the next handler
   needs a name of its own. `else` still applies to everything to
   its left, so `r catch v else w` keeps its meaning. For a nested result `Result[Result[T, E1], E2]`, whose two
   layers are both handled by `catch`, the inner `catch` is parenthesized: `(r catch v) catch w`.

```oof
u32 r = div(x, y) catch 0                     // fallback value
u32 s = div(x, y) catch return 1              // leave the function
?u32 t = div(x, y) catch { none }             // the result type is ?u32
u32 v = div(x, y) catch e { log(e); 0 }       // with the error
u0 log_all([]u32 xs) {
    for x in xs {
        u32 q = div(100, x) catch continue    // x: u32
        io::println(f"{q}")
    }
}
Expr primary(&mut Tokens ts) !ParseErr {
    parse_call(ts) catch parse_id(ts) catch parse_number(ts)!   // the first alternative that succeeds
}
```

### Binding the error

`catch e { ... }` binds the error to the name `e` inside the block. `e` is an immutable local of the callee's
error type; for an enum set it is a value of the [set type](items/enums.md#enum-sets). It can be compared, matched,
passed on, and rethrown:

```oof
enum AppErr = IoErr | ParseErr

Config load_or_default([]char path) !AppErr {
    [char] text = read_file(path) catch e {
        match e {
            NotFound => return Config::default(),
            _                => oof e,       // rethrow all other I/O errors
        }
    }
    parse_config(&text)!
}
```

### Printing errors

Every enum without payloads and every enum set implements [`Fmt`](../../stdlib-reference/book/fmt.html)
(*since 0.0.9-preview*, D228; error sets did *since 0.0.7*, D154), so such a caught error can always be printed:
`{e}` writes its variant, `{e:#}` the variant qualified by the enum that declares it. This holds for sets too; the
qualification names the declaring enum, not the set the error was caught as:

```oof
@copy
enum ParseErr(Empty, BAD_DIGIT)
@copy
enum RangeErr(TOO_BIG)
enum NumErr = ParseErr | RangeErr

u32 v = parse(input) catch e {                  // e: NumErr
    io::println(f"failed: {e} ({e:#})")         // failed: TOO_BIG (RangeErr::TOO_BIG)
    0
}
```

Such a variant is padded like a string (`{e:>12}`), can be passed where a `Fmt` bound is required, and `e.to_str()`
is its name as a `[char]`. The names of `oof::NAME!!` (below) are no values; they appear in the panic message only.
Other error types are printed by their own `Fmt`, if they implement it.

### Matching errors

A [`match`](expr/match.md) on a caught error of an enum or enum set type `E` has arms whose patterns are variants
of `E`. They are written as paths, `IoErr::Denied`, because a single identifier in a pattern always introduces a
binding. The path may also go through a union enum or a named set that contains the variant (`AppErr::Denied`)
if the name is unambiguous there. Several variants can share an arm with `|`, and variants with payloads bind them
(`ParseErr::Unexpected(c, at)`). The arms must cover every variant of `E`, or end with a wildcard arm `_`. The
variants of a [union enum](items/enums.md#union-enums) are also written by their bare names, like those of an enum
(`NotFound | Denied => ..`).

```oof
[]char describe(IoErr e) {
    match e {
        IoErr::NotFound                     => "no such file",
        IoErr::Denied | IoErr::BrokenPipe   => "access failed",
    }
}
```

## Forwarding errors

`call!` forwards the error of a failed call: the current function immediately fails with the same error, as if
it had executed `oof e` with the caller's error `e`. On success, `call!` yields the call's value.

1. The operand must be a call of a fallible function with error type `S`, or a value of a type implementing
   [`Fallible`](#fallible-and-fromerror) with error type `S`.
2. The current function must have an error clause `!T` with `S ⊆ T` for enums and enum sets (see
   [Enum sets](items/enums.md#enum-sets)), or into whose error type `S` converts ([Error types](#error-types)), or
   return a type implementing `FromError[S]`. Otherwise forwarding is a compile error, because the error could
   escape undeclared.
3. As with any throw, the current function's live locals are destroyed before control returns. The temporaries of
   the current expression are destroyed too, including the values of operands that were already evaluated.
4. Like a throw, forwarding cannot leave a `context` block.

```oof
enum ReadErr = IoErr | ParseErr

u32 read_number([]char path) !ReadErr {
    [char] text = read_file(path)!      // IoErr → ReadErr
    parse(&text)!                        // ParseErr → ReadErr
}

u32 broken([]char path) !ParseErr {
    [char] text = read_file(path)!      // error: `IoErr` is not a subset of `ParseErr`
    parse(&text)!
}
```

`!` is a postfix operator with the same precedence as calls and field access. Note that `f()!=x` is lexed as
`f() != x`. Write `f()! == x` to compare a forwarded result.

## Error-path destructors

*Since 0.0.9.* Values of [linear types](ownership/lifecycle.md#destructors) are never destroyed implicitly, and an
error exit — the failure of a forwarded call `f()!`, or a throw `oof::V` / `oof e`, also inside a `catch` block —
destroys the live values of the function (rule 3 above). Without more, every `!` while such a value is live is
an error, and the code has to catch the error, give the value up and throw again.

The author of a linear type can mark its destructor, or another method that consumes the value, `@implicit(on_error)`:
it then runs where an error exit gives a value up, and nowhere else. On every other path the type stays linear: a function that succeeds must still consume
the value explicitly (`c->try_close()!`, which reports a failed close, or `c->close()`, which panics on it), and
forgetting that is still a compile error.

```oof
@linear
pub struct Conn(net::Socket sock)

impl Conn {
    pub u0 try_close(Self c) !NetErr { sock, .. := c; sock->try_close()! }

    /// Gives the connection up without reporting a failure.
    @implicit(on_error) pub u0 give_up(Self self) {}
}

u0 greet(SocketAddr a) !NetErr {
    mut c := connect(a)!
    c.send("hello")!            // if this fails, `c` is given up by `Conn::give_up`
    c->try_close()!             // success path: still explicit, its error is reported
}
```

1. `@implicit(on_error)` may be written on a method `u0 name(Self self)` of a linear type (*since 0.0.9*: any name,
   not only the destructor `drop`): exactly one parameter, `Self` by value, the result `u0`, no error clause and no type
   parameters of its own, since the exit calls it with the value alone and nothing could receive a result or an
   error. A type has at most one such method; marking two is an error that names both. The method stays an
   ordinary, explicit one: the type is linear, and the method can be called where it is visible (`c->give_up()`
   gives a value up on purpose, ignoring what `try_close` would report). The rules below call it the error-path
   destructor, whatever its name. The destructor `drop` of a linear type is never `pub` (*since 0.0.9-preview*, see
   [Structs](items/structs.md#linear-structs)), so an error-path destructor that acts in every module is a public
   method with another name, such as `give_up`; a private `@implicit(on_error) u0 drop` acts inside its module only.
2. It acts where it is visible, like `@implicit`: everywhere for a `pub` one, inside the declaring module for a
   private one. Elsewhere error exits treat the type as linear (the error names the functions that consume it).
3. At an error exit, every live value (variables, parameters, temporaries of the expression) is destroyed in the
   usual order. A value of a linear type with a visible error-path destructor is given up by calling it. Tuples and
   optionals are given up part by part: `(Conn, u32)` gives up its `Conn`, a `?Conn` only if it holds one (a test of
   the tag, no runtime check). Any other linear value left at an error exit is a compile error, as before.
4. An error-path destructor with an empty body (`@implicit(on_error) pub u0 give_up(Self self) {}`) gives up the fields
   of `self` in error mode: each field with a visible error-path destructor is given up by it, the others are
   destroyed as usual. In general, the fields left at the end of an error-path destructor's body may hold such
   values. That is how a wrapper (`Conn` above, `BufWriter` of `std.io`) gets one in one line. Like a destructor's, the
   body of a method marked `@implicit(on_error)` destroys `self` field by field, so `abort` below can take its fields
   apart.
5. A destructor has no error clause, so a failure inside it is handled there; a failed close on an error exit is
   discarded. The function fails with its own error anyway, and the descriptor is released either way.
6. Only exits that pass an error on run error-path destructors. A `catch` block that handles the error and goes on,
   returns a value or breaks out is an ordinary path, where the type is linear. Panics (`!!`, `oof::V!!`) run no
   destructors at all.
7. Not yet: growable arrays of such values (`[Conn]`) must still be empty when they are destroyed at an error exit,
   values of such types inside other structs and enums are given up only through those types' own error-path
   destructors, and generic code has no bound for "can be given up on an error exit".

A method with another name says what giving a value up means. A transaction rolls back where an error leaves a
function that still holds it, and must be committed on every other path:

```oof
@linear
pub struct Tx(Conn conn)

impl Tx {
    pub u0 commit(Self tx) !DbErr { .. }

    /// Rolls the transaction back.
    @implicit(on_error) pub u0 abort(Self self) { conn, .. := self; conn.send("ROLLBACK") catch {}; conn->give_up() }
}

u0 transfer(&mut Db db, u64 amount) !DbErr {
    tx := db.begin()!
    tx.debit(amount)!           // if this fails, `tx` is given up by `tx->abort()`
    tx->commit()!
}
```

The handles of the standard library need none: `File`, `Dir`, `DirHandle`, the sockets of `std.net` and `sal.net`
and `Lookup` are affine (*since 0.0.16*; linear with error-path destructors before), and their implicit destructors
close them on every path, error exits included, ignoring a failure. `BufWriter` has one, which drops the buffered
bytes. `Child` and `Future` have none: giving them up would have to wait for another process or thread.

An error-path destructor is a hidden call, though no runtime check: it does not appear in the text report. The
editor shows an inlay hint after every exit that gives something up with the calls it makes (`on error: c->give_up(),
tx->abort()`; the hover lists the methods), `--report=json` lists the exits under `error_releases` (each entry with
the method, `"destructor": "Tx::abort"`, and the call, `"call": "tx->abort()"`), and `--report=waits|panics|allocs` attribute
what the destructor does to the exit.

## Aborting on errors

`call!!` panics if the call fails. On success it yields the call's value. The panic message names the error and
the location of the `!!`. `!!` is how fallible functions are called where failure would be a bug, and how `main`,
which cannot have an error clause, deals with errors it does not handle otherwise:

```oof
u8 main() {
    c := load_or_default("app.conf")!!
    run(&c)
    0
}
```

A program stops with a message of its own with `oof "message"!!` (oof has no `panic` function; a call `panic(..)`
is an error that suggests this form): the panic prints the message, as it prints the text of every error held as a
value whose type implements `Fmt` (`oof e!!`, *since 0.0.16*). `oof::V!!` panics naming the variant `V`.
`oof "message"!!` is the general panic, for points that a run may reach; a point that no run should reach is
written [`unreachable("reason")`](expr/control-flow.md#unreachable) instead, the provable assertion: the compiler
proves it where it can and checks it at run time otherwise.

```oof
u8 main() {
    args := env::args()
    if args.len < 2 { oof "usage: tool FILE"!! }    // panic: error of type `[]char`: usage: tool FILE
    0
}
```

`!!` applies only to calls of fallible functions. [Optionals](types/optionals.md#inspecting-optionals) are unwrapped
with `?!` (*since 0.0.2*): if a function returns `?T` and can fail, `f()!!` handles the error and yields `?T`, and
`f()!!?!` also unwraps the optional.

### Plain and `try_` forms

*Since 0.0.9* (D218), the standard library gives an operation whose failure is rare two forms: the plain one has
no error clause and panics with the error (it calls the `try_` form with `!!`), the `try_` form returns it. Reading
standard input, writing to the console, reading and writing a file that is open and closing a handle are such
operations: `f->close()` and `f->try_close()!`, `io::readln()` and `io::try_readln()`. Operations that often fail
(opening a file, working with paths, parsing, the network) have only the form with the error clause. A handler
applied to the plain form is an error whose fix calls the `try_` form:

```oof
use std.fs::{ File, FsErr }

u0 save(File f) !FsErr {
    f->try_close()!             // `f->close()!` is an error: `close` cannot fail, it panics
}
```

## Error traces

*Preview (D227).* An error says *what* failed, not *where*: two `oof::INVALID_OPERATOR` in a parser fail with the
same variant. An *error trace* records where the error came from. In a build with error traces, every site where an error
leaves a function records itself in the trace of the running thread:

| Site | Recorded as | Effect on the trace |
|---|---|---|
| `oof::V` | `raised at` | starts a new trace |
| `oof e` | `rethrown at` | extends the trace of the error `e` (usually a caught one) |
| `f()!`, also with `else` and `?!` | `forwarded at` | extends the trace |

A panic with an error (`call!!`, `oof e!!`) prints the trace after its message, oldest site first, each with its
function:

```text
panic: unhandled error MathErr::DIV_ZERO from call to compute
  at main.oof:28:24
  error trace (oldest first):
    raised at main.oof:13:17 in div
    forwarded at main.oof:18:14 in half_of_ratio
    forwarded at main.oof:22:29 in compute
```

In a `catch` block, `e.trace()` returns the trace of the caught error `e`, whatever its type, a `std.fmt::ErrorTrace`. It implements
[`Fmt`](../../stdlib-reference/book/fmt.html): it is written one site per line, oldest first, without a final line
break. `{e:trace}` in an f-string writes the same:

```oof
u32 n = number(text) catch e {
    io::eprintln(f"cannot read the number: {e}\n{e:trace}")
    0
}
```

```text
cannot read the number: BAD_CHAR
raised at lexer.oof:9:29 in digit
forwarded at lexer.oof:15:42 in number
```

`e.trace()` is a copy taken when it is called (136 bytes, no allocation), so it can be kept and printed later;
`{e:trace}` reads the trace when the hole is written. If the thread's trace belongs to another error by then (one
raised later), it writes `(no error trace: a later error replaced it)`; in a build without error traces, a note
that the build records none.

1. A forward is located at its `!`, a raise at `oof`. `oof::V!!` panics with a new error and prints no trace.
2. Errors of every type have traces (*since 0.0.9-preview*): an error carried as a value (`![char]`, a struct, an
   enum with payloads) is traced like a variant, and its trace is read with `e.trace()` or `{e:trace}` on the error
   that `catch e { .. }` binds. A variant of an enum without payloads (or of an enum set) has a trace wherever it is
   a value. The trace knows a variant by its id, but all value errors by one common key: the trace belongs to the
   value error in flight whatever its type. So a later error of another variant or a value error replaces the trace
   of a caught one, a later value error of any type is not told apart from it (as a later error of the same variant
   is not), and a forward that converts the error to the function's error type (`FsErr` → `AppError`) continues
   the trace.
3. A trace keeps 32 sites: the first one and the 31 latest; a longer one shows how many were left out in between
   (`... 12 more ...`).
4. Every thread has a trace of its own, so tasks do not mix their errors. A `catch` leaves the trace as it is, so
   that it can be rethrown with `oof e`; the next `oof::V` on the thread starts a new trace. If an error passes a
   site while the thread's trace belongs to another one (an error raised and handled meanwhile, e.g. by an
   error-path destructor), the trace restarts there and says that its start is unknown.
5. Recording an exit is a few stores into a fixed buffer of the thread, only on the error path: it allocates
   nothing, waits for nothing and cannot fail, so it is allowed in `@noalloc`, `@nowait` and `@nopanic` functions.
   Successful calls cost nothing.
6. `oofc` records error traces by default, and so does `poof` in its `dev` mode. `--no-error-traces` (and `poof`'s
   `release` mode) turns them off: then no code is generated for them, and a panic with an error notes that the
   build records no trace. `--error-traces` turns them on again, e.g. for a release build
   ([compiler options](../../compiler-reference/book/options.html)).

## Panics

A *panic* stops the program. There is no unwinding: when a panic occurs, the runtime

1. writes a message to the standard error stream, consisting of the line `panic: <reason>`, the source location
   (`file:line:column`) of the operation that panicked, and, for failed memory-safety checks, the id of the check in
   the [instrumentation report](hbc/report.md),
2. aborts the process. On POSIX systems it raises `SIGABRT`, so the exit status indicates abnormal termination.

No destructor runs, no global or thread-local variable is destroyed, and buffered output that has not been flushed
may be lost. Panics cannot be caught.

Panics are caused by:

| Cause | Reason in the message |
|---|---|
| `oof::V!!` / `oof e!!` | `error Enum::V` |
| `call!!` on a failed call | `unhandled error Enum::V from call to f` (`f` is `a function pointer` for calls through function pointers) |
| `opt?!` on `none` | `unwrapped none` |
| integer overflow, division by zero, shift out of range | `integer overflow`, `division by zero`, `shift amount out of range` (see [Primitive types](types/primitive.md#integer-arithmetic)) |
| array or slice index out of range | `index i out of range for length n`, with the index and the length (*since 0.0.12, preview*: `runtime check B0001 in main failed: index 9 out of range for length 2`) |
| failed runtime memory-safety check | the kind of check (see [Runtime checks](hbc/runtime-checks.md)) |
| a reached [`unreachable`](expr/control-flow.md#unreachable) that the compiler could not prove | `runtime check N0001 in f failed: reached unreachable code: <reason>` (*since 0.0.12, preview*) |
| standard library functions | as documented for the function |

### `oof::V!!`

`oof::V!!` panics with error `V`. Unlike a throw:

1. `V` can be any variant of an enum without payloads visible in the current module (qualified:
   `oof::MathErr::DIV_ZERO!!`). An unqualified name is looked up in the current function's error type. *Since 0.0.7
   (D144)*, an unqualified name that the error type does not contain (or in a function without an error clause) need
   not be declared at all:
   `oof::THIS_SHOULD_NOT_HAPPEN!!` panics with that name, `panic: error THIS_SHOULD_NOT_HAPPEN`. The name only
   documents why the program stops; without `!!` an undeclared name stays a compile error.
2. It does not require an error clause, and it does not make the function fallible.
3. Editors complete after `oof::` the variants of the function's error type; in a function without an error clause,
   the variants of every enum without payloads visible there.

```oof
f32 hard_div(f32 a, f32 b) {
    if b == 0.0 { oof::MathErr::DIV_ZERO!! }
    a / b
}
```

## Where errors cannot occur

The following functions must not have an error clause. A failure inside them must be handled there, or must
panic:

- `main`,
- the intrinsic functions `init`, `clone`, and `drop` (the compiler calls them implicitly, so there is no call
  site at which an error could be handled),
- functions in `extern` blocks,
- `@test` functions.

## Function pointers

The type of a pointer to a fallible function includes its error type: `fn u32 (u32, u32) !MathErr`. A function with
error type `S` converts to a function pointer type with error type `T` if `S ⊆ T` for enums, enum sets and error
unions (`fn u32 (char) !ParseErr` converts to `fn u32 (char) !ParseErr | RangeErr`), and if they are equal otherwise. A
function without an error clause converts to any fallible pointer type with otherwise equal signature. Calls through
a fallible function pointer must be handled like direct calls. Code that accepts functions with arbitrary error
types takes the error type as a type parameter (`u32 retry[E](fn u32 () !E f) !E`).

```oof
fn u32 (u32, u32) !MathErr op = div
u32 r = op(6, 3)!!
```

## Errors and traits

A required trait function may declare an error type. Implementations may declare a subset of it, including none
(see [Trait impls](items/traits.md#trait-impls)). Calls through the trait are checked against the error type
declared in the trait.

## Summary

| Construct | Meaning |
|---|---|
| `@copy enum E(A, B)` | an error type with the errors `E::A`, `E::B` |
| `enum U = E \| F` | a union enum with the variants of `E` and `F`; `!E \| F` names the set inline |
| `T f() ![char] \| u32 \| E` | an error union: `f` fails with a value of one of the members (*since 0.0.20, preview*) |
| `match e { u32 n => .. }` | a type pattern: matches the member `u32` of an error union |
| `T f() ! { .. }` | the error set of `f` is inferred from its body (*since 0.0.20, preview*) |
| `T f() !E { ... }` | `f` returns a `T` or fails with an error of type `E`; the same as `Result[T, E] f()` |
| `oof::A`, `oof::A(x)` | fail the current function with the variant `A` (with a payload) |
| `oof e` | fail with the error held by `e` |
| `oof::E::A!!` | panic with `E::A` |
| `f() catch v` | on failure, the value `v` instead |
| `f() catch { ... }` | on failure, evaluate the block instead |
| `f() catch e { ... }` | the same, with the error bound to `e` |
| `f()!` | on failure, fail the current function with the same error |
| `f()!!` | on failure, panic |
| `e.trace()`, `{e:trace}` | where the caught error `e` (of any type) was raised and forwarded (preview) |
