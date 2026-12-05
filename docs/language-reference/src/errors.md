# Error handling

oof distinguishes two kinds of failure:

- **Errors** are expected failures that the caller is meant to handle, such as a missing file or malformed input.
  A function declares the errors it can return with an [error set](items/errsets.md) clause, and every caller must
  handle them explicitly. Errors are ordinary return values: returning an error is as cheap as returning a value,
  and destroys the function's locals the same way.
- **Panics** are failures the program cannot reasonably continue from: violated assumptions, failed runtime checks,
  and errors that the program chose not to handle. A panic prints a message and aborts the process immediately.

## Fallible functions

A function with an error set clause `!E` is *fallible*. *Since 0.0.9-preview (D228)*, `E` is a type: an error set,
a C-like enum that is not generic, or an [enum set](items/enums.md#enum-sets) such as `!ParseErr | RangeErr`
(error sets and enums can be mixed). An enum's variants are its errors, and everything below that says "error id"
holds for them as well. A caught error of an error type that is a single enum is a value of that enum.

```oof
errset MathErr ( DIV_ZERO, Overflow )

u32 div(u32 a, u32 b) !MathErr {
    if b == 0 { oof::DIV_ZERO }
    a / b
}
```

*Since 0.0.9-preview*, `T f(...) !E` is the same signature as `Result[T, E] f(...)`, which may be written instead
(see [Results](types/results.md)).

A call of a fallible function `T f(...) !E` completes in one of two ways: it *succeeds* and yields a value of type
`T`, or it *fails* and yields an error id of `E`. The caller decides what happens on failure, with one of
[`catch`](#catch), [`!`](#forwarding-errors), or [`!!`](#aborting-on-errors), usually at the call itself. *Since
0.0.9-preview*, the outcome can also be stored as a [result](types/results.md#results-as-values) (`r := div(x, y)`)
and handled later; where a plain value is expected, the call must be handled:

```oof
u32 a = div(x, y) catch { 0 }       // handle: use 0 on failure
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

1. Error sets, enums without payloads and enum sets are compared as sets: a function may forward or raise the
   errors of a subset of its error type. For every other error type, the error types must be the same, or `!`
   converts the error by one visible `@implicit` constructor of the function's error type (see
   [Implicit constructors](types/conversions.md#implicit-constructors)):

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

## Throwing errors

```text
oof_expr  = "oof" "::" path [ "(" arguments ")" ] [ "!!" ]   // path: an error id or variant, `E` or `Set::E`
          | "oof" expression [ "!!" ] ;
```

`oof::E` *throws* the error id `E`: the current function fails with `E`.

1. `E` must be an id of the current function's error set. An unqualified name is looked up among the ids of that
   set. If the set contains several ids of that name, the id must be qualified: `oof::IoErr::NotFound`.
2. A function without an error set clause cannot throw: `oof::E` there is a compile error. Use `oof::E!!` to
   panic instead.
3. Throwing behaves like `return`. The function's live locals and parameters are destroyed in the same order as on
   a `return`, and control returns to the caller, which receives the error.
4. `oof e` throws the error held by the expression `e`, whose type must be an error set type `S` with `S` a subset
   of the function's error set. This form rethrows a [bound error](#binding-the-error).
5. Like `return`, a throw cannot leave a [`context` block](concurrency.md): `oof::E` and `oof e` inside a context
   block are compile errors (`oof::E!!` is allowed).

An `oof` expression is a [diverging expression](expr/index.md#diverging-expressions). It is usually written as a
statement (`oof::E`), but it can also stand where a value is expected: `u32 n = opt else oof::MISSING`. Like the
operand of `return`, the operand of `oof e` extends as far to the right as possible. A `!!` that directly follows
the operand belongs to the `oof` expression and is not applied to the operand as a postfix operator.

```oof
errset ParseErr ( Empty, BAD_DIGIT )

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
catch_expr = postfix "catch" [ identifier ] block ;      // a postfix operator, see Operators
```

`call catch b` evaluates the fallible call. If the call succeeds, its value is the value of the `catch` expression.
If it fails, the block `b` is evaluated instead, and its value becomes the value of the `catch` expression.

1. The left operand must be a call of a fallible function. `catch` applied to anything else is a compile error.
2. The type of the `catch` expression is determined as for `if c { v } else { b }`, where `v` is the call's
   success value (see [Control flow](expr/control-flow.md)). The block either produces a value that unifies with
   the call's result type, or it diverges: `return`, `break`, `continue`, `oof` (throw or panic), or a panic.
3. `catch` binds tighter than every binary operator. In `a + f() catch { 0 }`, the `catch` applies to `f()`, and
   the sum is `a + (f() catch { 0 })`.

```oof
u32 r = div(x, y) catch { 0 }                 // fallback value
u32 s = div(x, y) catch { return 1 }         // leave the function
?u32 t = div(x, y) catch { none }             // the result type is ?u32
u0 log_all([]u32 xs) {
    for x in xs {
        u32 q = div(100, x) catch { continue }    // x: u32
        io::println(f"{q}")
    }
}
```

### Binding the error

`catch e { ... }` binds the error id to the name `e` inside the block. `e` is an immutable local of the callee's
error set type (see [Error sets as types](items/errsets.md#error-sets-as-types)). It can be compared, matched,
passed on, and rethrown:

```oof
errset AppErr = IoErr | ParseErr

Config load_or_default([]char path) !AppErr {
    [char] text = read_file(path) catch e {
        match e {
            IoErr::NotFound => return Config::default(),
            _                => oof e,       // rethrow all other I/O errors
        }
    }
    parse_config(&text)!
}
```

### Printing errors

*Since 0.0.7 (D154).* Every error set implements [`Fmt`](../../stdlib-reference/book/fmt.html), so a caught error can
always be printed: `{e}` writes its id, `{e:#}` the id qualified by the error set that declares it. This holds for
combined sets too; the qualification names the declaring set, not the union the error was caught as:

```oof
errset ParseErr ( Empty, BAD_DIGIT )
errset RangeErr ( TOO_BIG )
errset NumErr = ParseErr | RangeErr

u32 v = parse(input) catch e {                  // e: NumErr
    io::println(f"failed: {e} ({e:#})")         // failed: TOO_BIG (RangeErr::TOO_BIG)
    0
}
```

An error id is padded like a string (`{e:>12}`), can be passed where a `Fmt` bound is required, and `e.to_str()` is
its id as a `[char]`. The ids of `oof::NAME!!` (below) are no values; they appear in the panic message only.

### Matching errors

A [`match`](expr/match.md) on a value of an error set type `E` has arms whose patterns are error ids of `E`.
They are written as paths, `IoErr::Denied`, because a single identifier in a pattern always introduces a binding.
The path may also go through a union that contains the id (`AppErr::Denied`) if the name is unambiguous there.
Several ids can share an arm with `|`. The arms must cover every id of `E`, or end with a
wildcard arm `_`. Since `all` contains every error of the program, matching on a value of type `all` always needs
`_`.

```oof
[]char describe(IoErr e) {
    match e {
        IoErr::NotFound                     => "no such file",
        IoErr::Denied | IoErr::BrokenPipe   => "access failed",
    }
}
```

## Forwarding errors

`call!` forwards the error of a failed call: the current function immediately fails with the same error id, as if
it had executed `oof e` with the caller's error `e`. On success, `call!` yields the call's value.

1. The operand must be a call of a fallible function with error set `S`.
2. The current function must have an error set clause `!T` with `S ⊆ T` (see
   [Set semantics](items/errsets.md#set-semantics)). Otherwise forwarding is a compile error, because the error
   could escape undeclared.
3. As with any throw, the current function's live locals are destroyed before control returns. The temporaries of
   the current expression are destroyed too, including the values of operands that were already evaluated.
4. Like a throw, forwarding cannot leave a `context` block.

```oof
errset ReadErr = IoErr | ParseErr

u32 read_number([]char path) !ReadErr {
    [char] text = read_file(path)!      // IoErr ⊆ ReadErr
    parse(&text)!                        // ParseErr ⊆ ReadErr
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
error exit — the failure of a forwarded call `f()!`, or a throw `oof::E` / `oof e`, also inside a `catch` block —
destroys the live values of the function (rule 3 above). Without more, every `!` while a file or socket is open is
an error, and the code has to catch the error, give the handle up and throw again.

The author of a linear type can mark its destructor, or another method that consumes the value, `@implicit(on_error)`:
it then runs where an error exit gives a value up, and nowhere else. On every other path the type stays linear: a function that succeeds must still consume
the value explicitly (`f->try_close()!`, which reports a failed close, or `f->close()`, which panics on it), and
forgetting that is still a compile error.

```oof
@linear
pub struct Conn(net::Socket sock)

impl Conn {
    pub u0 try_close(Self c) !NetErr { sock, .. := c; sock->try_close()! }

    /// Gives the connection up without reporting a failure.
    @implicit(on_error) pub u0 drop(Self self) {}
}

u0 greet(SocketAddr a) !NetErr {
    mut c := connect(a)!
    c.send("hello")!            // if this fails, `c` is given up by `Conn::drop`
    c->try_close()!             // success path: still explicit, its error is reported
}
```

1. `@implicit(on_error)` may be written on a method `u0 name(Self self)` of a linear type (*since 0.0.9*: any name,
   not only the destructor `drop`): exactly one parameter, `Self` by value, the result `u0`, no error set and no type
   parameters of its own, since the exit calls it with the value alone and nothing could receive a result or an
   error. A type has at most one such method; marking two is an error that names both. The method stays an
   ordinary, explicit one: the type is linear, and the method can be called where it is visible (`c->drop()` gives
   a value up on purpose, ignoring what `try_close` would report). The rules below call it the error-path
   destructor, whatever its name.
2. It acts where it is visible, like `@implicit`: everywhere for a `pub` one, inside the declaring module for a
   private one. Elsewhere error exits treat the type as linear (the error names the functions that consume it).
3. At an error exit, every live value (variables, parameters, temporaries of the expression) is destroyed in the
   usual order. A value of a linear type with a visible error-path destructor is given up by calling it. Tuples and
   optionals are given up part by part: `(Conn, u32)` gives up its `Conn`, a `?Conn` only if it holds one (a test of
   the tag, no runtime check). Any other linear value left at an error exit is a compile error, as before.
4. An error-path destructor with an empty body (`@implicit(on_error) pub u0 drop(Self self) {}`) gives up the fields
   of `self` in error mode: each field with a visible error-path destructor is given up by it, the others are
   destroyed as usual. In general, the fields left at the end of an error-path destructor's body may hold such
   values. That is how a wrapper (`TcpStream` around `net::Socket`) gets one in one line. Like a destructor's, the
   body of a method marked `@implicit(on_error)` destroys `self` field by field, so `abort` below can take its fields
   apart.
5. A destructor has no error set, so a failure inside it is handled there; a failed close on an error exit is
   discarded. The function fails with its own error anyway, and the descriptor is released either way.
6. Only exits that pass an error on run error-path destructors. A `catch` block that handles the error and goes on,
   returns a value or breaks out is an ordinary path, where the type is linear. Panics (`!!`, `oof::E!!`) run no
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
    @implicit(on_error) pub u0 abort(Self self) { conn, .. := self; conn.send("ROLLBACK") catch {}; conn->drop() }
}

u0 transfer(&mut Db db, u64 amount) !DbErr {
    tx := db.begin()!
    tx.debit(amount)!           // if this fails, `tx` is given up by `tx->abort()`
    tx->commit()!
}
```

The standard library's handles have error-path destructors: `File`, `Dir`, `DirHandle` (`std.fs`), the sockets of
`std.net` and `sal.net` and `Lookup`. They close the handle and ignore a failure. `Child` and `Promise` have none:
giving them up would have to wait for another process or thread.

An error-path destructor is a hidden call, though no runtime check: it does not appear in the text report. The
editor shows an inlay hint after every exit that gives something up with the calls it makes (`on error: f->drop(),
tx->abort()`; the hover lists the methods), `--report=json` lists the exits under `error_releases` (each entry with
the method, `"destructor": "Tx::abort"`, and the call, `"call": "tx->abort()"`), and `--report=waits|panics|allocs` attribute
what the destructor does to the exit.

## Aborting on errors

`call!!` panics if the call fails. On success it yields the call's value. The panic message names the error id and
the location of the `!!`. `!!` is how fallible functions are called where failure would be a bug, and how `main`,
which cannot have an error set, deals with errors it does not handle otherwise:

```oof
u8 main() {
    c := load_or_default("app.conf")!!
    run(&c)
    0
}
```

`!!` applies only to calls of fallible functions. [Optionals](types/optionals.md#inspecting-optionals) are unwrapped
with `?!` (*since 0.0.2*): if a function returns `?T` and can fail, `f()!!` handles the error and yields `?T`, and
`f()!!?!` also unwraps the optional.

### Plain and `try_` forms

*Since 0.0.9* (D218), the standard library gives an operation whose failure is rare two forms: the plain one has
no error set and panics with the error (it calls the `try_` form with `!!`), the `try_` form returns it. Reading
standard input, writing to the console, reading and writing a file that is open and closing a handle are such
operations: `f->close()` and `f->try_close()!`, `io::readln()` and `io::try_readln()`. Operations that often fail
(opening a file, working with paths, parsing, the network) have only the form with the error set. A handler
applied to the plain form is an error whose fix calls the `try_` form:

```oof
use std.fs::{ File, FsErr }

u0 save(File f) !FsErr {
    f->try_close()!             // `f->close()!` is an error: `close` cannot fail, it panics
}
```

## Error traces

*Preview (D227).* An error id says *what* failed, not *where*: two `oof::INVALID_OPERATOR` in a parser fail with the
same id. An *error trace* records where the error came from. In a build with error traces, every site where an error
leaves a function records itself in the trace of the running thread:

| Site | Recorded as | Effect on the trace |
|---|---|---|
| `oof::E` | `raised at` | starts a new trace |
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

In a `catch` block, `e.trace()` returns the trace of the caught error `e`, a `std.fmt::ErrorTrace`. It implements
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

1. A forward is located at its `!`, a raise at `oof`. `oof::E!!` panics with a new error and prints no trace.
2. A trace keeps 32 sites: the first one and the 31 latest; a longer one shows how many were left out in between
   (`... 12 more ...`).
3. Every thread has a trace of its own, so contexts do not mix their errors. A `catch` leaves the trace as it is, so
   that it can be rethrown with `oof e`; the next `oof::E` on the thread starts a new trace. If an error passes a
   site while the thread's trace belongs to another one (an error raised and handled meanwhile, e.g. by an
   error-path destructor), the trace restarts there and says that its start is unknown.
4. Recording an exit is a few stores into a fixed buffer of the thread, only on the error path: it allocates
   nothing, waits for nothing and cannot fail, so it is allowed in `@noalloc`, `@nowait` and `@nopanic` functions.
   Successful calls cost nothing.
5. `oofc` records error traces by default, and so does `poof` in its `dev` mode. `--no-error-traces` (and `poof`'s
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
| `oof::E!!` / `oof e!!` | `error Set::E` |
| `call!!` on a failed call | `unhandled error Set::E from call to f` (`f` is `a function pointer` for calls through function pointers) |
| `opt?!` on `none` | `unwrapped none` |
| integer overflow, division by zero, shift out of range | `integer overflow`, `division by zero`, `shift amount out of range` (see [Primitive types](types/primitive.md#integer-arithmetic)) |
| array or slice index out of range | `index i out of range for length n`, with the index and the length (*since 0.0.12, preview*: `runtime check B0001 in main failed: index 9 out of range for length 2`) |
| failed runtime memory-safety check | the kind of check (see [Runtime checks](hbc/runtime-checks.md)) |
| standard library functions | as documented for the function |

### `oof::E!!`

`oof::E!!` panics with error `E`. Unlike a throw:

1. `E` can be any error id visible in the current module, in any error set (qualified: `oof::MathErr::DIV_ZERO!!`).
   An unqualified name is looked up in the current function's error set. *Since 0.0.7 (D144)*, an unqualified name
   that the function's set does not contain (or in a function without an error set) need not be declared at all:
   `oof::THIS_SHOULD_NOT_HAPPEN!!` panics with that name, `panic: error THIS_SHOULD_NOT_HAPPEN`. The name only
   documents why the program stops; without `!!` an undeclared name stays a compile error.
2. It does not require an error set clause, and it does not make the function fallible.
3. Editors complete after `oof::` the ids of the function's error set; in a function without an error set, the ids of
   every error set visible there.

```oof
f32 hard_div(f32 a, f32 b) {
    if b == 0.0 { oof::MathErr::DIV_ZERO!! }
    a / b
}
```

## Where errors cannot occur

The following functions must not have an error set clause. A failure inside them must be handled there, or must
panic:

- `main`,
- the intrinsic functions `init`, `clone`, and `drop` (the compiler calls them implicitly, so there is no call
  site at which an error could be handled),
- functions in `extern` blocks,
- `@test` functions.

## Function pointers

The type of a pointer to a fallible function includes its error set: `fn u32 (u32, u32) !MathErr`. A function with
error set `S` converts to a function pointer type with error set `T` if `S ⊆ T` (also for enum and enum set types,
*since 0.0.9-preview*: `fn u32 (char) !ParseErr` converts to `fn u32 (char) !ParseErr | RangeErr`). A function without an error set
converts to any fallible pointer type with otherwise equal signature. Calls through a fallible function pointer must
be handled like direct calls. `!all` is the error set of a pointer that may refer to functions with arbitrary error
sets.

```oof
fn u32 (u32, u32) !MathErr op = div
u32 r = op(6, 3)!!
```

## Errors and traits

A required trait function may declare an error set. Implementations may declare a subset of it, including none
(see [Trait impls](items/traits.md#trait-impls)). Calls through the trait are checked against the error set
declared in the trait.

## Summary

| Construct | Meaning |
|---|---|
| `errset E ( A, B )` | declares error ids `E::A`, `E::B` |
| `errset U = E \| F` | union of error sets |
| `T f() !E { ... }` | `f` returns a `T` or fails with an id of `E` |
| `oof::A` | fail the current function with `A` |
| `oof e` | fail with the error held by `e` |
| `oof::E::A!!` | panic with `E::A` |
| `f() catch { v }` | on failure, evaluate the block instead |
| `f() catch e { ... }` | the same, with the error bound to `e` |
| `f()!` | on failure, fail the current function with the same error |
| `f()!!` | on failure, panic |
| `e.trace()`, `{e:trace}` | where the caught error `e` was raised and forwarded (preview) |
