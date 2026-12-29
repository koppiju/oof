# Error handling

Some operations can fail: a file does not exist, a text is not a number. In oof, a function says in its signature
that it can fail and with what, and every caller decides what happens then:

```oof
use std.io

@copy
enum MathErr(DivByZero, TooBig)

u32 div(u32 a, u32 b) !MathErr {         // returns a `u32` or fails with a `MathErr`
    if b == 0 { oof::DivByZero }         // fails
    a / b
}

u32 percent(u32 part, u32 whole) !MathErr {
    if part > 1000 { oof::TooBig }
    // `!`: if `div` fails, `percent` fails with the same error
    div(part * 100, whole)!
}

u8 main() {
    io::println(f"{percent(1, 4) catch 0}%")        // `catch 0`: on failure, use 0
    p := percent(1, 0) catch e {       // `catch e { .. }`: on failure, run the block
        io::println(f"failed: {e}")
        percent(1, 2)!!                         // `!!`: on failure, stop the program
    }
    io::println(f"{p}%")
    0
}
```

```text
25%
failed: DivByZero
50%
```

oof distinguishes two kinds of failure:

- An **error** is a failure that the caller is meant to handle, such as a missing file. It is an ordinary return
  value: returning an error costs as much as returning a value, and destroys the local variables in the same way.
- A **panic** is a failure after which the program cannot reasonably go on: a broken assumption, a failed runtime
  check, or an error that the program chose not to handle. A panic prints a message and ends the program at once (see
  [Panics](#panics)).

## Fallible functions

A function with an *error clause* `!E` after its parameters is *fallible*. `E` is its *error type*, most often an enum
whose variants are the possible errors. A call of the function either *succeeds* with a value of the return type or
*fails* with an error of type `E`.

`T f(..) !E` is the same signature as `Result[T, E] f(..)`; either may be written (see
[Results](types/results.md)).

The caller must say what happens on failure. Forgetting it is a compile error:

```oof,error
@copy
enum MathErr(DivByZero)

u32 div(u32 a, u32 b) !MathErr {
    if b == 0 { oof::DivByZero }
    a / b
}

u32 four_times_half(u32 x) !MathErr {
    a := div(x, 2) catch 0          // handle: use 0 on failure
    b := div(x, 2)!                 // forward the error to our caller
    c := div(x, 2)!!                // panic on failure
    u32 d = div(x, 2)               // error: the error is not handled
    a + b + c + d
}
```

```text
error: unhandled errors of `MathErr` from call to `div`
```

The outcome can also be stored and handled later: `r := div(x, y)` gives a [result](types/results.md#results-as-values).

A function may return an [optional](types/optionals.md) and also fail, as in `?Record find([]char key) !IoErr`. The
error is handled first and the optional then:

| Expression | On an error | On `none` |
|---|---|---|
| `find(k)! else return none` | forwards it | returns `none` |
| `find(k)! else default` | forwards it | uses `default` |
| `find(k)!!?!` | panics | panics |
| `find(k)?.name else default` | uses `default` | uses `default` |

The last form is [optional chaining](expr/operators.md#optional-chaining): directly after a call, `?.` turns the error
into `none`. The reason of the error is lost there; use `catch e { .. }` where it matters.

All this holds for every kind of call: of functions, methods, associated functions and
[function pointers](#function-pointers).

## Throwing errors

```ebnf
oof_expr  = "oof" "::" path [ "(" arguments ")" ] [ "!!" ]   (* path: a variant, `V` or `Enum::V` *)
          | "oof" expression [ "!!" ] ;
```

`oof::V` *throws* the error `V`: the function ends and fails with `V`. `oof e` throws the value of the expression `e`,
usually an error caught before.

```oof
@copy
enum ParseErr(Empty, BadDigit(usize at))

u32 parse([]char s) !ParseErr {
    if s.len == 0 { oof::Empty }
    mut v := 0u32
    for i in 0..s.len {
        c := s[i] as u8
        // a variant with a payload
        if c < '0' as u8 || c > '9' as u8 { oof::BadDigit(i) }
        v = v * 10 + (c - '0' as u8) as u32
    }
    v
}
```

1. `V` is looked up among the variants of the function's error type. If two enums of the type have a variant of that
   name, name the enum: `oof::IoErr::NotFound`.
2. A throw behaves like `return`: the local variables and parameters are destroyed, and the caller gets the error.
3. A function without an error clause cannot throw. `oof::V!!` panics instead (see [below](#oofv)).
4. A throw cannot leave the block of a [task](concurrency.md#spawning-threads).
5. `oof e` converts `e` to the error type, as a value is converted where that type is expected.

An `oof` expression can stand wherever a value is expected, because it never yields one (it is
[diverging](expr/index.md#diverging-expressions)): `u32 n = opt else oof::Missing`. Its operand extends as far to the
right as possible, like the operand of `return`.

## `catch`

```ebnf
catch_expr = operand "catch" ( identifier block | block | value ) ;   (* a binary operator, see Operators *)
```

`call catch v` has the value of the call if the call succeeds, and otherwise the value `v`. What follows `catch` is

- a value: `catch 0`, `catch default_port()`,
- an expression that leaves: `catch return 1`, `catch continue`, `catch oof::Missing`,
- a block: `catch { .. }`,
- a name and a block: `catch e { .. }`, which gives the error the name `e` in the block.

```oof
use std.io

@copy
enum MathErr(DivByZero)

u32 div(u32 a, u32 b) !MathErr {
    if b == 0 { oof::DivByZero }
    a / b
}

u0 print_shares([]u32 parts) {
    for p in parts {
        share := div(100, p) catch continue       // skips this part
        io::println(f"{share}")
    }
}

u32 share_or_zero(u32 part) {
    div(100, part) catch e {
        io::println(f"no share: {e}")
        0                                      // the value of the `catch` expression
    }
}

u8 main() {
    print_shares([50, 0, 20])
    io::println(f"{share_or_zero(0)}")
    0
}
```

```text
2
5
no share: DivByZero
0
```

1. The left operand is a call of a fallible function or another value that can hold an error, such as a stored
   [result](types/results.md) (any type that implements [`Fallible`](#fallible-and-fromerror)).
2. The type of the expression is found as for `if c { value } else { handler }` (see
   [Unifying branches](types/conversions.md#unifying-branches)): the handler must give a value that fits the call's
   value, or leave.
3. `catch` binds more loosely than all operators of arithmetic, comparison and logic. In `a + f() catch 0`, it applies
   to `a + f()`, which is an error; write `a + (f() catch 0)`. The value after `catch` takes tighter operators as well:
   `f() catch a + b` falls back to `a + b`. Only an `as` at the end converts the whole expression, and after a block
   the handler ends. See [Chains of `else` and `catch`](expr/operators.md#chains-of-else-and-catch).
4. `catch` handles the error only. If the call returns an optional, `f() catch v else w` handles both: `v` replaces an
   error, `w` replaces `none`. An `else` alone handles `none` only: `f() else w` does not handle the error of `f`.

**Several attempts.** In `a catch b catch c`, the second `catch` handles the errors of `b`. So the alternatives are
tried from left to right until one succeeds, and the last one may forward its error:

```oof
use std.io

@copy
enum ParseErr(NoMatch)

u32 parse_word([]char s) !ParseErr { if s == "ten" { 10 } else { oof::NoMatch } }
u32 parse_hex([]char s) !ParseErr { if s == "0xa" { 10 } else { oof::NoMatch } }
u32 parse_digit([]char s) !ParseErr { if s == "7" { 7 } else { oof::NoMatch } }

u32 parse_number([]char s) !ParseErr {
    parse_word(s) catch parse_hex(s) catch parse_digit(s)!
}

u8 main() {
    unknown := parse_number("?") catch 0
    io::println(f"{parse_number("ten")!!} {parse_number("7")!!} {unknown}")
    0
}
```

```text
10 7 0
```

### Binding the error

The name in `catch e { .. }` is an immutable variable that holds the error. It can be compared, matched, printed,
passed on, and thrown again with `oof e`:

```oof
use std.io

@copy
enum IoErr(NotFound, Denied)

[char] read_file([]char path) !IoErr {
    if path == "app.conf" { oof::NotFound }
    if path == "secret" { oof::Denied }
    "port = 80"
}

[char] read_or_empty([]char path) !IoErr {
    read_file(path) catch e {
        match e {
            NotFound => return "",       // no file: an empty text will do
            _        => oof e,           // every other error goes to the caller
        }
    }
}

u8 main() {
    io::println(f"{read_or_empty("app.conf")!!.len}")
    text := read_or_empty("secret") catch e {
        io::println(f"cannot read: {e}")
        return 0
    }
    text.len as u8
}
```

```text
0
cannot read: Denied
```

`catch` without a name (`catch 0`, `catch { .. }`) destroys the error after the value or block has been evaluated, like
the end of the block does in `catch e { .. }`. If the error type is
[linear](ownership/lifecycle.md#destructors), this is not allowed: bind the error and use it up.

### Printing errors

Enums without payloads and [enum sets](items/enums.md#enum-sets) can be printed without any preparation (they
implement [`Fmt`](../../stdlib-reference/book/fmt.html)). `{e}` writes the variant, `{e:#}` also the enum that declares
it:

```oof
use std.io

@copy
enum ParseErr(Empty, BadDigit)
@copy
enum RangeErr(TooBig)

u8 digit([]char s) !ParseErr | RangeErr {
    if s.len == 0 { oof::Empty }
    if s.len > 1 { oof::TooBig }
    if s[0] < '0' || s[0] > '9' { oof::BadDigit }
    s[0] as u8 - '0' as u8
}

u8 main() {
    digit("1000") catch e {
        io::println(f"failed: {e} ({e:#})")
        0
    }
}
```

```text
failed: TooBig (RangeErr::TooBig)
```

Such an error is padded like a text (`{e:>12}`), and `e.to_str()` gives its name as a `[char]`. Other error types are
printed by their own implementation of `Fmt`, if they have one.

### Matching errors

A caught error is matched like every other enum value (see [Pattern matching](expr/match.md)). All variants must be
covered, or the last arm is `_`:

```oof
@copy
enum IoErr(NotFound, Denied, BrokenPipe)

[]char describe(IoErr e) {
    match e {
        NotFound            => "no such file",
        Denied | BrokenPipe => "access failed",
    }
}
```

A variant may be written with its enum (`IoErr::Denied`). For an [enum set](items/enums.md#enum-sets) of several enums
this is necessary where a name is not unique.

## Forwarding errors

`call!` hands the error to the caller. If the call fails, the current function fails at once with the same error;
otherwise `call!` has the value of the call.

```oof,error
@copy
enum IoErr(NotFound)
@copy
enum ParseErr(Empty)

[char] read_file([]char path) !IoErr {
    if path == "" { oof::NotFound }
    "12"
}

u32 parse([]char s) !ParseErr {
    if s.len == 0 { oof::Empty }
    s.len as u32
}

u32 read_number([]char path) !IoErr | ParseErr {   // fails with either kind of error
    text := read_file(path)!
    parse(text)!
}

u32 broken([]char path) !ParseErr {
    text := read_file(path)!                    // error: an `IoErr` is no `ParseErr`
    parse(text)!
}
```

1. The error must fit the current function's error type: for enums, every variant that the call may fail with must
   belong to that type. For other types, see [Error types](#error-types).
2. The local variables are destroyed before the function ends, as with `return`, and so are the parts of the current
   expression that were already computed.
3. An error cannot be forwarded out of the block of a [task](concurrency.md#spawning-threads).

`!` stands directly after the call and binds as tightly as `.` and `()`. `f()!=x` is read as `f() != x`; to compare a
forwarded value, write `f()! == x`.

## Aborting on errors

`call!!` panics if the call fails, with a message that names the error, the called function and the place. Use it where
a failure would be a bug, and in `main`, which cannot fail:

```oof,panic
@copy
enum MathErr(DivByZero)

u32 div(u32 a, u32 b) !MathErr {
    if b == 0 { oof::DivByZero }
    a / b
}

u8 main() {
    div(1, 0)!! as u8
}
```

```text
panic: unhandled error MathErr::DivByZero from call to div
```

`!!` handles errors. An [optional](types/optionals.md#inspecting-optionals) is opened with `?!`, so for a call that can
do both, `f()!!?!` gives the value or panics.

To stop the program with a message of your own, throw a text and panic at once: `oof "message"!!`.

```oof,panic
use std.process

u8 main() {
    args := process::args()
    if args.len < 2 { oof "usage: tool FILE"!! }
    0
}
```

```text
panic: error of type `[]char`: usage: tool FILE
```

This is for places that a run of the program can reach. For a place that no run should reach, write
[`unreachable("reason")`](expr/control-flow.md#unreachable): the compiler tries to prove it.

### Plain and `try_` forms

Some operations of the standard library fail so rarely that handling the error each time would only be a burden:
closing a file, writing to the console. They exist in two forms. The plain one panics on failure, the one whose name
starts with `try_` can fail: `f->close()` and `f->try_close()!`, `io::readln()` and `io::try_readln()`.

Operations that often fail — opening a file, parsing, network connections — exist only in the form that can fail.

```oof
use std.fs::{ File, FsErr }

u0 finish(File f) !FsErr {
    f->try_close()!             // `f->close()` would panic on an error
}
```

## Error types

An error type is most often an enum without payloads, but almost any type will do: a text for a message, a struct with
details, an enum whose variants carry payloads.

```oof
use std.io

u0 check(u32 n) ![char] {
    if n > 9 { oof f"{n} is too big".to_str() }
    if n == 0 { oof "zero" }                       // converted to `[char]`
}

u8 main() {
    check(12) catch e { io::println(f"failed: {e}") }
    check(0) catch e { io::println(f"failed: {e}") }
    0
}
```

```text
failed: 12 is too big
failed: zero
```

Not allowed as error types are `u0`, `never` and types that contain links or slices, because an error outlives the
function that throws it. A type parameter is allowed: `u32 retry[E](fn u32 () !E f) !E`.

An error is stored in the same place as the value of a success. A large error type therefore makes every result of the
function large. Keep errors small, and put details behind an owner.

**Converting errors.** Enums are compared as sets of variants: a function may forward the errors of any enum or
[enum set](items/enums.md#enum-sets) whose variants all belong to its own error type. For other types, `!` and `oof e`
convert the error with an [implicit constructor](types/conversions.md#implicit-constructors) of the error type. An enum
with one variant for each kind of error keeps the original errors intact:

```oof
use std.io

@copy
pub enum FsErr(NotFound, Denied)
@copy
pub enum ParseErr(BadLine)

@copy
pub enum AppErr(Fs(FsErr e), Parse(ParseErr e))

impl AppErr {
    @implicit pub Self init(FsErr e) { Self::Fs(e) }
    @implicit pub Self init(ParseErr e) { Self::Parse(e) }
}

[char] read_text([]char path) !FsErr {
    if path == "missing" { oof::NotFound }
    if path == "secret" { oof::Denied }
    "?"
}

u32 parse_config([]char text) !ParseErr {
    if text == "?" { oof::BadLine }
    1
}

u32 load([]char path) !AppErr {
    text := read_text(path)!           // `FsErr` becomes `AppErr::Fs`
    parse_config(text)!                // `ParseErr` becomes `AppErr::Parse`
}

u8 main() {
    for path in ["missing", "secret", "app.conf"] {
        discard load(path) catch e {
            match e {
                AppErr::Fs(FsErr::NotFound) => io::println("using the defaults"),
                AppErr::Fs(f)    => io::println(f"cannot read the configuration: {f}"),
                AppErr::Parse(p) => io::println(f"bad configuration: {p}"),
            }
            0
        }
    }
    0
}
```

```text
using the defaults
cannot read the configuration: Denied
bad configuration: BadLine
```

## Error unions

An error clause may list several types with `|`. The function then fails with a value of one of them:

```oof
use std.io

@copy
enum ParseErr(Empty, BadDigit)

u32 parse([]char s) !ParseErr {
    if s.len == 0 { oof::Empty }
    if s == "x" { oof::BadDigit }
    7
}

u32 load(u32 n, []char s) ![char] | u32 | ParseErr {
    if n == 1 { oof "one" }                 // fails with a text
    if n == 2 { oof 42 }                    // fails with a number
    parse(s)!                               // may fail with a `ParseErr`
}

u0 show(u32 n, []char s) {
    v := load(n, s) catch e {
        match e {
            [char] msg      => io::println(f"text: {msg}"),
            u32 code        => io::println(f"code {code}"),
            ParseErr::Empty => io::println("empty input"),
            ParseErr p      => io::println(f"parse error {p}"),
        }
        return
    }
    io::println(f"{v}")
}

u8 main() {
    show(1, "")
    show(2, "")
    show(3, "x")
    show(3, "seven")
    0
}
```

```text
text: one
code 42
parse error BadDigit
7
```

1. The types are the *members* of the union. Their order and repetitions do not matter. An [`ext` type](items/ext.md) and
   the type it is made from are two members. A union of enums only is an
   [enum set](items/enums.md#enum-sets).
2. `oof v` picks the member with the type of `v`, or the only member that `v` converts to. If it could be several
   (`oof 5` for `!u32 | i64`), this is an error; write `oof 5u32`.
3. `call!` forwards an error if its type is a member. A union or enum set can be forwarded if all its members belong to
   the function's union.
4. In a `match`, the pattern `T name` matches the member `T` (`T _` without a name, `T mut name` to change the
   variable). Variants of the member enums are matched as usual, except those of a
   [`@linear` enum](items/enums.md#copied-moved-or-linear): take its value whole, `T name`, and use it up. The arms must
   cover all members, or end with `_`.
5. `{e}` prints the member that the union holds, if all members can be printed.
6. A type parameter cannot stand next to other members: in `!T | u32`, `T` could be `u32`. Wrap it in a struct of its
   own.
7. A union of types other than enums can only be an error type: after `!` or in `Result[T, A | B]`.

## Inferred error sets

With a bare `!`, the compiler finds the error type itself. It is the union of all errors that the body throws and
forwards:

```oof
@copy
enum ParseErr(Empty)

u32 parse([]char s) !ParseErr {
    if s.len == 0 { oof::Empty }
    7
}

u32 load(u32 n, []char s) ! {               // fails with `[char] | u32 | ParseErr`
    if n == 1 { oof "one" }
    if n == 2 { oof 42u32 }
    parse(s)!
}
```

1. Callers handle and match the inferred type like a written one. Editors show it when you hover over the function.
2. Functions that call each other are treated together, so recursion works.
3. In such a function, a thrown variant needs its enum: `oof::ParseErr::Empty`. A literal text is thrown as `[char]`.
4. A bare `!` needs a body to look at. Function types, functions without a body and functions of traits and their
   implementations must name their error type, and so must `Result[T, E]`.
5. If the body cannot fail, the compiler warns that the `!` is unnecessary.
6. A `pub` function of a library gets a warning (`inferred_error_set`), because its signature would change with its
   body. Write the type there, or silence the warning with `@allow(inferred_error_set)`.

## `Fallible` and `FromError`

Two traits, known in every module, connect types of your own to error handling:

```oof,item
pub trait Fallible[T, E] { Result[T, E] into_result(Self self) }
pub trait FromError[E] { Self from_error(E error) }
```

**`Fallible`** makes a type work with `catch`, `!` and `!!`, which call `into_result` and handle its outcome. `Result`
implements it.

**`FromError`** lets a function that cannot fail use `!` anyway: if its return type `R` implements `FromError[E]`,
`x!` returns `R::from_error(e)` on an error `e`:

```oof
use std.io

@copy
enum FsErr(NotFound)

struct Response(u32 status, [char] text)

impl FromError[FsErr] for Response {
    Self from_error(FsErr error) { Response(404, error.to_str()) }
}

[char] read_text([]char path) !FsErr {
    if path == "missing" { oof::NotFound }
    "hello"
}

Response serve([]char path) {
    text := read_text(path)!         // on an error: `return Response::from_error(e)`
    Response(200, text)
}

u8 main() {
    for path in ["index", "missing"] {
        r := serve(path)
        io::println(f"{r.status} {r.text}")
    }
    0
}
```

```text
200 hello
404 NotFound
```

A type may implement `FromError` for several error types. `x!` takes the implementation for exactly the error type of
`x`; if there is none, the one for an enum set that contains it; if there is none either, one that the error converts
to with an implicit constructor. If two implementations are equally good, this is an error.

## Error-path destructors

A value of a [linear type](ownership/lifecycle.md#destructors), such as a database transaction, must be used up on
every path. But when `f()!` fails, the function ends in the middle. Without further help, every `!` would be an error
as long as such a value is alive.

So the author of a linear type can mark one method that gives the value up when an error leaves the function:
`@implicit(on_error)`. Here, a transaction must be committed; if something fails before, it is rolled back:

```oof
use std.io

@copy
enum DbErr(Full)

@linear
pub struct Tx([char] name)

impl Tx {
    pub u0 commit(Self tx) {
        name := tx.name
        io::println(f"commit {name}")
    }

    /// Runs when an error leaves a function that still holds the transaction.
    @implicit(on_error) pub u0 abort(Self tx) { io::println(f"roll back {tx.name}") }
}

u0 write(&Tx tx, u32 amount) !DbErr {
    if amount > 100 { oof::Full }
    io::println(f"write {amount} in {tx.name}")
}

u0 transfer([char] name, u32 amount) !DbErr {
    tx := Tx(name)
    write(&tx, amount)!    // if this fails, `tx->abort()` runs
    tx->commit()           // without an error, the transaction must still be used up
}

u8 main() {
    transfer("a", 50)!!
    transfer("b", 500) catch e { io::println(f"failed: {e}") }
    0
}
```

```text
write 50 in a
commit a
roll back b
failed: Full
```

1. The method consumes the value and returns nothing: `u0 name(Self self)`, without an error clause. A type has at
   most one. It may have any name; only `drop`, the destructor of a linear type, can never be `pub`. The method can
   also be called like any other, `tx->abort()`.
2. It runs only where it is visible: a private one works in its own module only.
3. It runs on the failure of `f()!` and on `oof::V` and `oof e`. If a `catch` handles the error and the function goes
   on, the type is linear as usual. A panic runs nothing.
4. The values are given up in the order in which a `return` would destroy them. In a tuple or an optional, the parts
   are given up. A linear value without a visible method of this kind is a compile error.
5. After the body, the fields that it has not moved out are destroyed. Fields that have such a method themselves are
   given up by it. So a type that only wraps a connection needs just an empty body:
   `@implicit(on_error) pub u0 give_up(Self self) {}`.
6. Limits: a growable array of such values must be empty when an error leaves the function, and a struct of your own
   that contains such a value needs a method of its own.

The files and sockets of the standard library are not linear: they are closed where they are destroyed, on error paths
too. `BufWriter` has an error-path destructor, which drops the text not yet written. `Child` and `Future` have none,
because giving them up would mean to wait.

These calls are not visible in the source. Editors show them as a hint behind the `!`, and `--report=json` lists them.

## Error traces

An error says *what* failed, but not *where*. An *error trace* records the place where an error was thrown and all
places it was forwarded from. A panic prints it:

```oof,panic
@copy
enum MathErr(DivByZero)

u32 div(u32 a, u32 b) !MathErr {
    if b == 0 { oof::DivByZero }
    a / b
}

u32 ratio(u32 a) !MathErr { div(a, 0)! }

u8 main() {
    ratio(1)!! as u8
}
```

```text
panic: unhandled error MathErr::DivByZero from call to ratio
  error trace (oldest first):
```

Below the last line follow the places:

```console
    raised at main.oof:5:20 in div
    forwarded at main.oof:9:38 in ratio
```

In a `catch` block, `{e:trace}` in an f-string writes the trace of the error `e`, one place per line. `e.trace()` gives
it as a value (of type `std.fmt::ErrorTrace`), which can be kept and printed later:

```oof
use std.io

@copy
enum LexErr(BadChar)

u8 digit(char c) !LexErr {
    if c < '0' || c > '9' { oof::BadChar }
    c as u8 - '0' as u8
}

u8 main() {
    digit('x') catch e {
        io::println(f"cannot read the number: {e}\n{e:trace}")
        0
    }
}
```

The program prints:

```console
cannot read the number: BadChar
raised at main.oof:7:29 in digit
```

1. `oof::V` starts a new trace. `f()!` adds a place, and so does `oof e` for a caught error.
2. Each thread keeps one trace, of the latest error. If another error was thrown since `e` was caught, `{e:trace}` says
   that the trace has been replaced. Print or copy it first.
3. A trace holds 32 places: the first one and the 31 latest. In between, it says how many were left out.
4. Recording takes a few memory writes when an error leaves a function, and nothing when a call succeeds. It never
   allocates, waits or fails, so it is allowed in functions with [capabilities](items/capabilities.md).
5. `oofc` records traces unless told otherwise with `--no-error-traces`; `poof` records them in its `dev` mode only.
   Without them, no code is generated for traces.

## Panics

A *panic* stops the program. It prints `panic:`, the reason and the place in the source to the standard error stream,
then ends the process (on POSIX systems with the signal `SIGABRT`).

A panic cannot be caught. No destructors run, and output that is still in a buffer may be lost.

| Cause | Reason in the message |
|---|---|
| `oof::V!!`, `oof e!!` | `error Enum::V`, or the value of the error if it can be printed |
| `call!!` on a failed call | `unhandled error Enum::V from call to f` |
| `opt?!` on `none` | `unwrapped none` |
| integer overflow, division by zero, a shift by too many bits | `integer overflow`, `division by zero`, `shift amount out of range` (see [Integer arithmetic](types/primitive.md#integer-arithmetic)) |
| an index out of range | `runtime check B0001 in main failed: index 9 out of range for length 2` |
| another failed [runtime check](hbc/runtime-checks.md) | `runtime check`, its name in the [instrumentation report](hbc/report.md) and what was wrong |
| an [`unreachable`](expr/control-flow.md#unreachable) that is reached | `runtime check N0001 in f failed: reached unreachable code: <reason>` |
| functions of the standard library | see their documentation |

### `oof::V!!`

`oof::V!!` panics with the name `V`. It is no error of the function, so it needs no error clause. `V` can be a variant
of any enum without payloads that is visible (`oof::MathErr::DivByZero!!`), or a name that is declared nowhere and only
says why the program stops:

```oof,panic
f32 inverse(f32 x) {
    if x == 0.0 { oof::ZERO_HAS_NO_INVERSE!! }
    1.0 / x
}

u8 main() {
    inverse(0.0) as u8
}
```

```text
panic: error ZERO_HAS_NO_INVERSE
```

## Where errors cannot occur

These functions cannot have an error clause, because nobody could handle the error. A failure in them is handled inside
or panics:

- `main`,
- `clone` and `drop`, which the compiler calls by itself,
- functions in `extern` blocks,
- `@test` functions.

## Function pointers

The error type is part of a function's type: `fn u32 (u32, u32) !MathErr`. A call through such a pointer must handle
the error like a direct call. A function converts to a function type with more errors:

```oof
@copy
enum MathErr(DivByZero)
@copy
enum RangeErr(TooBig)

u32 div(u32 a, u32 b) !MathErr {
    if b == 0 { oof::DivByZero }
    a / b
}

u8 main() {
    fn u32 (u32, u32) !MathErr | RangeErr op = div
    if op(6, 3)!! == 2 { 0 } else { 1 }
}
```

The errors may carry values, too. A set with such an error is stored in another form, so the compiler then puts a small
function in between, which calls the original one and converts its error. This needs the name of a function or a
lambda. A function pointer, e.g. a parameter, does not say which function to call, so it does not convert to such a type:

```oof,error
enum MathErr(DivByZero)
enum ParseErr(BadChar([char] text), Empty)

u32 half(u32 n) !MathErr { n / 2 }

u32 run(fn u32 (u32) !MathErr | ParseErr f) { f(4) catch 0 }

u32 run_other(fn u32 (u32) !MathErr f) {
    run(f)                  // error: `f` may be any function
}

u8 main() {
    run(half) as u8         // fine: `half` is known
}
```

Declare the parameter with the larger error type, or pass a lambda that calls it: `run(x => f(x)!)`. If no error of the
larger set carries a value, function pointers convert like functions.

A function without an error clause does not convert to a fallible function type. Pass a lambda that calls it:

```oof
enum ParseErr(Empty)

u32 next(u32 x) { x + 1 }

u32 apply(fn u32 (u32) !ParseErr f, u32 x) { f(x) catch 0 }

u8 main() {
    apply(x => next(x), 4) as u8 - 5        // `apply(next, 4)` is an error
}
```

## Errors and traits

A function of a trait may have an error type. Implementations may have fewer errors, or none (see
[Trait impls](items/traits.md#trait-impls)). Calls through the trait must handle the errors that the trait names.

## Summary

| Construct | Meaning |
|---|---|
| `T f() !E { .. }` | `f` returns a `T` or fails with an error of type `E` |
| `T f() ![char] \| u32 \| E` | `f` fails with a value of one of these types |
| `T f() ! { .. }` | the compiler finds the error type of `f` |
| `enum U = E \| F` | an enum with the variants of `E` and `F` |
| `oof::A`, `oof::A(x)` | fail with the variant `A` (with a payload) |
| `oof e` | fail with the error `e` |
| `f() catch v` | on failure, use `v` |
| `f() catch { .. }`, `f() catch e { .. }` | on failure, run the block; `e` is the error |
| `f()!` | on failure, fail with the same error |
| `f()!!` | on failure, panic |
| `oof::A!!`, `oof "text"!!` | panic |
| `{e:trace}`, `e.trace()` | where the caught error `e` came from |
