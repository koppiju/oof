# Pattern matching

`match` looks at a value and runs the branch that fits. It is the main way to work with [enums](../items/enums.md) and
[optionals](../types/optionals.md), because it can take a value apart at the same time:

```oof
use std.io

@copy
enum Shape(Circle(f32 radius), Rect(f32 w, f32 h), Empty)

f32 area(Shape s) {
    match s {
        Circle(r)  => 3.0 * r * r,         // `r` is the radius
        Rect(w, h) => w * h,
        Empty      => 0.0,
    }
}

u8 main() {
    io::println(f"{area(Shape::Rect(2.0, 3.0))} {area(Shape::Circle(1.0))}")
    0
}
```

```text
6 3
```

If a variant is forgotten, the program does not compile.

## `match`

```ebnf
match_expr = "match" expression "{" { match_arm } "}" ;
match_arm  = pattern [ "if" expression ] "=>" ( expression "," | block_like [ "," ] ) ;
```

The branches are called *arms*. They are tried from top to bottom, and the first one whose pattern fits runs. An arm
ends with a comma, except after a block and at the end.

The value of the arm is the value of the `match`. The types of the arms are brought together as those of the branches of
an [`if`](control-flow.md#if-as-an-expression).

## Patterns

```ebnf
pattern      = alternative { "|" alternative } ;
alternative  = "_"
             | [ "mut" ] identifier                           (* a variable *)
             | literal_pat [ ( ".." | "..=" ) literal_pat ]   (* a constant or a range *)
             | string_literal
             | "none"
             | "some" "(" pattern ")"
             | path [ "(" [ pattern { "," pattern } [ "," ] ] ")" ]     (* a variant *)
             | "(" pattern "," pattern { "," pattern } [ "," ] ")"      (* a tuple *)
             | type ( [ "mut" ] identifier | "_" )            (* a member of an error union *)
             | "(" pattern ")" ;
literal_pat  = [ "-" ] int_literal | char_literal | "true" | "false" ;
```

| Pattern | Fits |
|---|---|
| `_` | every value |
| `x`, `mut x` | every value, and gives it the name `x` |
| `5`, `-1`, `'a'`, `true` | this value |
| `1..10`, `'a'..='z'` | a value in this range |
| `"GET"` | this text ([below](#string-patterns)) |
| `none`, `some(p)` | the empty optional; an optional whose content fits `p` |
| `V`, `E::V` | the variant `V` of the enum `E` |
| `V(p1, p2)`, `E::V(p1, p2)` | the variant `V`, if its payload fits `p1` and `p2` |
| `(p1, p2)` | a [tuple](../types/tuples.md) whose elements fit |
| `p1 \| p2` | what fits `p1` or `p2` |
| `u32 n` | the member `u32` of an [error union](../errors.md#error-unions) |

Patterns can be nested: `some(Circle(r))`.

- **Names of variants.** A single name that is a variant of the matched enum means that variant; every other name is a
  new variable. So a misspelled variant is a variable that fits everything. The compiler then warns that this
  variable is never used, or that the arms below can never run.
- A pattern for a variant or a tuple must name every part; write `_` for the ones that do not matter.
- The alternatives of `|` cannot contain variables.
- Constants cannot be used in patterns. Compare them in a [guard](#guards).
- Links and owners need no special pattern: matching a `&Shape` or a `*Shape` looks at the shape behind it.

### String patterns

A text pattern fits a slice `[]char` with exactly this text. To match a growable array, match a slice of it:

```oof
use std.io

u8 status([]char method) {
    match method {
        "GET" | "HEAD" => 0,
        "POST"         => 1,
        _              => 2,      // there are endlessly many texts, so `_` is needed
    }
}

u8 main() {
    [char] line = "POST"
    io::println(f"{status(line[..])}")
    0
}
```

```text
1
```

In an `if`, a text is compared with `==` instead of a pattern.

## Guards

An arm can have an additional condition, a *guard*. If it is false, the next arm is tried:

```oof
[]char kind(i32 n) {
    match n {
        0               => "zero",
        x if x % 2 == 0 => "even",
        _               => "odd",
    }
}
```

The guard can read the variables of the pattern, but not change or move them.

A guard may not assign to the matched value or move something out of it: that is a compile error. But it can call a
function that changes the value, through a link or a global variable. Then these rules hold:

- A variable of a copy type is copied before the guard. The guard and the arm use this copy, whatever the guard changes.
  If the variable is a link, the copy is one more link to the object during the guard. So a guard that destroys this
  object stops the program with a panic, like any code that destroys an object that is still linked to.
- If the arm moves something out of the value or has a link to a part of it, the program tests the pattern again after
  the guard, before the arm runs. If the pattern does not match any more, the program stops with a panic. If the guard
  has filled an optional again, the arm gets the new value. An enum must keep its value during such a guard: storing
  another one stops the program with a panic, also if it has the same variant.
- If the guard is false, the next arm tests the value as it is now. If no arm is left that matches, the program stops
  with a panic.
- The guard may link to a variable of a move type, for example with `&v`, by calling a method on it, or with a `for`
  loop over it. Then no other value may be stored there until the end of that part of the guard (up to the next `&&`
  or `||`), as in an arm that [matches a link](#matching-a-link): a function that empties the optional or fills it
  again during that time stops the program with a panic. The guard may write what lies beside the value: in
  `match p.item { some(item) if fits(p, &item) => ..`, the function may change `p.tries`. Storing the link somewhere to
  use it after the guard is a compile error.

```oof,panic
use std.io

struct Slot(?*u32 value)

u1 clear(&mut Slot s) {
    s.value = none
    true
}

?*u32 take(&mut Slot s) {
    match s.value {
        some(v) if clear(s) => some(v),     // panics: `clear` has emptied the slot
        _                   => none,
    }
}

u8 main() {
    mut s := Slot(some(new 1))
    v := take(&mut s)
    io::println(f"{v == none}")
    0
}
```

The compiler leaves the second test out if it can show that the guard does not change the value. A guard may change
other fields of the same struct, other variables and other lists, or call functions that do. Otherwise the test is
reported as a runtime check. To get rid of the check, take the value out first and match on the variable that holds it:
`value := replace(&mut s.value, none)`.

## Exhaustiveness

The arms must cover every possible value. Arms with a guard do not count, because the guard may be false.

```oof,error
u32 letter(char c) {
    match c {                     // error: other characters are not covered
        'a'..='z' => 1,
        'A'..='Z' => 2,
    }
}
```

The error names a value that is missing, such as `` `Rect(_, _)` not covered ``. An arm that can never run, because the
arms above it cover everything, gets a warning.

If a test before the `match` rules out the other values, write [`unreachable`](control-flow.md#unreachable) for them. The
compiler proves it and generates no code for the arm:

```oof,static
i32 sign_of(char c) {
    if c != '+' && c != '-' { return 0 }
    match c { '+' => 1, '-' => -1, _ => unreachable("only + and - can occur here") }
}
```

## Bindings

What does a variable in a pattern get: a copy, the value itself, or a link? This depends on what is matched.

| Matched | Part of a copy type | Part of a move type |
|---|---|---|
| a value: `match e` | is copied | moves into the variable |
| a link: `match &e`, `match &mut e`, or a variable that is a link | is copied | stays where it is; the variable is a name for it |

So **match a link to look at a value, and match the value to take it apart.**

```oof
use std.io

enum Message(Text([char] text), Quit)

u0 show(&Message m) {
    match m {
        // `t` is the text inside the message
        Text(t) => io::println(f"{t.len} letters"),
        Quit    => io::println("quit"),
    }
}

u0 shout(&mut Message m) {
    if Text(t) = m { t.push('!') }                       // changes the message
}

[char] take(Message m) {
    match m {
        Text(t) => t,                            // moves the text out of the message
        Quit    => "",
    }
}

u8 main() {
    mut m := Message::Text("hello")
    show(&m)
    shout(&mut m)
    io::println(take(m))
    0
}
```

```text
5 letters
hello!
```

### Matching a link

A variable for a part of a move type is not a link variable but a name for the part itself. While the arm runs, the
value must keep its variant, otherwise the name would stand for nothing. So the arm holds the value like a
[`lock` block](../hbc/links-views.md#held-views): with a `&` link, nobody may write the value, and with a `&mut` link,
nobody else may use it. An access that breaks this is a compile error, or a runtime check (`A`) where the compiler cannot
tell.

A value behind a link can also be matched without `&` or `&mut`: `if some(x) = a.slot`, where `a` is a `&mut` link. Then
the arm decides. If it only reads `x`, the match works like one with `&`; if it writes `x`, passes `&mut x`, or calls a
`mut.` method on it, like one with `&mut`.

Moving the value out counts as a write, since it leaves the value moved out (an optional `none`): inside
`if some(q) = &o`, `eat(o)`, `if some(v) = o`, `o else d`, `o?!`, `x := o?!.name` and a closure that moves `o` are
judged like `o = none`.

If the part is an owner, the variable is an ordinary link to the object it owns: matching a `&?*Node` with `some(n)`
gives a `&Node`.

### Matching a value

- Taking the content out of an **optional** leaves `none` in it, also if the pattern takes only a part of it, as in
  `some((a, _))`. The parts without a variable are then destroyed when the arm ends. The optional can be used further.
- Taking the parts out of an **enum** uses it up. Parts without a variable are destroyed at once. If only parts of copy
  types are taken, the enum stays as it is.
- When an enum is taken apart, its [destructor](../ownership/lifecycle.md#destructors) does not run. If it has one that
  is written by hand, or is [linear](../items/structs.md#linear-structs), it can therefore only be taken apart in the
  module that declares it. For a linear enum, each arm that names a single variant uses the value up, also a variant
  without payload.
- An optional behind a `&mut` link can be emptied in the same way. Nothing can be moved out of an enum behind a link.

```oof
use std.io

struct Node(u32 value)
struct List(?*Node head)

u8 main() {
    list := List(some(new Node(7)))
    // `n` is a `&Node`
    if some(n) = &list.head { io::println(f"look at {n.value}") }
    // `n` owns the node now
    if some(n) = list.head { io::println(f"take {n.value}") }
    if none = &list.head { io::println("the list is empty") }
    0
}
```

```text
look at 7
take 7
the list is empty
```

### Changing a matched value

To change a value where it is, match a `&mut` link to it. A part of a move type can then be changed directly. A part
of a copy type would be copied; write `mut` before its name to change the original:

```oof
use std.io

struct Slot(u32 count, [char] name)
enum Json(Num(i64 n), Str([char] s))

struct Table([?Slot; 8] slots)
impl Table {
    u0 mut.bump(usize i: i < 8) {
        if some(slot) = &mut this.slots[i] { slot.count += 1 }    // changes the slot
    }
}

u0 double(&mut Json j) {
    if Num(mut n) = j { n = n * 2 }                     // changes the number in `*j`
}

u8 main() {
    mut j := Json::Num(21)
    double(&mut j)
    if Num(n) = &j { io::println(f"{n}") }
    mut t := Table([some(Slot(1, "a")), none, none, none, none, none, none, none])
    t.bump(0)
    if some(slot) = &t.slots[0] { io::println(f"{slot.count}") }
    0
}
```

```text
42
2
```

Without a `&mut` link, `mut n` is a copy that the arm may change for itself. A common mistake is to match the value and
change what was taken out: `if some(mut slot) = this.slots[i] { slot.count += 1 }` changes a copy, or, if the slot has a
move type, empties the array element, and loses the change. The compiler warns about it.

A copied part stays as it was when the pattern matched, also if the arm changes the original in another way:

```oof
use std.io

enum State(Running(u32 steps), Idle)

struct Machine(State state)
impl Machine {
    u0 mut.step() {
        if Running(mut n) = &mut this.state { n += 1 }
    }

    u0 mut.run() {
        match &this.state {
            Running(n) => {
                this.step()
                io::println(f"{n}")                         // the old number: `n` is a copy
                if Running(now) = &this.state { io::println(f"{now}") }
            }
            Idle => {}
        }
    }
}

u8 main() {
    mut m := Machine(State::Running(1))
    m.run()
    0
}
```

```text
1
2
```

### Links into a payload beyond the arm

A link into a matched value may live longer than the arm. This makes it possible to write functions that search and
return a link:

```oof
use std.io

struct Member([char] key, Json value)
enum Json(Num(i64 n), Obj([Member] members))

?&mut Json get(&mut Json j, []char key) {
    if Obj(members) = &mut *j {
        for m in &mut members {
            if m.key[..] == key { return some(&mut m.value) }
        }
    }
    none
}

u8 main() {
    mut doc := Json::Obj(new [Member("a", Json::Num(1))])
    if some(v) = get(&mut doc, "a") { *v = Json::Num(2) }
    if some(v) = get(&mut doc, "a") { if Num(n) = &*v { io::println(f"{n}") } }
    0
}
```

```text
2
```

What the compiler watches then depends on where the link points:

- A link that leaves the payload through an owner or a growable array (`&mut members[i]`, `&mut *b` for a payload
  `*Node b`) points into storage the payload *owns*. Changing the variant destroys that storage like any other
  owned storage, so the usual [lifetime rules](../hbc/lifetime.md) apply: a link variable used after such a write is
  a compile error, a stored link a lifetime check `L`.
- A link into the *inline* payload (`&mut members`, `&mut e` for `some(e) = &mut slot`, `&o?!.x`) depends on the
  variant itself: a value of another variant stored at the same place would be read through it. The compiler judges
  the writes made while such a link may still be used by their *types*: a write that may change the variant of a value
  of the enum's type (writing it, moving out of it, destroying it, or a value that holds it inline) is an error, also
  when a function called meanwhile makes it. Only two writes are known to change another value:
  - a write of a local variable that no link was ever taken of (`a` is linked, `b = none` is fine if `&b` never
    appears);
  - the start of a task that is given no value that may hold the enum.

  Every other write of the type is rejected, even where it changes another value: another field of the same
  variable or another element of the same array (`k := &s.a?!` and then `s.b = none`), a value reached through a
  parameter (`*p = none` while `k` links into a local), a variable that was linked earlier (`show(&b?!)` before),
  and a call given a link to such a value (`reset(&mut b)`). Use the link up before the write, or write afterwards.
  Writing the payload through the link is fine, since that does not change the variant.

A function that returns such a link passes the rule on to its callers. The link may be kept only in variables of
the function that holds it, and not beyond a `lock` block on a shared-mutable value it points into. No runtime
check is involved. Here `o` is set to `none` while `p` still links into
its payload:

```oof,error
use std.io

struct Player([char] name, i32 score)

?&mut Player first(&mut ?Player o) {
    if some(p) = &mut *o { return some(&mut p) }
    none
}

u8 main() {
    mut ?Player o = some(Player("Ada", 1))
    p := first(&mut o)?!
    p.score = 5         // through the link: fine
    o = none            // error: `p` links into the payload of `o` and is used below
    io::println(f"{p.score}")
    0
}
```

A link variable ends at its last use, so the program is accepted once `p` is used up before the assignment:

```oof
use std.io

struct Player([char] name, i32 score)

?&mut Player first(&mut ?Player o) {
    if some(p) = &mut *o { return some(&mut p) }
    none
}

u8 main() {
    mut ?Player o = some(Player("Ada", 1))
    p := first(&mut o)?!
    p.score = 5
    io::println(f"{p.score}")
    o = none            // `p` is no longer used
    0
}
```

```text
5
```

Matching errors is described in [Error handling](../errors.md#matching-errors), and matching `Ok` and `Err` in
[Results](../types/results.md).
