# Pattern matching

## `match`

```text
match_expr = "match" expression "{" { match_arm } "}" ;
match_arm  = pattern [ "if" expression ] "=>" ( expression "," | block_like [ "," ] ) ;
```

The last arm's `,` may be omitted. A `match` evaluates its *scrutinee* once and then tests the arms from top to
bottom. The first arm whose pattern matches and whose guard (if any) evaluates to `true` is selected; its bindings
are established and its expression is evaluated. The value of that expression is the value of the `match`.

The typing rules are those of `if`/`else`: the non-diverging arms are converted to the expected type, or, without
one, to the type of the first arm to which all others convert (see
[Unifying branches](../types/conversions.md#unifying-branches)); the `match` is diverging if all arms are.

```oof
@copy
enum Shape(Circle(f32), Rect(f32, f32), Empty)

f32 area(&Shape s) {
    match *s {
        Shape::Circle(r)  => 3.14159 * r * r,
        Shape::Rect(w, h) => w * h,
        Shape::Empty      => 0.0,
    }
}
```

Variants of the matched enum can also be named without their enum (*since 0.0.6*):

```oof
enum Option[T](Some(T v), None)

u32 or_zero(Option[u32] o) {
    match o {
        Some(v) => v,
        None    => 0,      // the variant `Option::None`, not a new variable
    }
}
```

## Patterns

```text
pattern      = alternative { "|" alternative } ;
alternative  = "_"
             | [ "mut" ] identifier                          // binding
             | literal_pat [ ( ".." | "..=" ) literal_pat ]  // constant or range
             | string_literal                                // text (since 0.0.8)
             | "none"
             | "some" "(" pattern ")"
             | path [ "(" [ pattern { "," pattern } [ "," ] ] ")" ]   // enum variant
             | "(" pattern "," pattern { "," pattern } [ "," ] ")"     // tuple (since 0.0.7)
             | "(" pattern ")" ;
literal_pat  = [ "-" ] int_literal | char_literal | "true" | "false" ;
```

| Pattern | Matches |
|---|---|
| `_` | every value; binds nothing |
| `x`, `mut x` | every value; binds it to a new variable `x` (unless `x` is a variant of the matched enum) |
| `5`, `-1`, `'a'`, `true` | a value equal to the literal |
| `1..10`, `'a'..='z'` | a value in the range (both bounds required) |
| `"GET"` | a slice `[]char` holding exactly these bytes (*since 0.0.8*, [below](#string-patterns)) |
| `none` | the empty optional |
| `some(p)` | a non-empty optional whose payload matches `p` |
| `E::V`, `V` | the payload-free variant `V` of enum `E` |
| `E::V(p1, …, pn)`, `V(p1, …, pn)` | the variant `V` whose payload values match `p1 … pn` |
| `(p1, …, pn)` | a tuple whose elements match `p1 … pn` (*since 0.0.7*, [Tuples](../types/tuples.md)) |
| `p1 \| p2` | a value matching `p1` or `p2` |

- A single identifier that is the name of a variant of the matched enum (also through an owner or a link) names
  that variant (*since 0.0.6*): `None`, `Some(v)` for an `Option[T]` value. The enum need not be imported or named;
  the variants of other enums are written as paths (`E::V`, also `Self::V` inside an `impl`). Any other single
  identifier introduces a binding, so a binding can never shadow a variant of the matched enum. `mut` before a
  variant name is an error. This holds in every pattern: `match` arms, pattern conditions (`if OK(v) = f() { .. }`,
  `while ERR(_) = r { .. }`) and nested patterns. Constants cannot be used as patterns.
- Literal and range patterns are allowed for integer types, `char` and `u1`, and their type must be that of the
  matched value. Range patterns must not be empty.
- A variant pattern must list exactly one sub-pattern per payload field, positionally (also for record variants).
- A variant pattern matching an owner `*E` or a link `&E` matches the enum it points to; through a link, the
  bindings of its sub-patterns follow the rules for matching through a link (below).
- A tuple pattern must list exactly one sub-pattern per element. Like a variant pattern it matches through an
  owner or a link; through a link, a move element is bound as an ordinary link to it, not in place: no assignment
  can change the shape of a tuple, so no view needs to be held (an element inside a variant payload is bound in
  place as usual).
- The alternatives of `|` must not contain bindings.
- A name may be bound at most once in a pattern.

### String patterns

*Since 0.0.8* (D167). A string literal matches a part of type `[]char` whose bytes equal the literal's, compared
like `==` on slices; `"a" | "b"` matches either text. To match a growable array or an array, match a slice of it:

```oof
u8 status([]char method) {
    match method {
        "GET" | "HEAD" => 0,
        "POST" => 1,
        _ => 2,                  // text has infinitely many values: a `match` on it needs a `_` arm
    }
}

u8 main() {
    line := "POST".copy()
    io::println(f"{status(line[..])}")
    0
}
```

A string pattern is tested after the rest of the arm's pattern has matched and before the arm's guard, like a
guard: an arm with a string pattern does not count as covering its values for
[exhaustiveness](#exhaustiveness). String patterns may appear inside other patterns (`some("x")`) but not in pattern
conditions (`if "x" = s` is an error with a hint to write `s == "x"`), and string literals can be alternatives of
`|` only with other string literals.

A pattern is *irrefutable* if it matches every value of its type (`_`, a binding); otherwise it is *refutable*.
Pattern conditions (`if p = e`, `while p = e`) accept any pattern.

## Bindings

The scrutinee is a place context: it is inspected where it is stored, without being copied or moved as a whole.
(A value expression is first stored in a temporary.) Bindings are established only after the arm has been
selected — that is, after its guard has succeeded:

- If the scrutinee is a place of type `E` (or `?T`), a binding receives the matched part by transfer: copy types are
  copied; move types are moved out. Moving out of an optional place leaves it `none`, also if only a part of its
  payload is bound by value, as in `some((a, _))` (the other parts are destroyed when the arm ends); moving out of an enum place
  leaves it moved-out (as a whole), and the payload fields of the matched variant that are not moved out are
  destroyed when the bindings are established. If no binding moves, the scrutinee is unchanged (except for the
  unpacking of a variant without payload and of a linear enum, see below). A payload can be
  moved only out of an enum held by a variable, a field of one, or an object owned by one, not out of an enum
  nested in another payload. An arm whose pattern binds payload fields by value *unpacks* the enum as a whole (like an
  [unpacking](blocks.md#unpacking) of a struct): the enum is consumed and its destructor, implicit or explicit, does
  not run; the arm owns the payload fields it binds, and the ones it does not bind are destroyed right away. To keep
  the enum and run its destructor later, match a link to it (`match &e { .. }`). Since this skips the destructor,
  the payload of an enum with a destructor of its own (a written one, or the private one of a linear enum) can be
  bound by value only in the module that declares the enum (*since 0.0.6*); elsewhere match a link to it, or use the
  enum's functions. An arm whose pattern is a variant without payload (`None =>`) unpacks the enum in the same way
  (*since 0.0.6*): its empty payload is taken apart entirely, so a [linear](../items/structs.md#linear-structs)
  enum matched by value is consumed on that path as well and needs no `drop` call. This applies to enums whose
  destructor the compiler provides (it does nothing for an empty payload), and for a linear enum only in its
  module. Likewise, an arm whose pattern names a variant of a linear enum matched by value unpacks it whatever the
  types of the payload fields (*since 0.0.9*): `A(id, _) =>` consumes the enum even if `id` is copied and the other
  fields are ignored, and the fields not moved out (copied links among them) are destroyed right away. This also
  holds for the elements of a matched tuple (`(A(x, _), C) =>`), again only for a linear enum whose destructor the
  compiler provides and in its module. An affine enum whose payload is only copied stays unchanged (it is destroyed
  later, which makes no difference), and so does any enum matched through a link (`match &e`) or in a pattern
  condition (`if A(id, _) = e`). An arm with alternatives (`A(_, _) | C =>`) does not unpack: write one arm per
  variant to consume a linear enum.
- This holds for an optional place reached through a link as well (`*l`, `l.f`): moving out of it leaves `none`,
  which requires the place to be mutable (a `&mut` link); through an immutable link only copy types can be bound.
- If the scrutinee is a *link to an optional* (`&?T` or `&mut ?T`), the optional it links to is matched without
  moving: bindings of copy types receive copies (except `mut` bindings through a `&mut` link, see below); a binding
  of an owner type receives a link `&T` to the owned object (`&mut T` for an owner `*mut T` through a `&mut` link
  that is not frozen). The same holds for an enum place reached through a link.
- A binding of any other move type through a link is bound *in place* (*since 0.0.6*): like the binding of a
  [`lock` block](../hbc/links-views.md#held-views), it denotes the matched part itself (`p.x`, `p.f()`, `&p` act on
  the payload inside the matched value), it is in scope only in its arm, and it cannot be moved out of. The arm
  holds a view of the matched value's storage root while it runs: shared through a `&` link, exclusive through a
  `&mut` link that is not frozen (then the binding can be written). So the value keeps its variant while the arm
  runs: writing it through another path conflicts with the view, a compile error where the conflict is definite and
  an access check `A` otherwise, listed in the [report](../hbc/report.md) as the view of a match arm. Moving the
  value out counts as a write, since it leaves the value moved out (an optional `none`): inside
  `if some(q) = &o`, `eat(o)`, `if some(v) = o`, `o else d`, `o?!`, `x := o?!.name` and a closure that moves `o` are
  judged like `o = none`.
  A link into the part outlives the arm only as described in
  [Links into a payload beyond the arm](#links-into-a-payload-beyond-the-arm).

```oof
enum Option[T](Some(T v), None)

u0 show(&Option[Point] o) {
    match o {
        Some(p) => p.print(),       // p denotes the Point inside *o; the arm holds a shared view of *o
        None    => io::println("none"),
    }
}

u0 shift(&mut Option[Point] o) {
    if Some(p) = o { p.x += 1 }     // exclusive view: p can be written
}
```

```oof
mut ?*Node head = take_head()
match head {
    some(n) => keep(n),          // moves the owner; head is none afterwards
    none    => {}
}

&?*Node r = &list.head
if some(n) = r { io::println(f"{n.value}") }    // n: &Node, nothing is moved
if some(n) = &list.head { io::println(f"{n.value}") }  // the same, without a variable for the link

&mut ?*Node h = &mut list.head
if some(n) = *h { keep(n) }                     // moves the owner out; list.head is none afterwards
```

### Links into a payload beyond the arm

*Since 0.0.9* (Q95; before, such a link must not outlive the arm). A link derived from an in-place binding may
outlive the arm, so that accessors can be written as functions:

```oof
?&mut Json get(&mut Json j, []char key) {
    if Obj(members) = &mut *j {
        for m in &mut members {
            if same(m.key, key) { return some(&mut m.value) }
        }
    }
    none
}
```

- A link that leaves the payload through an owner or a growable array (`&mut members[i]`, `&mut *b` for a payload
  `*Node b`) points into storage the payload *owns*. Changing the variant destroys that storage like any other
  owned storage, so the usual [lifetime rules](../hbc/lifetime.md) apply: a link variable used after such a write is
  a compile error, a stored link a lifetime check `L`.
- A link into the *inline* payload (`&mut members`, `&mut e` for `some(e) = &mut slot`, `&o?!.x`) depends on the
  variant itself: a value of another variant stored at the same place would be read through it. The compiler judges
  the writes made while such a link may still be used by their *types* (the *frozen-variant duty*): a write that may
  change the variant of a value of the enum's type (writing it, moving out of it, destroying it, or a value that holds
  it inline) is an error, also when a function called meanwhile makes it. Only two writes are known to change
  another value:
  - a write of a local variable that no link was ever taken of (`a` is linked, `b = none` is fine if `&b` never
    appears);
  - the start of a task that is given no value that may hold the enum.

  Every other write of the type is rejected, even where it changes another value: another field of the same
  variable or another element of the same array (`k := &s.a?!` and then `s.b = none`), a value reached through a
  parameter (`*p = none` while `k` links into a local), a variable that was linked earlier (`show(&b?!)` before),
  and a call given a link to such a value (`reset(&mut b)`). Use the link up before the write, or write afterwards.
  Writing the payload through the link is fine, since that does not change the variant.

A function that returns such a link passes the duty on to its callers. The link may be kept only in variables of
the function that holds it, and not beyond a `lock` block on a shared-mutable value it points into. No runtime
check is involved.

```oof
?&mut Point first(&mut ?Point o) {
    if some(p) = &mut *o { return some(&mut p) }
    none
}

mut ?Point o = some(Point(1, 2))
p := first(&mut o)?!
p.x = 5                  // through the link: fine
o = none                 // error: overwriting `o` may change the variant of an enum while `p` links into its payload
io::println(f"{p.x}")
```

A link variable ends at its last use, so the program is accepted once `p` is used up before the write:

```oof
mut ?Point o = some(Point(1, 2))
p := first(&mut o)?!
p.x = 5
io::println(f"{p.x}")
o = none                 // `p` is no longer used
```

### Changing a matched value

*Since 0.0.8* (D173). A binding that receives a move-type value moved out of a place owns that value: changing the
binding does not change the place. To change the matched value where it is stored, match a mutable link to the
place instead, which binds in place:

```oof
struct Slot(u32 count)
struct Table([?Slot; 8] slots)

impl Table {
    u0 mut.bump(usize i: i < 8) {
        if some(e) = &mut this.slots[i] { e.count += 1 }    // changes the slot
    }
}
```

The compiler points there instead of to `mut e`: assigning to such an immutable binding (`if some(e) = this.slots[i]
{ e.count += 1 }`) is an error whose hint is to match `&mut this.slots[i]`, and a `mut` binding of this kind that is
only assigned to — never read, moved or linked afterwards — gets the warning that its changes are lost, with the
same hint (a [warning](../../../compiler-reference/book/warnings.html) of the group `unused_variable`: the variable
gets no other warning about being unused or not needing `mut`). Moving the value out and back
(`this.slots[i] = some(e)`) or matching a temporary value is not affected.

A payload of a copy type is changed in place in the same way (*since 0.0.8*, D187): through a `&mut` link that
is not frozen, a binding declared `mut` is bound in place like a move-type payload, so assigning to it changes the
matched value. Without `mut` the binding cannot be assigned and stays a copy; through a `&` link or by value, a
`mut` binding is a copy the arm may change freely:

```oof
enum Json(Num(i64), Str([]char))

u0 double(&mut Json j) {
    if Num(mut n) = j { n = n * 2 }                       // changes the number inside *j
}

u0 bump(&mut ?u32 count) {
    if some(mut c) = count { c += 1 }                     // changes the optional itself
}

u32 steps(&Json j) {
    mut k := 0u32
    if Num(mut n) = j { while n > 0 { n -= 1; k += 1 } }  // a copy: *j is not changed
    k
}
```

Like every in-place binding, such a binding makes the arm hold an exclusive view of the matched value; to change
the value through another path in the arm (`*j = Json::Str("x")`), bind the payload without `mut`. Fields bound by
copy are read before the arm's view is held, so a pattern may bind one field in place and copy another
(`Items(items, next) => items.push(next)`).

## Guards

`p if g => e`: after `p` has matched, the guard `g` (of type `u1`) is evaluated. During the guard, the bindings of
`p` are available but refer to the matched parts *in place*: they can be read, but not moved, assigned or linked
mutably (doing so is a compile error). If `g` is `false`, matching continues with the next arm and nothing has been
moved. Bindings by link (when matching through a link, see above) move nothing and are already links during the
guard.

```oof
match n {
    0 => "zero",
    x if x % 2 == 0 => "even",
    _ => "odd",
}
```

## Exhaustiveness

The arms of a `match` must be *exhaustive*: every value of the scrutinee type must be matched by the pattern of at
least one arm without a guard. Arms with guards are ignored for this check. In particular:

- an enum is covered if every variant is covered (with its payload patterns covering the payload types),
- an optional is covered by `none` together with `some(p)` where `p` covers `T`,
- `u1` is covered by `true` and `false`,
- integers and `char` are covered if the literals and ranges cover the whole value range of the type; in practice
  this usually requires `_` or a binding.

A non-exhaustive `match` is a compile error. An arm that cannot match any value not matched by earlier
guard-less arms is reported as a warning (unreachable arm). The check is the usefulness algorithm on pattern matrices (Maranget,
*Warnings for pattern matching*, JFP 2007); the error names a value that no arm matches, e.g.
`` `Shape::Rect(_, _)` not covered ``.

```oof
match c {
    'a'..='z' => 1,
    'A'..='Z' => 2,
}                         // error: '\0' .. '@' and others not covered
```

When a test before the `match` already excludes the other values, the `_` arm is a claim rather than a case: write
it as [`unreachable`](control-flow.md#unreachable). The compiler proves such a claim when the test is on the same
variable, and then generates no code for the arm (*since 0.0.9*):

```oof
if c == '+' || c == '-' {
    op := match c { '+' => 1, '-' => 2, _ => unreachable("only + and - can occur here") }
}
```

Matching on caught errors and on `Ok` / `Err` of a stored result is described in [Error handling](../errors.md)
and [Results](../types/results.md).
