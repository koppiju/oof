# Assumptions: `assume`

*Since 0.0.6*. Hybrid borrow checking turns some properties into **static obligations**: the compiler must
prove them, or the program is rejected (the emptiness of an array of linear elements, see
[Arrays of linear elements](../ownership/lifecycle.md#arrays-of-linear-elements), and of a
[linear global](../items/globals.md#linear-globals) when its thread ends). Other properties are checked at
run time where the compiler cannot prove them. The `assume` statement is the program's way to say "I know this
holds; check it at run time, and rely on it":

```oof
drain(&mut workers)
assume workers.len == 0     // checked at run time; afterwards a fact for the compiler
```

Its static partner is `ensure c` (*since 0.2.5, preview*, see [Loop invariants and
`ensure`](../conditions.md#loop-invariants-and-ensure)): the compiler must prove `c` there, and no check is ever
inserted. Replacing an `assume` by `ensure` shows whether its check is still needed. `assume` also stands wherever
`ensure` can (*since 0.2.5, preview*): as a postcondition checked at every return and as a loop invariant checked at
the head of the loop (see [`assume` in place of `ensure`](../conditions.md#assume-in-place-of-ensure)).

## Semantics

```text
assume <condition>
```

1. The condition is a `u1` expression **without side effects**. It is evaluated at run time.
2. If it is false, the program panics, naming the condition:
   `panic: runtime check S0001 in main failed: the assumed condition `workers.len == 0` does not hold`.
3. Afterwards the condition is a **fact** for the static analyses: they treat the code after the `assume` like the
   `true` branch of `if condition { .. }`. The fact holds until the first action that *might* invalidate it — an
   assignment to a variable it uses, a write through a link that may reach one, a call that may change what it
   reads.

A condition `a && b` is assumed conjunct by conjunct: `assume a && b` is `assume a` followed by `assume b` (the same
checks in the same order, with short-circuit evaluation). Each conjunct is a fact of its own and has its own check;
a failing assumption names the conjunct that is false.

An `assume` is the dynamic counterpart of a test: `if c { .. }` establishes the same fact statically on the branch
where it holds, and handles the other case; `assume c` establishes it for the rest of the code and panics otherwise.

### The condition

The condition may read variables, fields, elements (`a[i]`) and lengths (`a.len`), test optionals (`o == none`,
`o != none`), compare and combine values with
the operators (`&&`, `||`, `!`, comparisons, arithmetic) and use the [memory predicates](#memory-predicates). It
must not

- call a function that may have side effects (call it before the `assume` and assume a condition on its result). A
  function without side effects may be called (*since 0.2.1, preview*): one declared
  [`@pure`](../items/capabilities.md#pure-functions-pure), or one that has a body, is not generic, takes no mutable
  link and does nothing with a side effect, also in what it calls (the compiler shows that after type checking). Its
  arguments follow the rules of the condition, and may also be shared links to places (`assume has(xs, &k)`),
- assign, create a link, allocate,
- contain control flow other than `&&` and `||` (`if`, `match`, blocks, loops),
- move a value: a variable of a move type can only be used as a place (`x.len`, `x.field`).

```text
error: the condition of `assume` must be free of side effects, but it calls `f`, which is not `@pure` and may have
       side effects
note: `assume` checks its condition at run time and the compiler relies on it afterwards; evaluating it must not
      change the program
hint: a function that is generic, foreign or takes a mutable link must be declared `@pure`; otherwise call it
      before the `assume`, store its result in a variable and assume a condition on the variable
```

## Establishing conditions

*Since 0.0.8.* [Preconditions](../conditions.md#preconditions) of parameters and
[conditions of variables](../conditions.md#conditions-on-variables) are static obligations: a call or write that
the compiler cannot show to establish the condition is an error, never an implicit runtime check. `assume` is the
explicit way to establish such a condition at run time:

```oof
f32 div(f32 a, f32 b: b != 0) { a / b }

f32 ratio(f32 x, f32 y) {
    assume y != 0          // one check (listed with `--report=all`); `div` itself has no check
    div(x, y)
}
```

*Since 0.2.10 (preview)* a precondition the compiler cannot prove is [checked at run time](../conditions.md#checked-preconditions)
without an `assume`; writing the `assume` still moves that check to a place of the program's choice, where it can
cover several calls, and makes it visible in the source (strict mode allows it, where the implicit check is an
error). For a variable, the new value is computed into a variable without a condition first,
assumed, and assigned (`t := y - 20`, `assume t != 0`, `z = t`). An `assume` the compiler proves anyway is a
warning, as always. In static mode `assume` is forbidden, so only tests remain.

## Memory predicates

Four built-in predicates ask whether a check of hybrid borrow checking would succeed *now*. They are ordinary `u1`
expressions: they can be used in `assume`, in `if` and `while`, anywhere. Their arguments are **places** (variables,
fields, elements, dereferences), which they inspect without moving or linking them.

| predicate | holds iff | the check it asks |
|---|---|---|
| `unlinked(p)` | no counted link points into the storage that destroying the value at `p` would free or check: the heap objects and element storage the value owns (transitively), and, if `p` is a whole variable or a whole object (`x`, `*o`, `*n`), the storage root containing it (for a variable: its frame storage) | the lifetime check `L` of destroying `p` (for a growable array it includes its element storage, so it also implies the relocation check `R` of `p`) |
| `owns(p, q)` | an object (or element storage) the value at `p` owns, transitively, is the storage root containing `q`; `p` holds owners | the ownership check `O` of installing `p` into `q` would **fail** |
| `unviewed(p)` | no held view (a `lock` block, a running context) conflicts with a write to the root containing `p` | the access check `A` of a write to `p` |
| `unlocked` | the thread holds no lock on shared-mutable storage | the deadlock check `D` (written without parentheses; `unlocked()` is accepted too) |

```oof
if unlinked(old) {
    cache.evict(old)        // nothing links to `old` (or anything it owns)
} else {
    defer(old)              // handle the failing check instead of panicking
}
assume unlocked             // this function may wait: no caller may hold a lock here
p->join()
```

For a part of a value — a field, an element, a payload (`unlinked(prev.next)`) — the predicate asks only about what
that part owns (*since 0.0.7*, D159): for an owner field, the object it owns and everything that object owns. Links
into the object *containing* the field do not count: overwriting or destroying the field frees only what it owns,
so `unlinked(p.f)` agrees with the lifetime check of the overwrite `p.f = ..`:

```oof
prev := tail.prev?!
this.tail = prev               // `prev` is linked by `this.tail` ...
assume unlinked(prev.next)     // ... but nothing links into the node `prev.next` owns
prev.next = none               // proven by the assumption
```

For a whole object reached through a link, `unlinked(*n)` does not count the link it is reached through: the link
in `n` is the access path itself, so the predicate asks whether links *other* than `n` point into the storage
(*since 0.0.6*). A link derived from `n` that is still alive counts like any other link. Whether `n`
points into a variable of a caller that other links point into is not known inside the function, so such a test
stays a runtime test.

A predicate is evaluated by running its check in *test* form: the same metadata is read (link counts, view states,
the ownership forest, the thread's lock count), and the result is `false` where the check would fail. Because they
read that metadata, the compiler keeps maintaining it where a predicate may observe it. Where the analysis proves
the check, the predicate is the constant `true` (for `owns`: `false`) and costs nothing.

`owns` is answered by walking the objects the value at `p` owns, in every lowering of the ownership check
(O(size of the value)); it changes nothing.

### Facts from predicates

An `assume` (or an `if`) on a predicate is a fact for the analyses, which they use to prove the check it stands for
later in the code (*since 0.0.6*):

- after `assume unlinked(x)`, the lifetime check of destroying, overwriting or moving `x` (and the relocation check
  of `x`) is proven until the next action that might create a link into it: a link creation, a call, an assignment
  through a link, another assignment to or move out of `x` (an overwrite `x = ..` destroys the old value, which the
  fact still covers); for a field, `assume unlinked(x.f)` proves the checks of overwriting `x.f` and of moving it
  out and destroying the moved value, not the check of destroying `x` (which also inspects `x` itself);
- after `assume unlocked`, the deadlock check of a wait (a `lock` on shared-mutable storage, `Future::join`,
  `Future::cancel`) is proven until the next `lock` block on shared-mutable storage is entered;
- after `assume unviewed(p)`, the access checks on the root of `p` are proven until the next view is registered (a
  `lock` block, a call).

The same analysis knows where an optional is `none` (*since 0.0.6*): after a failed `some(..)` test (`while some(n) =
&mut p.next { .. }`, `if some(v) = p { .. } else { .. }`), after `p == none` and after `p = none`. Destroying or
overwriting such an optional destroys nothing, so it needs no lifetime check, and the link counts only that check
would read are not kept either. The fact ends where `p` may be written: an assignment to or move out of its
variable, any assignment through a link (which may point to `p`), a call, or a lock. A list `append` that walks to the
last node and stores the new node into its `next` thus needs no runtime operation at all:

```oof
mut &mut Node curr = this
while some(next) = &mut curr.next { curr = next }
curr.next = new Node(value, none, curr)      // `curr.next` is `none` here: nothing is destroyed
```

*Since 0.0.9* the fields of a new object are known as well: a struct value built with `none` (or with a value known
to be `none`) has `none` there, and so has the object `new` allocates for it, also when a function returns it (a
function whose every return yields a new object, with a field `none`, makes that known to its callers). Two
refinements keep such a fact longer than the general rule above:

- a write cannot change a place it diverges from at different fields if neither of them goes through a link (owners
  are unique, so `old.prev = ..` cannot write `node.next` of another node);
- a call, a destructor or a write through a link cannot reach a field of an object that only its variable reaches:
  the variable received the object from `new` (or from a function returning a new object no link points into), no
  link into the variable or the object has been created since, and the object has not been moved.

So a builder that stores children into a node it has just allocated destroys nothing, even after calls:

```oof
mut t := new Node(v, none, none, none)
mut l := build(depth - 1)                     // a call: `t` is still the only way to the new node
r := build(depth - 1)
link(&mut *l, &*r)
t.left = some(l)                              // `t.left` is `none` here: nothing is destroyed
t.right = some(r)                             // so is `t.right`
```

The fact ends as soon as a link to the object exists (`&mut *t`, a method call on `t`), or when the object is moved
out of the variable.

*Preview (not in a released version yet)*: types tell storage apart as well, so a fact also outlives the writes and
calls that cannot reach its optional *by type*:

- a write through a link changes a part of an object of the link's target type. It ends the fact about `p` only if
  `p` may lie in that part: the written object and the object of `p` have the same type and the two paths do not
  part at different fields, or one of the types can be stored inline in the other. Writing `rest.prev` (a field of
  a `Node`) or `this.tail` therefore keeps what is known about `this.head`;
- a call ends the fact only if the called function, or a function it calls, may write such a part. For every
  function the compiler collects the parts it writes through links and the parts it writes in objects it owns
  itself (a *field-write summary*, transitive over calls, recursion included). An optional in a variable, or in the
  object that a variable owns (`n.left` for an owner `n`), is changed only by the writes through links: owners are
  unique, so what a callee owns is not the caller's object. An optional found through a link may lie in an object
  that the callee owns, so both kinds count for it;
- a function without a body, a call through a function pointer whose targets are not known, a context start, a
  `lock` and a write through a raw pointer end every such fact, as before.

A rotation that empties `y.right`, lets a callee repair the parent links, and then stores into `y.right` thus needs
no check, and neither does a recursive insertion that takes a child out of its node and stores the result back:

```oof
x.left = y.right                              // `y.right` is `none` from here on
adopt_left(&mut *x)                           // writes only `parent` fields, through its link
y.right = some(x)                             // nothing is destroyed

n.left = some(insert(n.left, key, p))         // `insert` writes `left` only in nodes it owns: `n.left` stays `none`
```

A function that tests an optional behind a link parameter tells its callers what its result means: if every
return with the value `true` (or `false`) is reached only where the optional is `none`, and the function does not
assign the parameter or write the optional afterwards, a branch on the result knows the optional the argument
points to.

```oof
u1 empty(&?*mut Node s) { if some(x) = &*s { false } else { true } }

if empty(&tt) {
    return new Node(key, p, none, none, none)   // `tt` is `none` here: destroying it at the return destroys nothing
}
```

`--no-empty-slots` (compiler reference) turns the type rule and these summaries off, for measurements.

The check behind the predicate runs once, at the `assume`; the later checks it proves disappear from the report (and
the `assume` itself is listed only with `--report=all`; the editor marks it like any other runtime check,
*since 0.2.8, preview*). An
`assume` moved before a loop thus replaces one check per iteration by one check per loop.

Facts are tracked through branches directly on a predicate (`if unlinked(x) { .. }`, `assume unlinked(x)`); a
condition `unlinked(x) && c` in an `if` is first combined into one value, which loses the fact (nest the `if`s; in
an `assume` the conjuncts are facts of their own). A lifetime check that an earlier `assume` proves is not reported as failing always: the
assumption fails first.

## In the report

An `assume` whose condition the compiler cannot prove is a runtime check, but one the program writes itself, like a
`lock` block (see [explicit operations](report.md#explicit-operations)). *Since 0.0.7 (D157)* it is therefore not an
entry of the [instrumentation report](report.md) and is not counted in its summary (neither among the checks nor in
"N of M runtime operations eliminated statically"); the same holds for bookkeeping that exists only for it, such as
the link counts that only the test of an `assume unlinked(x)` reads. A program whose report is empty may thus still
contain `assume` statements; `--static` rejects them (see [Static mode](static-mode.md)).

`--report=all` (or `report = "all"` in `poof.toml`) lists them: as entries of kind **check (assumed)** with the code
`S`, the category of what they assume (`condition` for a plain condition) and the reason *assumed*:

```text
main (workers.oof:12)
  S0001  check (assumed) condition       workers.oof:15:5
         `workers.len == 0`
         reason:  the program assumes `workers.len == 0`
```

That summary counts these checks among all checks: `3 checks (2 lifetime, 1 condition; 1 assumed), 0 bookkeeping
operations, ...`.
An `assume a && b` has one entry per conjunct. Every runtime check of a program is therefore either inserted by the
compiler (and reported with the reason why it could not be proven) or written in the source as an `assume` (and
listed on request).

An `assume` whose condition the compiler proves generates no check, and a warning suggests `ensure` instead (or
removing it), so that a program does not keep assumptions the compiler has learned to prove:

```text
warning: this `assume` always holds: `n < 20`
note: the compiler proves the condition, so the `assume` generates no check
hint: replace `assume` by `ensure`: the compiler proves the condition and keeps proving it as the code changes
hint: remove the `assume`
```

Editors offer both as quick fixes (for a proven conjunct of `a && b`, the hint suggests stating the conjunct with
`ensure` or removing it from the `assume`). *Since 0.2.5, preview*, the warning suggests `ensure`; before, it asked
only for the removal.

The compiler proves an assumption if its condition is a constant `true` after its analyses (for the memory
predicates: if the analysis proves the check the predicate stands for, or the predicate is already a fact), or —
*since 0.2.5, preview* — if the condition lies in the fragment of [conditions](../conditions.md#the-fragment) and
follows from what the compiler knows where it is checked, as an `ensure` there would. A postcondition or loop
invariant written with `assume` needs this for all its checks (every return, every path into the loop's head).

The category of an assumption is that of the first memory predicate in its condition (`lifetime` for `unlinked`,
`ownership` for `owns`, `access` for `unviewed`, `deadlock` for `unlocked`), `condition` otherwise. The predicates in
an `assume` have no entries of their own. A predicate used elsewhere (`if unlinked(x)`) that the compiler cannot
prove is an entry of kind **test** with the code of its check (`L0002  test  lifetime`): it cannot fail, but it is
runtime work and keeps the metadata it reads maintained.
