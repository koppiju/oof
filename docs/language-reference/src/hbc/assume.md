# Assumptions: `assume`

Sometimes you know something about your program that the compiler cannot find out. An `assume` statement says it. The
program checks the condition when it runs, and the compiler relies on it from there on:

```oof,static_all
u32 ends([]u32 values: values.len > 0) {
    values[0] +% values[values.len - 1]
}

u8 main() { if ends([1u32, 2, 3][..]) == 4 { 0 } else { 1 } }
```

Here the caller has to know that there are values. With `assume`, the function checks it itself, once:

```oof,report_all
pub u32 ends([]u32 values) {
    assume values.len > 0                    // one check
    // no bounds checks: there is at least one value
    values[0] +% values[values.len - 1]
}
```

```text
S0001  check (assumed) condition       main.oof:2:12
the program assumes `values.len > 0`, and checks it at run time
```

If the condition is false, the program panics:

```oof,panic
u8 main() {
    mut jobs := new [1u32, 2]
    discard jobs.pop()
    assume jobs.len == 0
    0
}
```

```text
panic: runtime check S0001 in main failed: the assumed condition `jobs.len == 0` does not hold
```

`assume` has three relatives:

- `if c { .. }` tells the compiler the same, but handles the other case instead of panicking.
- [`ensure c`](../conditions.md#loop-invariants-and-ensure) requires a proof: the compiler must show that `c` holds, or
  the program does not compile. Replace an `assume` by `ensure` to see whether its check is still needed.
- A [precondition](../conditions.md#preconditions) moves the question to the callers of a function.

`assume` can also stand where `ensure` does: after the parameters of a function, as a check at every return, and at the
head of a loop, as a check in every iteration
([`assume` in place of `ensure`](../conditions.md#assume-in-place-of-ensure)).

## Semantics

```ebnf
assume_stmt = "assume" expr ;
```

1. The condition is a `u1` expression without side effects. It is evaluated when the statement runs.
2. If it is false, the program panics and names the condition.
3. Afterwards the compiler treats the condition as a fact, like in the branch of an `if` with the same condition. The
   fact ends when something happens that might make it false: a variable of the condition is assigned, a link that may
   reach it is written through, or a function is called that may change what it reads.

`assume a && b` is the same as `assume a` followed by `assume b`. Each part has a check of its own, and the panic names
the part that is false.

### The condition

The condition may read variables, fields, elements and lengths, test optionals (`o == none`), use operators, and use the
[memory predicates](#memory-predicates) below. It must not

- assign, make a link (except as an argument, `assume has(xs, &k)`), or allocate;
- contain `if`, `match`, a block or a loop;
- move a value: a variable that would move can only be used for its parts (`x.len`, `x.field`);
- call a function that may have side effects.

A function may be called if it is declared [`@pure`](../items/capabilities.md#pure-functions-pure), or if the compiler
sees that it has no side effects. The latter needs a function that is not generic and takes no `&mut` link:

```oof,error
u32 double(u32 x) { x *% 2 }
u1 next(&mut u32 counter) { *counter = 5; true }

u8 main() {
    mut n := 1u32
    assume double(n) < 10          // fine
    assume next(&mut n)            // error: `next` changes `n`
    0
}
```

Call such a function before the `assume`, and assume a condition on its result.

## Establishing conditions

If a function has a precondition that the compiler cannot prove at a call, the call
[checks it at run time](../conditions.md#checked-preconditions). An `assume` before the call moves this check to a place
that you choose. There it is visible in the source, and it can cover several calls:

```oof,strict
f32 div(f32 a, f32 b: b != 0) { a / b }

f32 ratio(f32 x, f32 y) {
    assume y != 0                  // one check
    div(x, y) + div(1, y)          // no more checks
}

u8 main() { if ratio(3, 2) == 2 { 0 } else { 1 } }
```

A variable can have a [condition](../conditions.md#conditions-on-variables), too. The compiler must prove it at every
assignment, and never inserts a check itself. If it cannot, compute the value first, assume the condition, and then
assign:

```oof
pub u32 update(u32 y) {
    mut u32 z: z != 0 = 1
    next := y / 2
    assume next != 0
    z = next
    z
}
```

[Strict mode](static-mode.md#strict-mode) allows `assume`, but no check that the compiler would insert.
[Static mode](static-mode.md) allows neither.

## Memory predicates

Four built-in conditions ask whether a [runtime check](runtime-checks.md#checks) would succeed at this moment. They can
be used like other `u1` expressions, for example in `assume`, `if` and `while`. Their arguments are places (variables,
fields, elements, targets of links), which are neither moved nor linked.

| Predicate | True if | The check it asks |
|---|---|---|
| `unlinked(p)` | no counted link points into what would be freed if the value at `p` were destroyed | lifetime check (`L`) of destroying `p`; for a growable array also the relocation check (`R`) |
| `owns(p, q)` | the value at `p` owns the object that contains `q`, directly or through other objects | the ownership check (`O`) of moving `p` into `q` would *fail* |
| `unviewed(p)` | no `lock` block, pattern match or task holds a [view](links-views.md#held-views) that conflicts with writing `p` | access check (`A`) of a write to `p` |
| `unlocked` | the thread holds no lock on [`sync` storage](../concurrency.md#shared-variables) | deadlock check (`D`) |

With `if`, a program can handle the case in which a check would fail:

```oof
use std.io

struct Image(u32 id)
struct Cache(?&Image shown)

u0 remove(&mut Cache cache, *Image image) {
    if !unlinked(image) {
        cache.shown = none               // the cache still links to the image
    }
    assume unlinked(image)               // now nobody does
    io::println(f"removed {image.id}")
}

u8 main() {
    image := new Image(7)
    mut cache := Cache(some(&*image))
    remove(&mut cache, image)
    0
}
```

```text
removed 7
```

What `unlinked(p)` looks at depends on `p`:

- **A variable** (`x`): its own storage and everything it owns.
- **A global variable**: only what it owns. Links to the variable itself do not count, since its storage is not freed.
- **A whole object** (`*o`, `*n`): the object and everything it owns. If it is reached through a link `n`, this link does
  not count, but every other link does, also one that was made from `n`.
- **A part of a value** (`x.f`, `a[i]`): only what this part owns. Links to the object that *contains* the part do not
  count, since overwriting `x.f` does not free it.

A predicate reads the same data as its check, for example the count of links. So the program keeps this data where a
predicate may need it. If the compiler already knows the answer, the predicate costs nothing. `owns` visits the objects
that the value at `p` owns, so its cost grows with their number.

### Facts from predicates

After an `assume` or an `if` with a memory predicate, the check behind it is proven until something happens that could
change the answer:

- **`unlinked(x)`** proves the checks of destroying, overwriting and moving `x`. It ends when a link is made, a function
  is called, something is assigned through a link, or `x` is moved or assigned again. For the target of a link,
  `unlinked(*n)`, it also ends when something is assigned to the variable that `n` points to. `unlinked(x.f)` covers
  only the field `x.f`, not `x` itself.
  A destruction runs its destructors first and then looks for links. So `unlinked(x)` does not prove the check if a
  destructor of `x` or of a value that `x` owns may leave a link into what `x` owns, or move something into it: the
  check stays, because the `assume` ran too early to see that link. The report then names the destructor.
- **`unlocked`** proves the checks of the next wait: of a `lock` on `sync` storage, `join` or `cancel`. It ends when the
  next `lock` block on `sync` storage begins.
- **`unviewed(p)`** proves the checks of accesses to the storage of `p`. It ends when the next `lock` block begins or
  the next function is called.

So an `assume` before a loop can replace a check in every iteration.

In an `if`, the predicate must be the whole condition. `if unlinked(x) && c` tells the compiler nothing about the links;
nest two `if`s instead. In an `assume`, the parts of `&&` are facts of their own.

### Optionals that are `none`

The compiler also knows when an optional is `none`: after a failed `some(..)` test, after `p == none`, and after
`p = none`. Overwriting such an optional destroys nothing, so it needs no check. This function appends to a list without
any runtime operation:

```oof,static
struct Node(u32 value, ?*mut Node next, ?&mut Node prev)

impl Node {
    u0 mut.append(u32 value) {
        mut &mut Node last = this
        while some(next) = &mut last.next { last = next }
        // `last.next` is `none` here: nothing is destroyed
        last.next = new Node(value, none, last)
    }
}

u8 main() {
    list := new Node(1, none, none)
    list.append(2)
    0
}
```

The fields of a new object are known as well, also if a function returns the new object. As long as only its variable
leads to the object, no function call can change it:

```oof,static
struct Tree(u32 depth, ?*mut Tree left, ?*mut Tree right)

?*mut Tree build(u32 depth: depth <= 20) {
    if depth == 0 { return none }
    t := new Tree(depth, none, none)
    left := build(depth - 1)
    right := build(depth - 1)
    t.left = left                       // `t.left` is still `none`
    t.right = right
    some(t)
}

u8 main() { if build(3) == none { 1 } else { 0 } }
```

A fact about an optional ends when the optional may be written:

- its variable is assigned or moved;
- something is assigned through a link that may lead to it. The compiler compares types and fields: writing the field
  `prev` of a `Node` does not change the field `next` of any `Node`;
- a function is called that may write it. The compiler knows which fields each function writes, also through the
  functions it calls. If it cannot know this, as for a C function or an unknown function pointer, the fact ends;
- a `lock` block begins, a task is started, or something is written through a raw pointer.

A function that tests an optional passes the knowledge on. If `empty(&tree)` returns `true` only where the optional is
`none`, the compiler knows this in the branch `if empty(&tree) { .. }`.

The compiler option `--no-empty-slots` turns off the comparison by types and the knowledge about called functions. It
exists for measurements.

## In the report

The check of an `assume` is written in the source, so the [report](report.md) does not list it, and does not count it in
its last line. The same is true for the bookkeeping that only an `assume` needs. A program with an empty report may still
contain `assume` statements.

`--report=all` (or `report = "all"` in `poof.toml`) lists them as **check (assumed)** with the letter `S`. The category
says what is assumed: `lifetime` for `unlinked`, `ownership` for `owns`, `access` for `unviewed`, `deadlock` for
`unlocked`, and `condition` for everything else.

A memory predicate outside of an `assume`, as in `if unlinked(x)`, is listed as a **test** with the letter of its check
(`L0002  test  lifetime`), unless the compiler knows the answer. A test never fails, but it costs time.

If the compiler proves the condition of an `assume`, there is no check, and a warning suggests using `ensure` or removing
the statement:

```oof,warning
u8 main() {
    n := 5u32
    assume n < 20          // warning: always holds
    0
}
```

```text
warning: this `assume` always holds: `n < 20`
note: the compiler proves the condition, so the `assume` generates no check
hint: replace `assume` by `ensure`: the compiler proves the condition and keeps proving it as the code changes
```

Editors offer both as quick fixes.
