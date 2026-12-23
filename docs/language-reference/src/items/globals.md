# Global variables

```text
global_decl = [ "mut" | "sync" ] type identifier ( "=" | ":=" ) expr terminator ;
```

A global variable is declared at module level like a local variable with an explicit type, without a keyword
(*since 0.0.2*; 0.0.1 wrote `static` in front). It exists for the whole execution of the program (or, with `@tls`,
of each thread):

```oof
u32 MAX_USERS = 1_000
pub f64 TAU = 6.283185307179586
[u8; 4] MAGIC = [0x7f, 'E' as u8, 'L' as u8, 'F' as u8]
[]char GREETING = "hello"

@tls
mut u64 request_count = 0
```

## Rules

1. A module-level item that starts with a type is a global variable if the name is followed by `=` or `:=`
   (`T name := e` is the same as `T name = e`, *since 0.0.9*), and a function
   if it is followed by `(` or by type parameters `[`. `static` is a reserved word; writing it in front of a global
   variable is an error that suggests removing it.
2. The type must be written explicitly. The shorthand `name := e` without a type is not allowed. The type must not be `u0`.
3. Every global variable has an initializer. If it is a [constant expression](#constant-expressions), the compiler
   computes it; otherwise it runs when the program (for `@tls`: the thread) starts (see
   [Run-time initializers](#run-time-initializers); *since 0.0.6*, before that only constant expressions were
   allowed).
4. A global variable is immutable unless declared `mut` or `sync`. **Every mutable global variable must be either
   `@tls` (thread-local) or `sync`** (shared-mutable, accessed in `lock` blocks; see [Concurrency](../concurrency.md)):

   ```oof
   mut u32 counter = 0         // error: a mutable global variable must be `@tls` or `sync`
   sync u32 hits = 0           // ok: lock hits as mut h { h += 1 }
   ```
5. A global variable is never moved-out or uninitialized. Moving out of a global is a compile error. A global of an
   optional type can be emptied by assigning `none` or with `replace`.
6. Immutable global variables never change after their initialization: those with constant initializers are placed
   in read-only storage, those with run-time initializers are written once before `main`. Linking to them with `&`
   is always allowed and yields a link that is valid for the whole execution.

## `@tls`

A global variable marked `@tls` (*thread-local storage*) has one instance per thread. Each instance is
initialized by the global's initializer when its thread starts (*since 0.0.6* the initializer may be any
expression, see [Initialization order](#initialization-order)). Code running in a thread accesses the instance of
that thread.

- Reads and writes of a `@tls` variable from safe code are allowed. Since no other thread can access the instance,
  no data race is possible.
- A link to a `@tls` variable is valid only on the thread that created it. Passing such a link to another thread is
  prevented by the rules in [Concurrency](../concurrency.md).
- A `@tls` variable may have a move type, for example `?*Node`, which is initialized with `none` and assigned at
  run time. The values held by a thread's `@tls` variables are destroyed when the thread terminates normally, in
  the reverse initialization order (*since 0.0.6*; before, they were not destroyed): for the thread of a task
  when the task's code has finished, for the main thread after `main` returns. The type must therefore be
  affine, or a [linear global](#linear-globals) that the thread empties. A panic aborts the process without
  destroying anything.

```oof
@tls
mut ?*Cache cache = none

u0 reset_cache() {
    cache = some(new Cache())      // the previous cache, if any, is destroyed
    request_count += 1
}
```

Links to and accesses of `@tls` variables are subject to the same memory-safety rules as accesses to locals
(see [Memory safety](../hbc/index.md)).

## Constant expressions

A *constant expression* is evaluated by the compiler. It is used for global initializers, enum discriminants, and
array lengths. A constant expression is one of:

- a literal (integer, floating point, character, boolean, string), `none`,
- the name of another immutable, non-`@tls` global variable, or a link `&G` to one,
- an enum variant without payload,
- an [associated constant](traits.md#associated-constants) (`u32::MAX`, `Point::LIMIT`); one of a number type,
  `char` or `u1` has its value folded in, so it may appear in an array length too (`[u8; u16::BITS]`, *since 0.0.9*),
- a unary or binary operator applied to constant operands (except assignment operators), or a conversion
  `c as T` between primitive types or from an enum to an integer,
- `sizeof(T)` (in an array length or enum discriminant only of a type with a fixed size, see
  [`sizeof`](../expr/operators.md#typeof-and-sizeof)),
- an array literal `[c1, ..., cn]` or repetition `[c; N]` of constant elements,
- `some(c)`,
- a call of a struct's field-wise constructor or a payload-carrying enum variant with constant arguments, if the
  resulting type has no destructor and contains no owner,
- a block `{ c }` containing only a constant expression.

Function calls (other than the constructors above; *since 0.0.17* calls with constant arguments are
[evaluated at compile time](#compile-time-evaluation)), `new`, lambdas, reads of mutable or `@tls` globals and of globals
with run-time initializers, and `unsafe` are not constant expressions: an initializer containing them is a run-time
initializer. Array lengths and enum discriminants must be constant expressions. An integer overflow, a division by
zero, or an out-of-range conversion of a literal during evaluation of a constant expression is a compile error.

The initializers of global variables can refer to each other in any order, but not cyclically:

```oof
u32 A = B + 1
u32 B = 2           // ok, A = 3
u32 C = D
u32 D = C           // error: cyclic initialization of `C` and `D`
u32 E = compute()   // ok since 0.0.6: a run-time initializer
```

## Compile-time evaluation

*Since 0.0.17, preview* (D238). Where a constant is needed, a call with constant arguments is evaluated by the
compiler: in an array length or repetition count (`[T; f(3)]`, `[0; f(3)]`), in a value given for a const parameter
(`Matrix[f64, size(2)]`, `Ring[square(2)](..)`), and in the initializer of an immutable global of an integer type
or `char`. There is no keyword at the call: the function is an ordinary function, run by the compiler's MIR
interpreter on the code the native build would run (same layouts, same checked arithmetic).

```oof
usize next_prime(usize from) { .. }

@const
usize TABLE_SIZE = next_prime(1000)    // computed while compiling: 1009
struct Table([u32; TABLE_SIZE] slots)  // a length computed from it
struct Grid([u8; square(3)] cells)     // a length computed by a call
u32 SMALL = square(7) as u32           // no `@const`: computed while compiling because it can be

assert(TABLE_SIZE > 1000)              // a static assertion
```

**Const-evaluable functions.** A function runs at compile time unless it, or a function it calls, calls a function
declared in an `extern` block of the program, contains `unsafe` code of the program, uses shared storage (`lock`
blocks, `sync` globals) or tasks, or reads a global that is mutable, `@tls`, or initialized at run time. The library's
own code is trusted, but has no input and output at compile time: printing, reading input, files and the network stop
the evaluation. The evaluation is deterministic and runs at most 10,000,000 steps (MIR statements); a computation
that needs more is stopped with an error ("the computation may not terminate").

**`@const`.** On an immutable global, `@const` requires the value to be computed at compile time: if it cannot be,
the error says why and labels the code that prevents it (the `extern` call, the global read, the panic, the step
limit). Without `@const`, a global whose initializer cannot be computed is initialized at run time as before. In
0.0.17 the values computed for globals are integers and `char`s (a `@const` global of another type is an error);
array lengths and const arguments are integers.

**Static assertions.** `assert(cond)` between the items of a module is checked while compiling: `cond` is a `u1`
expression evaluated like the values above, and the program is rejected if it is false ("static assertion
failed"). `assert` is no keyword: inside functions there is no `assert` (use `assume` or `unreachable`).

**Stages.** The compiler stays a pipeline of passes. Before type checking, it finds the expressions to compute and
orders them by what their computations may use: an expression waits for every value computed in the items its
functions refer to. The paths are resolved as the resolver resolves them; a method, whose type is not known before
type checking, counts as every method of that name. Each *stage* type-checks, lowers and evaluates the
functions of the ready expressions, with the values of the earlier stages; a value may thus depend on the type of a
struct whose array length was computed in an earlier stage. Values that need each other are an error that labels
every value of the cycle:

```oof
struct A([u8; b_size()] data)   // error: needs `B`, which contains the next value of the cycle
struct B([u8; a_size()] data)   //        needs `A`
usize a_size() { sizeof(A) }
usize b_size() { sizeof(B) }
```

A length computed from the item's own const parameters (`[T; f(N)]`) is not evaluated: const parameters are only
known per instance (D164).

## Run-time initializers

*Since 0.0.6* (D103; first for `sync` globals, then for all globals). The initializer of a global may be any
expression of its type: it may call functions, allocate with `new`, build growable arrays and be a lambda. An
initializer that is not a constant expression, or that reads a global with such an initializer, runs at run time,
on the thread whose instance it initializes — before `main` on the main thread for the globals shared by all
threads; for a `@tls` global on every thread when the thread starts (tasks started by the functions an
initializer calls are joined in them, as always):

```oof
[u32] PRIMES = sieve(1_000)            // immutable, computed once before `main`
u32 COUNT = PRIMES.len as u32          // reads a global with a run-time initializer: run-time too
sync [Task] tasks = load_tasks()       // calls a function, allocates
@tls mut [u8] scratch = new [u8]       // one buffer per thread, allocated when the thread starts
fn u32 (u32) SCALE = (u32 x) => x * 2  // a lambda
```

## Initialization order

The initializers run in this order:

1. the globals shared by all threads (immutable and `sync` globals), before `main`, on the main thread:
   1. the constant initializers, each after the globals it reads (they read only immutable globals);
   2. the run-time initializers, module by module — a module after the modules it uses (in the order of its `use`
      items) — and in declaration order within a module;
2. the `@tls` globals, on every thread when it starts (on the main thread after the shared globals, before
   `main`): first the constant initializers, then the run-time ones in the same order as above.

An initializer may only read the globals initialized before it, also through the functions it calls (or starts as
tasks, or refers to as function values). Reading a global that is initialized later, or the global itself, is a
compile error that labels both globals with their places in the order and the read:

```text
error: the initializer of `total` reads `parts`, which is initialized after it
note: `total` is initialized 1st among the run-time initializers
note: `parts` is initialized 2nd among the run-time initializers
note: `parts` is read here, in `sum_parts`
hint: declare `parts` before `total`, or compute the value without reading `parts`
```

In particular, the initializer of a shared global cannot read a `@tls` global (``the initializer of `total` reads
the `@tls` global `factor`, which is initialized after it``). A task started by an initializer runs on a thread
of its own, which initializes its `@tls` globals first: the task may read them, but not the global whose
initializer is still running or the globals after it. The initializer of a `@tls` global must not start a task
at all, also not through the functions it calls: the task's thread would run the same initializer again, and
start another task, without end (``the initializer of the `@tls` global `worker_id` starts a task``).

## Program initialization and end

The constant initializers that the compiler folds are part of the program; the others run in the order above
when the program starts, before any other code: the shared globals, then the main thread's `@tls` globals. Then
`main` is called. A task's thread initializes its `@tls` globals before it runs the task's code.

When a thread ends (the code of a task has finished, or `main` has returned), its `@tls` globals are destroyed
in the reverse initialization order. After `main` returns (all tasks have been joined by then: futures are
linear and no global may hold one) and the main thread's `@tls` globals are destroyed, the shared globals are
destroyed in the reverse initialization order, running the destructors of the objects they own. The types of all
globals must therefore be affine, except for linear globals that the program empties (below).

## Teardown order

*Since 0.0.9.* The globals are destroyed in the reverse order of their [initialization](#initialization-order):

1. when a thread ends, its `@tls` globals, the last one initialized first (on the main thread after `main` returns);
2. after the main thread's `@tls` globals, the globals shared by all threads, the last one initialized first.

Destroying a global runs the `@implicit` destructors of its value and frees the storage it owns. No lifetime
check guards this teardown, so the code it runs — the destructors and the functions they call — must not reach
a global that is destroyed already. For each global `g` whose value has a destructor, it is a compile error if that
code

- uses a global destroyed before `g` that owns storage or has a destructor (for a global shared by all threads, this
  includes every `@tls` global), or `g` itself;
- may follow a link found in `g`'s value or in a global it uses (also through links found there) whose type may
  point into the storage of a global destroyed before `g` (judged by type: the link's target may lie in that global
  or in what it owns).

Both rules mirror the initialization order, where an initializer may only read the globals initialized before it:
a destructor run by the teardown may only reach the globals destroyed after it.

```oof
struct Room(i64 id)
struct Watch(i64 k)
impl Watch { @implicit pub u0 drop(Self self) { if some(r) = last { io::println(f"{r.id}") } } }
@tls mut ?&mut Room last = none
@tls mut Watch watch = Watch(1)     // error: the destruction of `watch` runs code that may follow a link into
@tls mut ?*mut Room rooms = none    //   `rooms`, which is destroyed before it
```

```text
error: the destruction of `watch` runs code that may follow a link into `rooms`, which is destroyed before it
note: `last` can hold a link into the storage of `rooms`
note: `Watch::drop` runs when `watch` is destroyed
hint: declare `rooms` before `watch`, so that it is destroyed after it
```

Declared first, `rooms` is destroyed last, and the destructor of `watch` finds the room still alive. (Before
0.0.9 the teardown reached such globals unchecked: the destructor read a freed object.)

## Linear globals

*Since 0.0.6.* A global of a linear type is allowed if its type can hold nothing — an optional `?T` or a growable
array `[T]` (of a linear `T`): when its thread ends, it must be **provably empty**, a static obligation like the
emptiness of [arrays of linear elements](../ownership/lifecycle.md#arrays-of-linear-elements), checked in every mode.

- The obligation point is the end of `main` for every linear global (all tasks have been joined there), and for
  a `@tls` global also the end of every `context` block, where the task's thread destroys its instance.
- The global is known to be empty after `g = none`, `g = new [T]` or `replace(&mut g, none)`; on the branch where
  a test shows it (`if g == none`, `g.len == 0`, a `pop` that returned `none`), also through a link to it, such as
  the binding of `lock g as mut v`; and after `assume g == none` or `assume g.len == 0`. It is empty at the start if
  its initializer is `none` or `new [T]`.
- The fact survives only while nothing may write the global: an assignment, a mutable link to it (a `lock g as mut`
  block), `push`, and every call of a function that **may write** it — directly, through the functions it calls, the
  destructors it runs or the tasks it starts; a call through a function pointer may write every global. A
  mutable link into the global writes it as well: a write through it or through a copy of it, and a call given it.
  If such a link may leave the function that created it (given to a call, stored outside a local variable,
  returned), every call and every write through a link may write the global.
- A task runs concurrently from its start until it is joined, so every operation that may join a task —
  `Future::join`, `Future::cancel`, a call of a function that may join one (also through destructors and function
  pointers) — counts as a write of every global that some task may write, including what the `@tls`
  initializers that every task's thread runs first may write. The global must therefore be emptied
  (or tested, or assumed empty) after the last join. This is sound without a runtime check: futures are linear and
  held only along the spawn tree, so every task has been joined before `main` ends, and after the last possible
  join no task runs.
- An immutable linear global keeps the value of its initializer: it must be initialized empty.
- No destructor of another global may write it: those run after `main`, when nothing can empty it any more.
- Assigning a linear global destroys its old value implicitly, which is an error: `replace` exchanges the value and
  returns the old one.

```oof
@linear
struct Conn(i32 id)
sync [Conn] pool = new [Conn]
@tls mut ?Conn current = none

u8 main() {
    if some(c) = replace(&mut current, some(Conn(1))) { close(c) }
    lock pool as mut p { p.push(Conn(2)) }
    if some(c) = replace(&mut current, none) { close(c) }   // `current` is empty
    lock pool as mut p { while some(c) = p.pop() { close(c) } }   // `pool` is empty
    0
}
```

Otherwise the program is rejected, with the global, the operation that may have refilled it and the end of `main`:

```text
error: the global `current` holds linear values and may not be empty when `main` ends
note: `current` is declared here with type `?Conn`
note: `current` may be refilled here
note: `current` must be empty at the end of `main`
hint: consume its contents before the end of `main`: `if some(x) = replace(&mut current, none) { .. }`, or check it
      at run time with `assume current == none`
```

A linear global of any other type (`sync Conn conn = ..`) is still an error: a value is never moved out of a global,
so it could never be consumed; declare it `?Conn`.

*Implementation note.* A `@tls` global is thread-local storage of the SAL port (`_Thread_local` on POSIX; a port
for a target without threads may make it plain storage). The generated `main` registers the functions
initializing and destroying the `@tls` globals with the runtime, which runs them at the start and end of the thread
of every task; the main thread runs them around `main`. A task's thread is started for the task and ends
with it, so the `@tls` globals have exactly the lifetime of the task's code.
