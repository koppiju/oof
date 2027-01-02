# Global variables

A global variable is declared at the top level of a module. It exists as long as the program runs, and all functions
of the module can use it:

```oof
use std.io
use std.thread

u32 MAX_USERS = 1_000                            // cannot be changed
[u32] PRIMES = [2, 3, 5, 7]                      // computed when the program starts
@tls mut u32 calls = 0                           // every thread has its own
sync u32 total = 0                               // shared by all threads

u0 count(u32 n) {
    calls += 1
    lock total as mut t { t += n }               // only accessible in a `lock` block
}

u8 main() {
    count(3)
    thread::spawn { count(4) }->join()
    lock total as t { io::println(f"{t} of {MAX_USERS}, {calls} call here") }
    io::println(f"{PRIMES.len} primes")
    0
}
```

```text
7 of 1000, 1 call here
4 primes
```

```ebnf
global_decl = [ "mut" | "sync" ] type identifier ( "=" | ":=" ) expression terminator ;
```

## Rules

1. The type is always written out. It cannot be `u0`. `:=` means the same as `=` here.
2. Every global variable has an initial value. The compiler computes it if it is a
   [constant expression](#constant-expressions). Otherwise it is computed when the program starts
   ([Run-time initializers](#run-time-initializers)).
3. A global variable without `mut` or `sync` never changes. It can be read and linked to everywhere, and such a link is
   valid for the whole run of the program. This includes everything that is reached through it, whatever its type says:
   all threads use the variable without a lock, so an object it owns is read-only as well. Only a `sync` object can
   be changed, in a `lock` block, and a `@tls` variable, which belongs to one thread:

   ```oof,error
   struct Stats(u32 hits)

   *mut Stats stats = new Stats(0)

   u8 main() {
       stats.hits += 1                           // error: reached through the global variable `stats`
       0
   }
   ```

   ```oof
   use std.io

   struct Stats(u32 hits)

   *mut sync Stats stats = new Stats(0)

   u8 main() {
       lock *stats as mut s { s.hits += 1 }      // fine
       lock *stats as s { io::println(f"{s.hits}") }
       0
   }
   ```

   ```text
   1
   ```
4. A plain `mut` is an error, because two threads could change the variable at the same time. A global variable that
   changes is either `@tls`, so that every thread has its own, or `sync`, so that it is only accessible in `lock` blocks
   ([Shared variables](../concurrency.md#shared-variables)):

   ```oof,error
   mut u32 counter = 0                           // error: neither `@tls` nor `sync`
   sync u32 hits = 0                             // fine
   @tls mut u32 depth = 0                        // fine
   ```

5. The value of a global variable cannot be moved out. If the type is optional, `replace(&mut g, none)` takes the value
   and leaves `none` behind.

## `@tls`

A global variable marked `@tls` (*thread-local storage*) exists once per thread. Code always sees the variable of the
thread it runs on, so no `lock` is needed:

```oof
use std.io

struct Cache([u32] entries)

@tls mut ?*mut Cache cache = none

u0 remember(u32 x) {
    if cache == none { cache = some(new Cache([])) }
    if some(c) = &mut cache { c.entries.push(x) }
}

u8 main() {
    remember(4)
    remember(5)
    if some(c) = &cache { io::println(f"{c.entries}") }
    0
}
```

```text
[4, 5]
```

- The initial value is computed anew for every thread, when the thread starts. The threads of [tasks](../concurrency.md)
  are included.
- The value is destroyed when the thread ends: for a task after its code has finished, for the main thread after `main`
  has returned. After a panic nothing is destroyed.
- A link to a `@tls` variable cannot be passed to another thread.
- Links to `@tls` variables follow the same rules as links to local variables ([Memory safety](../hbc/index.md)).

## Constant expressions

A *constant expression* is computed by the compiler. Array lengths and the numbers of enum variants must be constant
expressions, and the initial values of global variables often are. A constant expression consists of

- literals and `none`,
- other global variables that cannot change and have a constant value themselves, and links `&G` to them,
- [associated constants](traits.md#associated-constants), such as `u32::MAX`,
- operators and conversions (`c as T`) between constants,
- [`sizeof(T)`](../expr/operators.md#typeof-and-sizeof),
- arrays of constants, `[1, 2]` and `[0; 8]`, and `some(c)`,
- variants of enums and field-wise constructors with constant arguments, if the type has no destructor and owns nothing,
- calls of functions with constant arguments, where [compile-time evaluation](#compile-time-evaluation) is possible.

An overflow or a division by zero in such an expression is a compile error.

A global variable with a constant value can be used as a [pattern](../expr/match.md#constants) in a `match`.

**The types of the operands.** An operator of a constant expression computes in the type of its operands and has the
result it has in a function: `~0u8 / 128 + 1` is 2, because `~0u8` is 255. A literal without a suffix has the type of the
other operand. If neither operand shows a type, both have the declared type of the global. Operands of two types compute
in the wider one if the other [widens](../types/conversions.md) to it.

```oof
use std.io

u8 FULL = ~0                                     // 255: `~` in the type of the global
u64 HALF = ~0u64 / 2                             // 9223372036854775807
u8 SMALL = 100
u32 SUM = SMALL +% 200                           // 44: computed in `u8`, then widened

u8 main() {
    [u8; ~250u8 as usize] five = [0; 5]          // `~250u8` is 5
    io::println(f"{FULL} {HALF} {SUM} {five.len}")
    0
}
```

```text
255 9223372036854775807 44 5
```

The operand of a conversion and the amount of a shift take no type from the operation around them, as in a function:
`(1 << 40) as usize` shifts an `i32` and is an error, `1usize << 40` is not.

The length of an array and the number of an enum variant are written without a declared type. There, literals without a
suffix are plain numbers: `[u8; 5 - 6 + 4]` has three elements. Where the result depends on a type, as with `~`, it is
`usize` for a length, and the default type of the literals for a variant (`enum Sign(Minus = ~0, Zero)` starts at -1).
Operands of types without a common one are allowed there if both types give the same result (`WIDTH * sizeof(u32)` with
a `u32 WIDTH`).

Global variables can refer to each other in any order, but not in a circle:

```oof,error
u32 A = B + 1                                    // 3
u32 B = 2

u32 C = D                                  // error: `C` needs `D`, and `D` needs `C`
u32 D = C
```

## Compile-time evaluation

The compiler can run ordinary functions. It does so where a constant is needed, and for the initial values of global
variables that are integers, `char`s or `u1` values:

```oof
use std.io

usize next_prime(usize from) {
    mut n := from
    while !is_prime(n) { n += 1 }
    n
}

u1 is_prime(usize n) {
    mut d := 2usize
    while d * d <= n {
        if n % d == 0 { return false }
        d += 1
    }
    n > 1
}

@const usize BUCKETS = next_prime(1000)          // must be computed by the compiler
pub struct Table([u32; next_prime(90)] slots)    // a length computed by a call

assert(BUCKETS == 1009)                          // checked by the compiler
assert(sizeof(Table) == 97 * 4)

u8 main() {
    io::println(f"{BUCKETS}")
    0
}
```

```text
1009
```

Calls are evaluated in array lengths and repetition counts (`[0; f(3)]`), in values for constant parameters
(`Ring[f(2)]`) and in the initial values of global variables. The result is an integer, a `char` or a `u1`; for an
array length or a constant parameter, an integer. A comparison of values whose order or equality the program declares,
such as `u1 URGENT = LEVEL > Level::Low`, is evaluated in the same way.

**What can be evaluated.** The function, and every function it calls, must do without

- functions of an `extern` block, and `unsafe` code of the program,
- tasks and `sync` variables,
- global variables that can change or are computed when the program starts (it may read constants of every type, such as
  `[]char NAME = "oof"` or a table `[u32; 3] SIZES = [1, 2, 4]`),
- input and output,
- everything that only a run of the program has: its command-line arguments, the environment variables, files, the
  network, the clock, random numbers from the system, the address of an object as a number, and the amount of free
  memory.

Only the code that the evaluation reaches counts. A function that reads a file in one case can be evaluated for all
others.

An evaluation stops with an error after 10,000,000 steps, since it may never end otherwise.

**`@const`** asks for a value that is computed by the compiler. If that is not possible, the compiler reports the code
that prevents it. Without `@const`, the value is then computed when the program starts. A global computed by the compiler
can be used in other constant expressions:

```oof
usize padded(usize n) { (n + 7) / 8 * 8 }

@const usize HEADER = padded(13)

struct Packet([u8; HEADER] header, [u8; HEADER * 4] body)

u8 main() {
    p := Packet([0; HEADER], [0; HEADER * 4])
    (p.header.len + p.body.len) as u8 - 80
}
```

```oof,error
use std.io
use std.process

u32 noisy() { io::println("hello"); 1 }

@const u32 X = noisy()                      // error: no output while compiling
u32 Y = noisy()                             // fine: computed when the program starts

@const usize GIVEN = process::arg_count()   // error: every run has its own arguments
usize COUNT = process::arg_count()          // fine: computed when the program starts
```

**Static assertions.** `assert(c)` between the items of a module is checked by the compiler. If `c` is false, the
program is rejected. Inside functions there is no `assert`; use [`assume`](../hbc/assume.md) there.

**Dependencies.** A computed value may depend on types that contain other computed values. Values that need each other
are an error:

```oof,error
struct A([u8; size_of_b()] data)                 // error: needs `B`, which needs `A`
struct B([u8; size_of_a()] data)
usize size_of_a() { sizeof(A) }
usize size_of_b() { sizeof(B) }
```

A length that depends on a constant parameter of the item itself, such as `[T; f(N)]`, is not possible.

## Run-time initializers

An initial value can be any expression of the right type. If the compiler cannot compute it, it is computed when the
program starts, before `main`. For a `@tls` variable this happens whenever a thread starts.

```oof
use std.io

[u32] squares(u32 n) {
    mut v := new [u32]
    for i in 1..=n { v.push(i * i) }
    v
}

[u32] SQUARES = squares(4)                   // calls a function and allocates memory
u32 COUNT = SQUARES.len as u32               // reads the variable above
fn u32 (u32) TWICE = (u32 x) => x * 2        // a lambda
@tls mut [u8] scratch = new [u8]             // a buffer for every thread

u8 main() {
    scratch.push(1)
    io::println(f"{SQUARES} {COUNT} {TWICE(21)} {scratch.len}")
    0
}
```

```text
[1, 4, 9, 16] 4 42 1
```

## Initialization order

Constant initial values are there from the beginning. The others are computed in this order:

1. The variables shared by all threads, on the main thread, before `main`. A module comes after the modules it uses, in
   the order of its `use` declarations. Within a module, the order is that of the declarations.
2. The `@tls` variables, on every thread when it starts, in the same order.

An initializer can only read variables that come before its own, also in the functions that it calls. Everything else
is a compile error:

```oof,error
u32 total = sum_parts()           // error: reads `parts`, which is initialized later
[u32] parts = new [1u32, 2]

u32 sum_parts() { parts[0] + parts[1] }
```

```text
error: the initializer of `total` reads `parts`, which is initialized after it
note: `total` is initialized 1st among the run-time initializers
note: `parts` is initialized 2nd among the run-time initializers
note: `parts` is read here, in `sum_parts`
hint: declare `parts` before `total`, or compute the value without reading `parts`
```

It follows that the initializer of a shared variable cannot read a `@tls` variable.

An initializer may start [tasks](../concurrency.md) and join them. The task runs on a thread of its own, which
initializes its `@tls` variables first. The initializer of a `@tls` variable cannot start a task: the new thread would
run the same initializer, start another task, and so on without end. For the same reason the destructor of a `@tls`
variable cannot start a task. Both are compile errors, also if the task is started in a function they call. Do such work
before the task ends, or keep the value in a `sync` variable, which is destroyed once, after `main`.

The initializers and destructors of the `@tls` variables run on the thread of each task, so several tasks can run them
at the same time. A `sync` variable that they use is locked there like anywhere else.

## Program initialization and end

A program runs in these steps:

1. The shared global variables are initialized, then the `@tls` variables of the main thread.
2. `main` runs. All tasks have ended when it returns.
3. The `@tls` variables of the main thread are destroyed, then the shared ones.

## Teardown order

The global variables are destroyed in the reverse order of their initialization:

```oof
use std.io

struct Service([]char name)

impl Service {
    @implicit pub u0 drop(Self self) { io::println(f"stopping {self.name}") }
}

pub Service network = Service("network")
pub Service storage = Service("storage")

u8 main() {
    io::println("running")
    0
}
```

```text
running
stopping storage
stopping network
```

Each variable is destroyed like any other value: all destructors of its value and of the objects it owns run before
anything of it is freed ([Destruction](../hbc/destruction.md)). So a destructor may follow a link to another part of the
same variable.

A destructor that runs here must not use a variable that is already destroyed. The compiler checks this. The destructor
of a variable `g` may not

- use a global variable that is destroyed before `g`, if that variable owns memory or has a destructor, nor `g` itself.
  For a shared variable `g`, this includes all `@tls` variables;
- follow a link that may lead into a variable that is destroyed before `g`. The types decide whether that is possible.

```oof,error
use std.io

struct Room(i64 id)
struct Watch(i64 k)

@tls mut ?&mut Room last = none

impl Watch {
    @implicit pub u0 drop(Self self) { if some(r) = last { io::println(f"{r.id}") } }
}

@tls pub mut Watch watch = Watch(1)            // error: `last` may lead into `rooms`
@tls mut ?*mut Room rooms = none                 // destroyed before `watch`

pub u0 open_room() {
    rooms = some(new Room(4))
    if some(r) = &mut rooms { last = some(r) }
}
```

```text
error: the destruction of `watch` runs code that may follow a link into `rooms`, which is destroyed before it
```

The program is accepted if `rooms` is declared before `watch`. It is then destroyed last.

## Linear globals

The values of a [linear type](structs.md#linear-structs) must be used up. This also holds in a global variable, which can
therefore only have a type that can be *empty*: an optional `?T` or a growable array `[T]`. The compiler proves that it
is empty when `main` ends. A `@tls` variable must also be empty at the end of every task.

```oof
use std.io

@linear
struct Conn(i32 id)

impl Conn {
    u0 close(Self self) { io::println(f"closing {self.id}"); Conn::drop(self) }
}

@tls mut ?Conn current = none
sync [Conn] pool = new [Conn]

u8 main() {
    if some(c) = replace(&mut current, some(Conn(1))) { c->close() }
    lock pool as mut p { p.push(Conn(2)) }

    // `current` is empty now
    if some(c) = replace(&mut current, none) { c->close() }
    // `pool` is empty now
    lock pool as mut p { while some(c) = p.pop() { c->close() } }
    0
}
```

```text
closing 1
closing 2
```

An assignment such as `current = none` would destroy the old value and is an error. `replace` stores a new value and
returns the old one.

**When the compiler knows that the variable is empty:**

- after `replace(&mut g, none)`,
- where a test shows it: `if g == none`, `g.len == 0`, or a `pop` that returned `none`,
- after `assume g == none` or `assume g.len == 0`, which the program checks when it runs,
- at the start, if the initial value is `none` or an empty array.

**What ends this knowledge:** everything that may write the variable. This is an assignment, a mutable link to it, and
the call of a function that may write it, directly or through the functions it calls. A call through a function pointer
may write every global variable. If a task may write the variable, joining a task counts as well, so empty the variable
after the last join.

A program that leaves a value behind is rejected:

```oof,error
@linear
struct Conn(i32 id)

@tls mut ?Conn current = none

u8 main() {
    old := replace(&mut current, some(Conn(1)))
    if some(c) = old { Conn::drop(c) }
    0
}                                                // error: `current` may hold a value
```

```text
error: the global `current` holds linear values and may not be empty when `main` ends
```

Two more rules follow from this: a linear global variable that cannot change must be empty from the start, and the
destructors of other global variables may not write a linear one.
