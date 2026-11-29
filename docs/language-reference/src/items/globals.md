# Global variables

```text
global_decl = [ "mut" | "smu" ] type identifier "=" expr terminator ;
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

1. A module-level item that starts with a type is a global variable if the name is followed by `=`, and a function
   if it is followed by `(` or by type parameters `[`. `static` is a reserved word; writing it in front of a global
   variable is an error that suggests removing it.
2. The type must be written explicitly. The shorthand `name := e` is not allowed. The type must not be `u0`.
3. Every global variable has an initializer. If it is a [constant expression](#constant-expressions), the compiler
   computes it; otherwise it runs when the program (for `@tls`: the thread) starts (see
   [Run-time initializers](#run-time-initializers); *since 0.0.6*, before that only constant expressions were
   allowed).
4. A global variable is immutable unless declared `mut` or `smu`. **Every mutable global variable must be either
   `@tls` (thread-local) or `smu`** (shared-mutable, accessed in `lock` blocks; see [Concurrency](../concurrency.md)):

   ```oof
   mut u32 counter = 0         // error: a mutable global variable must be `@tls` or `smu`
   smu u32 hits = 0            // ok: lock hits as mut h { h += 1 }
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
  the reverse initialization order (*since 0.0.6*; before, they were not destroyed): for the thread of a context
  when the context's code has finished, for the main thread after `main` returns. The type must therefore be
  affine. A panic aborts the process without destroying anything.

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
- an enum variant without payload, or an error id,
- a unary or binary operator applied to constant operands (except assignment operators), or a conversion
  `c as T` between primitive types or from an enum to an integer,
- `sizeof(T)`,
- an array literal `[c1, ..., cn]` or repetition `[c; N]` of constant elements,
- `some(c)`,
- a call of a struct's field-wise constructor or a payload-carrying enum variant with constant arguments, if the
  resulting type has no destructor and contains no owner,
- a block `{ c }` containing only a constant expression.

Function calls (other than the constructors above), `new`, lambdas, reads of mutable or `@tls` globals and of globals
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

## Run-time initializers

*Since 0.0.6* (D103; first for `smu` globals, then for all globals). The initializer of a global may be any
expression of its type: it may call functions, allocate with `new`, build growable arrays and be a lambda. An
initializer that is not a constant expression, or that reads a global with such an initializer, runs at run time,
on the thread whose instance it initializes — before `main` on the main thread for the globals shared by all
threads; for a `@tls` global on every thread when the thread starts (contexts started by the functions an
initializer calls are joined in them, as always):

```oof
[u32] PRIMES = sieve(1_000)            // immutable, computed once before `main`
u32 COUNT = PRIMES.len as u32          // reads a global with a run-time initializer: run-time too
smu [Task] tasks = load_tasks()        // calls a function, allocates
@tls mut [u8] scratch = new [u8]       // one buffer per thread, allocated when the thread starts
fn u32 (u32) SCALE = (u32 x) => x * 2  // a lambda
```

## Initialization order

The initializers run in this order:

1. the globals shared by all threads (immutable and `smu` globals), before `main`, on the main thread:
   1. the constant initializers, each after the globals it reads (they read only immutable globals);
   2. the run-time initializers, module by module — a module after the modules it uses (in the order of its `use`
      items) — and in declaration order within a module;
2. the `@tls` globals, on every thread when it starts (on the main thread after the shared globals, before
   `main`): first the constant initializers, then the run-time ones in the same order as above.

An initializer may only read the globals initialized before it, also through the functions it calls (or starts as
contexts, or refers to as function values). Reading a global that is initialized later, or the global itself, is a
compile error that labels both globals with their places in the order and the read:

```text
error: the initializer of `total` reads `parts`, which is initialized after it
note: `total` is initialized 1st among the run-time initializers
note: `parts` is initialized 2nd among the run-time initializers
note: `parts` is read here, in `sum_parts`
hint: declare `parts` before `total`, or compute the value without reading `parts`
```

In particular, the initializer of a shared global cannot read a `@tls` global (``the initializer of `total` reads
the `@tls` global `factor`, which is initialized after it``). A context started by an initializer runs on a thread
of its own, which initializes its `@tls` globals first: the context may read them, but not the global whose
initializer is still running or the globals after it. The initializer of a `@tls` global must not start a context
at all, also not through the functions it calls: the context's thread would run the same initializer again, and
start another context, without end (``the initializer of the `@tls` global `worker_id` starts a context``).

## Program initialization and end

The constant initializers that the compiler folds are part of the program; the others run in the order above
when the program starts, before any other code: the shared globals, then the main thread's `@tls` globals. Then
`main` is called. A context's thread initializes its `@tls` globals before it runs the context's code.

When a thread ends (the code of a context has finished, or `main` has returned), its `@tls` globals are destroyed
in the reverse initialization order. After `main` returns (all contexts have been joined by then: promises are
linear and no global may hold one) and the main thread's `@tls` globals are destroyed, the shared globals are
destroyed in the reverse initialization order, running the destructors of the objects they own. The types of all
globals must therefore be affine: a global holding linear values (for example `[Conn]` of a linear `Conn`) is a
compile error, since nothing could prove that the program consumed them (see
[Arrays of linear elements](../ownership/lifecycle.md#arrays-of-linear-elements)):

```text
error: the `@tls` global `conn` of type `?Conn` cannot be destroyed when its thread ends
```

*Implementation note.* A `@tls` global is C `_Thread_local` storage. The generated `main` registers the functions
initializing and destroying the `@tls` globals with the runtime, which runs them at the start and end of the thread
of every context; the main thread runs them around `main`. A context's thread is started for the context and ends
with it, so the `@tls` globals have exactly the lifetime of the context's code.
