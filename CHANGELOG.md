# Changelog

All notable changes to oof and its compiler. The project follows [semantic versioning](https://semver.org); while
the version is 0.x, the language may change incompatibly between versions.

## 0.0.8 — 2026-12-20

The standard library. oof now ships `liboof`: the system abstraction layer `sal` with a POSIX port for Linux and
macOS, the core library `cix` (numeric bounds, intrinsics, bit operations, atomics) and the hosted `std` with
console, files and paths, processes, environment, time, randomness, collections, hashing, text and networking. The
whole library is free of runtime checks and panics of its own, and a program contains and checks only the library
code it reaches. Around it the compiler gains wrapping and saturating operators, the capability attributes
`@nopanic`, `@noalloc` and `@nowait`, warnings, `@test` functions, stack checks, and a bounds analysis that proves
far more indexing in loops.

### Standard library (liboof)

- **Layout.** `liboof/` at the repository root is embedded into `oofc` at build time. It has three roots: `sal`
  (the system interface, implemented by a *port*; the port `posix` serves Linux and macOS and maps `errno` to
  portable error sets), `cix` (the core library: `num`, `int`, `signed`, `unsigned` and `float` bounds, `bits`,
  `arith`, `math`, `cmp`, `float`, `mem`, `atomic`, `volatile`, `hint`; `@intrinsic` declarations lowered to C
  builtins) and `std`. Ports are checked against the reference interface modules of `sal-api`.
- **`std` modules**: `io`, `fs` (with `std.fs.path`), `env`, `time`, `random`, `process`, `str`, `string`, `hash`,
  `collections` (`Map`, `Set`, `Deque`, `Heap`), `num`, `bits`, `math`, `mem`, `slice`, `atomic` and `net`.
  Examples are in `compiler/examples/liboof`, and the new standard library reference documents every module and
  public item; a test runs each of its examples and checks that every public item is described.
- **Methods of built-in types.** The library declares methods, associated functions and constants on numbers,
  `char`, text, slices and growable arrays (`s.trim()`, `parts.join(", ")`, `a.sort()`, `u32::parse("42")`,
  `u32::MAX`, `x.checked_add(y)`); the free functions they replace are gone. The modules that declare them are in the
  prelude, so they need no `use`. Ordered copy types have `max`, `min` and `clamp`; growable arrays `clear()` and
  `swap_remove(i)`; slices `get(i)` and `get_mut(i)` returning optional links instead of panicking.
- **Files and paths.** `std.path` is now `std.fs.path` with the borrowed path type `Path` (an `@implicit ext []char`
  that text converts to): `p.read_text()`, `p.exists()`, `p.join("x")`, `p.read_dir()` with `DirEntry` and its kind,
  `p.create_dir_all()`, `p.remove_dir_all()` (by directory handles, safe against the symbolic-link race),
  `p.copy(to)` (in the kernel where it can), `p.hard_link_to(t)`, symbolic links, permissions and `canonicalize`.
  `File` has positional I/O (`read_at`, `write_at`), `position`, `set_len`, `sync_data`, `metadata`,
  `set_permissions` and `try_clone`; `fs::OpenOptions()` opens files in any mode.
- **Streams.** `std.io` has the traits `Read` and `Write` (implemented by files, the console, TCP and Unix
  streams) and buffered `BufReader` and `BufWriter`; `io::eprint` and `io::eprintln` write to standard error.
- **Processes.** A `Command` builder starts programs (`posix_spawn`), with pipes, exit status and `output()`, which
  reads standard output and standard error without blocking; a `Child` is linear and must be waited for.
  `@entry_hook` lets a module run code at program start (`sal.env` receives the arguments through it).
- **Networking.** `std.net`: IPv4, IPv6 and socket addresses, TCP and UDP sockets, Unix domain sockets, name
  resolution and a `PollSet`, on Linux and macOS; a write to a closed peer fails instead of raising `SIGPIPE`.
- **Time.** Sleeping is a method of `Duration`: `Duration::from_millis(20).sleep()`.
- The runtime `oofrt` runs on the SAL port: it allocates, prints panics, starts threads and waits (futex on Linux,
  `os_sync_wait_on_address` or `__ulock_wait` on macOS) through it; thread-local storage is part of the port.

### Language

- **Wrapping and saturating operators** `+%`, `-%`, `*%`, `+|`, `-|`: they never panic and add no report entry.
- **Capability attributes** `@nopanic`, `@noalloc` and `@nowait` on functions and function types, checked through
  the call graph; `--report=panics`, `allocs` and `waits` list the sites. liboof's core modules declare them.
- **`@test` functions**, run by `oofc test` and `poof test`, each in its own process; normal builds leave them out.
- **Warnings** for unused variables, unneeded `mut`, unused imports and private items and unreachable code,
  silenced with `_` or `@allow`; `--warnings=error` fails the build. Constant arithmetic that always fails
  (overflow, division by zero, out-of-range shifts) is an error.
- **Implicit conversions to growable arrays**: where `[T]` is expected, arrays `[T; N]`, links to arrays of copy
  values (string literals included) and f-strings convert to a new growable array. The conversion allocates and is
  reported by `--report=allocs`.
- **Collection literals**: `Set[u8] s = [1, 2]`, `Map m = [(0, "a")]` through the collection's `from_elements`; a
  local declaration may leave out the type arguments of a generic type when it has an initializer.
- **Associated constants** `pub T NAME = value` in impls, folded at compile time (usable in array lengths).
- Sequences compare element by element (`==`, `<` on arrays, slices and growable arrays), string literals are match
  patterns, and arrays, slices and growable arrays of formattable elements implement `Fmt`.
- The type `never` can be named (the return type of diverging functions such as `sal.rt::exit`), and `@noescape`
  marks foreign functions that do not keep their pointer arguments.
- A private `use` no longer exports the imported name from the module.

### Memory safety

- **Stack checks.** Recursion without a proven depth gets a reported stack check (`P`), destructors that destroy
  what runs them again included; `--static-stack` makes them errors. With GCC the build proves a stack bound for
  `main` and every context and sizes context stacks by it.
- Recursive structures are destroyed, released and checked with a work list instead of recursion, so lists and
  trees with millions of nodes no longer overflow the stack.
- Values that carry links are counted by the types of the links they hold; ownership checks of moves within one
  storage root are proven; links to objects that a function hands to its caller are lodged in it, so linking first
  and moving the object in afterwards needs no end-of-scope check.
- The bindings of a held view may be passed to callees; payload fields an arm copies are copied before it holds its
  views, and `mut` bindings of copy payloads matched through a mutable link change the value in place.
- **Check subsumption**: an access check or bounds check that an earlier passed check of the same storage, index and
  length covers is erased, and the report names the covering check.
- **Bounds analysis.** Lengths survive calls that cannot resize an array (a per-function resize summary), operations
  that cannot change them, writes of links through links and the destruction of the array; the length of a
  growable array is known from the pushes that built it; midpoints, remainders, casts, signed counters, both parts of
  conjunctions and disjunctions, equalities, equal indices, recomputed values and constant globals are understood;
  and loop heads keep the order facts a loop body preserves, so insertion sort, binary search, reverse iteration and
  heap sift loops need no bounds check. Callers' preconditions use the same length rules.
- Shifts by amounts proven in range are unchecked.
- The report names what would prove a remaining bounds check (a precondition, a loop bound, binding an index once,
  a test or `get`), with a quick fix in the editor, and words each access check after what holds the view.
- Fields of new objects are known to be `none`, so storing into them destroys nothing.

### Concurrency (preview)

- Lock blocks that nothing can run at the same time take no lock; `smu` locks are fair; joins are cancellation
  points. Nested lock blocks are allowed in a lock order inferred from the program (a cycle is a compile error);
  single-access lock blocks are lowered atomically by default (`--no-atomic-locks` keeps real locks).
- `smu` locals no longer get a blanket lifetime check, and a local whose links stay inside its own heap is proven
  isolated when it moves into a context.

### Tooling

- The language server opens library sources for go to definition, references and hover (read-only copies in the
  cache directory), renders signatures and doc comments on demand and colours names in f-string holes as code.
- Only the library bodies a program reaches are checked and emitted; library modules are parsed once per process
  and in parallel, so an empty program checks in a few milliseconds.
- Diagnostics: index panics show index and length, a trait method that is not in scope names the trait to import
  (with a fix), a call through a module that is not imported offers the `use`, a forgotten linear library value
  names its public consumers, and a linear value lost on an error exit explains how to consume it first.

### Fixed

- A use-after-free in optimized builds when a function was given a link to storage and, in another argument or in
  that storage itself, a link back into the same storage (`work(&mut room, &mut player)` with `player.here` linking
  to `room`; a list node whose `prev` links back to the head it is reached from): the function could destroy an
  object there through the second link while a link still pointed to it, and the lifetime check was removed.
- A use-after-free in optimized builds when a function was given a link into an object and, in another argument, a
  value holding a link to the storage around it (`rearrange(g, &mut player)`): the function could move the target
  of another link below the target of `g`, and the lifetime check of a later destruction through `g` was removed.
  A program where the first link is used afterwards is rejected now.
- A use-after-free in optimized builds when a function moved an owned value between two places it reached only
  through links stored behind a parameter (`h.to.next = replace(&mut h.from.next, none)`, also in a destructor or
  with the holder passed by value): a link into the moved object was not seen where its new owner was destroyed,
  and the lifetime check there was removed.
- A use-after-free in optimized builds when a function stored a link behind one argument and read it back through
  another one that reaches the same storage (`&mut shelf` passed twice, a desk that links to the shelf, or a link
  to the shelf the function stored itself): the caller looked for what the function finds there in its storage as
  it was before the call, so an item moved through such a link, or a link returned or stored from it, could
  dangle without a lifetime check. The caller now resolves the call in its storage with every link the function
  may store there, and keeps the checks on regions it reaches only through those links.
- `if some(h) = f()` released a counted link of the payload twice.
- A link to `p.n` kept its target after `p` was assigned, so an untrue precondition could be accepted.
- A use-after-free in optimized builds when a callee moved an owner into storage reached only through a link its
  callers stored.
- Writes to the storage that holds a value matched in place were not checked.
- `sizeof` of structs and other layout-dependent types was 0.
- The conditions and bounds analyses depended on hash order; retains read by a remaining isolation check were
  erased in optimized builds.
- A write to a variable kept the facts read through a link that may point to it when the link's target was not known
  to the compiler (`r := f(&x)`, then `x = 0`, `x -= 1` or `x = *r + 1`), and an in-place `x -= 1` also kept the facts
  about overlapping places (`a[0]` after `a[i] -= 1`): the default build could remove a division or bounds check that
  was needed (division by zero, a read past the end), and an untrue precondition could be accepted.
- With a negation `b = !t` where `t` compared the old value of `b`, the analysis derived a contradiction, so an
  untrue precondition could be accepted.
- A write through a `[]mut` slice of a fixed array, or a call given such a slice, kept the facts about the array's
  elements, so an untrue precondition could be accepted (a read out of bounds even with `--hbc=full`).
- A write to a variable kept the facts that an optional reached through a link to it was `none`. A later store
  through the link destroyed the old value without its lifetime check (a use-after-free in the default build).
- A value that a call returned from the storage of its link argument, or that a callee stored somewhere else, counted
  as storage nothing links into. Its destruction lost its lifetime check while a link still pointed into it (a
  use-after-free in the default build).
- A link was not counted across a call that moved its target into a task, and the links a task is started with stayed
  uncounted until the task ran. The isolation and lifetime checks passed, and the task or the code that started it
  used freed memory.
- Accesses through a `lock` binding that crossed an owner or another link into a different root were not checked
  against the views held on that root, in any mode.
- A link copied at its last use was released before its copy was counted. A lifetime check on another thread could
  then destroy an `smu` object that the copy still linked to.
- A value read through a raw pointer cast to another type (`(&mut x as #mut A) as #mut B`) kept its facts across a
  direct write to the variable it points to, so an untrue precondition could be accepted.
- A link to a `smu` variable did not count against the variable: when the link outlived the variable, its lifetime
  check passed and the link dangled (a use of freed stack memory in the default build), and a link released before
  the variable ended made the check fail.

### Migration from 0.0.7

- `std.path` is `std.fs.path`; free functions of `std` such as `cmp::max`, `time::sleep`, `fs::read_to_end`,
  `fs::write_all` and `io::read_line` are replaced by methods (`a.max(b)`, `d.sleep()`, the `Read`/`Write` trait
  methods, `io::stdin().read_line(&mut line)`).
- Unused code is now reported with warnings; prefix intentionally unused names with `_` or use `@allow`.

## 0.0.7 — 2026-12-13

A larger language, fewer runtime checks and a report that explains itself. Values are printed with f-strings,
structs and enums are affine by default (`@copy` and `@linear` declare the other kinds), tuples, type aliases and
`ext` types over any type join the language, and parameters and variables may carry conditions that the compiler
proves at compile time. Links that no check counts become plain pointers, returning a link into the own frame and
destroying a value that a stored link definitely survives are compile errors, and the report lists each remaining
check once, with the bookkeeping it needs, in complete sentences.

### Language

- **f-strings.** `f"x = {x:>8}"` holds expressions with optional format specifications
  (`[[fill]align][0][width][.precision][x|X|o|b]`). `io::print` and `io::println` take one f-string or value; values
  other than numbers, `u1`, `char` and strings are written by their `Fmt::fmt` (trait `std.fmt::Fmt`), and
  `.to_str()` collects an f-string into text. The `%` form of printing is an error with a fix that writes the
  f-string; `{v:#}` is the alternate form.
- **Affine by default.** A struct or enum without attribute is affine: it is destroyed implicitly, field by field or
  by an `@implicit pub` destructor. `@copy` declares a copy type, `@linear` a linear one (explicit, private
  destructor). The prefixes `copy struct` / `copy enum` and the attribute `@affine` are errors with fixes; `copy` and
  `linear` are ordinary identifiers.
- **Tuples** `(A, B, ..)`: values `(1, 'a')`, elements `t.0`, unpacking `a, b := t`, tuple patterns in `match`, `if`,
  `while` and `for`, and functions returning several values. A tuple is copy if all its elements are, linear if one
  is, affine otherwise; tuples implement `Fmt`, `Eq` and `Clone` element by element.
- **Conditions on parameters and variables.** `T name: cond` on a parameter is a precondition that every call must
  establish (also through function pointers whose type has it); `T x: cond = init` on a local, global or `smu`
  variable is an invariant checked after every write. Both are proven at compile time from the facts at the call or
  write (tests, copies, lengths, the caller's own preconditions); an unproven condition is an error that offers
  `assume` or a guarding `if`. Conditions are facts afterwards, so they remove division and bounds checks.
- **Type aliases** `use T as Name` for any type expression, also with parameters (`use [T] as List[T]`); diagnostics
  and hover show types under their alias names.
- **`ext` types for any type expression**: `ext <type> as Name[params]` creates a nominal type with the
  representation of its type, converting as its attribute allows. The keyword `extend` is now `ext`.
- **Impl headers introduce their type parameters**: `impl Vector[T: Copy]` replaces `impl[T: Copy] Vector[T]`, and
  impls may cover only some instances of a generic type (`impl Node[u32]`, `impl Pair[T, u8]`). Type arguments may be
  written on the type in paths: `Vector[u8]::empty()`.
- **Membership operators** `x in c` and `x !in c` for ranges, arrays, slices and growable arrays and through a
  `contains` method.
- **Unpacking through a link**: `x, y := &p` binds links to the fields of `p` (`&mut` links through `&mut p`).
- **Derived traits**: `@impl(Clone, Fmt, Eq)` works on enums too, `@impl(Eq)` on structs; a derived `Fmt` writes
  optionals as `none` / `some(..)`, owners as their targets and link fields shallowly (`&Node`). Every error set
  implements `Fmt`. `@impl(Clone)` is rejected on types with fields that hold links or slices.
- **String literals** have the type `&[char; N]` and convert to `[]char` where a slice is expected; a literal casts to
  a pointer to its first element (`"hi" as #char`).
- **Raw pointers**: `as` between any raw pointer types, `p[i]` is the address `p + i`, and `*p = v` only writes (the
  memory behind a raw pointer may be uninitialized). **Owning raw pointers** `#own T` are linear: they must be passed
  on, stored, freed or given up with `ignore(p)`. The prefix `unsafe` covers the whole following expression.
- An `init` whose parameter types are the field types replaces the field-wise constructor.
- `oof::NAME!!` panics with any error name, also one no error set declares.
- Declarations may not reuse a visible name (no shadowing of parameters, locals or items).
- Attributes are checked against a table of the language's attributes: unknown attributes and attributes on items
  they do not apply to are errors with fixes; `@implicit_discardable` on constructors is rejected.

### Memory safety

- **Thin links.** Where no link of a target type can point into an object with a header, its links are plain C
  pointers without root word, retains or releases.
- **Returning a link into the function's own frame** is a compile error in every mode instead of a lifetime check
  that always fails.
- **Destroying a value that a stored link definitely survives** (`this.tail` pointing into a node that dies at the end
  of an `if`) is a compile error with a fix that binds by link.
- Calls through function pointers are devirtualized by the set of functions they may call, so every analysis (and
  the deadlock rule) follows them.
- Fewer lifetime checks on linked structures: links stored between the regions of several locals, owners moved into
  the callers' storage and returned owners are followed; destructions that no link reaches are proven even when
  the counts are kept for other checks; `unlinked(p.f)` asks only about what the field owns; a raw pointer that is
  only compared is no escape.
- A link created from a raw pointer (`&*p` in `unsafe`) is counted like every other link; converting a link to a raw
  pointer exposes its target (bookkeeping `l`).

### Concurrency (preview)

- The promise of a context that uses locals by link may be passed to a function that joins it, or collected in an
  array that a consuming `for` loop joins.
- A context that keeps no link it is given lends them to the holder of its promise until the join, so the locals it
  uses need no lifetime check after the join; context views that no check observes are erased.

### Report

- **Grouped by check**: each remaining check is reported once at its site, with the bookkeeping it needs as labelled
  locations; the headline says why the check is needed and the notes explain in complete sentences what is checked,
  what the compiler is missing to prove it and how to remove it. Links in temporaries are named by what they are
  passed to.
- Operations the program writes itself are no longer report entries or counted: the locks and views of `lock` blocks
  and in-place match arms, `assume` checks and the bookkeeping only they read, and `ignore`. `--report=all` (and
  `report = "all"` in `poof.toml`) lists them.

### Tooling

- **Language server**: completion of attributes after `@` and `@!`, of the traits in `@impl(`, of tuple elements
  and in f-string holes; move calls are offered on copy values and temporaries; `use` paths complete with the right
  separator; hover and signature help show aliases and conditions; attributes are one semantic token.
- **Editors**: the VS Code and Vim grammars highlight f-strings (holes as code), tuple types, attributes and
  conditions; `discard` and `unsafe` are coloured like control flow; VS Code auto-closes `f"`.
- The fuzzer generates preconditions and conditions on variables, tuples, graphs across arrays and function
  pointers, links compared as or created from raw pointers, and joins by a callee.
- Sanitized tests and the fuzzer run on macOS (without leak detection); a GCC 15 miscompilation at `-O1` is avoided
  by switching off its IPA mod/ref pass; extern functions are declared under a private C name, so they never clash
  with the C headers the runtime includes.

### Fixed

- A link created from a raw pointer was not counted, so destroying its target passed the lifetime check.
- `(..)` at the start of the line after a field access was parsed as a method call.
- Places behind optionals were printed with `!!` instead of `?!` in messages and the report.
- The tested value of `x in lo..hi` was offered in completion.

### Removed

- The `%` form of `io::print` / `io::println`.
- `@affine`, the prefixes `copy` / `linear` before `struct` and `enum`, and the keywords `extend` and `ignore`
  (`ignore` is a prelude function now).
- The report entry kind *leak* (`M`).

### Migration from 0.0.6

- `io::println("x = %", x)` → `io::println(f"x = {x}")` (the error's fix writes it).
- `copy struct P(..)` → `@copy struct P(..)`; a struct that must be consumed explicitly → `@linear struct`; remove
  `@affine` (now the default).
- `impl[T: B] Vector[T]` → `impl Vector[T: B]`; `extend` → `ext`.
- A local or parameter that reuses a visible name: rename it.
- A function returning a link into one of its locals: return the value or take a link parameter.
- `@impl(Clone)` on a type with link fields: implement `Clone` by hand.
- `*p = v` on a raw pointer no longer destroys the old value: move it out of `*p` first if it is initialized.

## 0.0.6 — 2026-12-08

Fewer runtime checks, more static guarantees, and an editor that writes code with you. Owners say whether their
target may change (`*T` / `*mut T`), the boolean type is `u1`, globals may be initialized at run time, and
`assume` with the memory predicates lets a program state what the compiler cannot prove. Links end at their last
use, the analysis follows links into heap storage owned by locals, and several runtime checks became compile-time
obligations, which removes the check kinds `I` and `E`. The language server completes, renames and fixes code, and
the new build tool `poof` builds projects. Structs and enums are still linear by default in this version.

### Language

- **Owner mutability.** `*T` owns a read-only target, `*mut T` a mutable one; the `mut` of the place holding the
  owner only allows reassigning it. `new` creates a `*mut T`, which converts implicitly to `*T` (also `?*mut T` to
  `?*T`), never back; inside other types the owner types must match exactly. Freezing is deep and permanent:
  everything reached through a read-only owner or an immutable link is read-only, also through the `&mut` links and
  `[]mut` slices stored there, and parts moved out of a frozen value keep the frozen type.
- **`u1`** is the boolean type (the one-bit type next to `u0`): the type of `true`, `false`, comparisons and
  conditions.
- **Move calls** `x->f(..)` call an associated function whose first parameter is `Self`, moving `x` into it:
  `p->join()` is `Promise::join(p)`, `x->drop()` is `T::drop(x)`. `->` is a token now.
- **`for` binders.** `for &x in v` and `for &mut x in v` link to the elements; `for x in v` copies copy elements
  and leaves `v` usable, and otherwise consumes an owning container, moving each element into `x`. Slices yield
  copies of copy elements, their move elements can only be linked. Leaving a loop over linear elements early is an
  error.
- **Run-time initializers for all globals.** A global may have any initializer (calls, `new`, buffer literals,
  lambdas). The initializers run before `main` in a defined order (constant ones first, then module by module, a
  module after the modules it uses, in declaration order; `@tls` globals after the shared ones), and reading a
  global before its initialization is an error. All globals are destroyed in the reverse order after `main`, so
  their types must be affine, except for the linear globals below.
- **`@tls` globals are thread-local**: every thread (the main thread and the thread of every context) initializes
  and destroys its own copy.
- **Linear globals** are allowed if their type can hold nothing (`?T`, `[T]`) and the program provably empties them
  before their thread ends.
- **`assume cond`** checks a side-effect-free condition at run time (the new check `S`) and is a fact for the
  analyses afterwards. The **memory predicates** `unlinked(p)`, `owns(..)`, `unviewed(p)` and `unlocked` ask
  whether a lifetime, ownership, access or deadlock check would succeed now; `assume unlinked(x)` turns a check the
  compiler cannot prove into a stated one. `assume` is a keyword.
- **Unpacking skips the destructor.** Unpacking a struct, or binding an enum's payload by value, takes the value
  apart without running its destructor (every field must be visible; for an enum with a destructor, only inside
  its module). An `@implicit` destructor may unpack its receiver if no link can point into values of its type. An
  arm of a variant without payload consumes a linear enum.
- **Variants without their enum.** A single name in a pattern that is a variant of the matched enum matches it
  (`None =>`, `Some(v) =>`); where an enum is expected (returns, typed declarations, assignments, arguments,
  fields, elements) a variant may be written without its enum (`OK(x)` for a `Result[u32, u8]`).
- **Matching through a link binds in place**: `match &o { Some(p) => .. }` binds a move-type payload as the part in
  place, holding a view of the matched value for the arm; links into the payload must not outlive the arm.
- **Error sets list their ids in parentheses**: `errset IoErr(NOT_FOUND, DENIED)`.
- An unsuffixed integer literal where a float is expected must be exactly representable (`f32 a = 16777217` is an
  error with a fix); float literals beyond the range of `f32` are rejected.

### Memory safety

- **Links end at their last use** instead of at the end of their scope, so a destruction or move after the last use
  of a link needs no check. A link variable that is used after its target is destroyed or moved is a compile error
  (the alternative, `assume unlinked(..)`, keeps a runtime check).
- **Links into owned heap storage.** The analysis follows links into heap storage that a local owns through owners
  and growable arrays, and locals whose values hold links; destruction, relocation and isolation checks in storage
  that no link variable can still reach need no runtime check. Access checks are judged per storage root.
- **Static obligations instead of runtime checks:** the emptiness of a growable array of linear elements when it is
  destroyed (proven after consuming loops, `pop` loops, length tests, and across links until the next call; the
  check `E` is gone); moving a non-optional field out through a link and moving a field that a destructor reads are
  compile errors (the initialization check `I`, the bookkeeping `i` and the availability word of the object header
  are gone); calling a function that may wait (lock or join) inside a `lock` block is a compile error showing the
  calls down to the wait.
- Checks that an earlier `assume`, test of a memory predicate or successful check already established are proven;
  destroying an optional known to be `none` needs no lifetime check.
- **Ownership checks (`O`)** of owners installed above or beside the place they were taken from are proven
  statically. `--ownership-repr=descent` checks by visiting the objects of the moved value and drops the ownership
  bookkeeping; `--ownership-repr=interleaved` combines both walks.
- **Strict mode** (`--strict`, `@strict`): every runtime check the compiler would insert is an error (bounds
  checks excepted), but `assume` statements are allowed, so every remaining check is written in the source. Static
  mode now forbids `assume` too.
- The report kind of `unsafe` contexts is called *unsafe* (was *assumption*); the checks of `assume` are listed as
  *check (assumed)*; the reason *unused link* is gone.

### Tooling

- **Language server**: requests are answered from the front end while hybrid borrow checking runs in the background
  (a hover after an edit takes ~75 ms instead of ~380 ms on a 15k-line program); completion (names in scope, members
  after `.`, items after `::`, variants in patterns, error ids after `oof::`, modules and items in `use`, consuming
  functions as `->name`); signature help; rename across the modules of a program; semantic tokens; the mechanical
  fixes of diagnostics as quick fixes (also "remove the proven `assume`" and "insert the `assume`" of strict mode).
- **`poof`**, the build tool (`tools/poof`): `poof.toml` with the compiler settings and named modes (`dev`,
  `release`, user modes), `poof new`, `init`, `build`, `run`, `check`, `report` and `clean`; errors in `poof.toml`
  are rendered like compiler diagnostics.
- **Vim and Neovim extension** (`tools/vim-extension`): syntax colouring, indentation, and the language server via
  Neovim LSP or vim-lsp.
- The VS Code grammar covers the whole language (generated by `scripts/build-grammar.js`), with a showcase sample;
  semantic tokens no longer colour every keyword as control flow.
- Diagnostics: the root module is named after its file (`main`, not `src`); linearity errors name the generic
  declaration and the actual variable; scope-end checks point at the closing brace and name the temporaries.
- The fuzzer generates consuming and linking loops, contexts, `replace`/`swap`, globals, links stored in values and
  `assume` statements.

### Fixed

- Leaving a consuming loop by `return` or a thrown error destroyed the elements not reached yet twice.
- `None` in a pattern bound a new variable that matched every value.
- Moving the receiver of an `@implicit` destructor destroyed its parts twice; moving a payload out of an enum with
  an implicit destructor skipped the destructor; binding a payload by value outside an enum's module skipped its
  private destructor.
- Converting a link to a raw pointer (`&mut x as #mut i32`) never released the link's count, so destroying `x`
  failed its lifetime check.
- An integer literal assigned to a float type was rounded silently.
- The relocation check of `push` under a definite link was refuted, although a push relocates only when the array
  is full.
- The isolation check of a value that owns no object passed a null array to `qsort` (undefined behaviour).
- A lifetime check at the end of a scope was located at the whole block, so editors underlined the entire body.

### Removed

- `bool` (an unknown name now; the error offers `u1`).
- The check kinds `I` (initialization) and `E` (emptiness), the bookkeeping `i` and the report reason *unused link*.
- Braces around the ids of error sets (reported with a fix, still parsed).

### Migration from 0.0.5

- `bool` → `u1`.
- Owners whose target is changed (fields written, `&mut` links taken, mutating methods called through them) become
  `*mut T`, also in fields and parameters (`?*Node next` → `?*mut Node next`); `*T` targets are read-only.
- `errset E { A, B }` → `errset E(A, B)`.
- `for x in v` over a growable array of move elements consumes `v`: write `for &x in v` or `for &mut x in v` to keep
  it.
- A non-optional field moved out through a link: declare it optional and take it, or use `replace` / `swap`. A move
  of a field that the destructor reads: unpack the whole value instead.
- A growable array of linear elements that the compiler cannot prove empty where it is destroyed: empty it (a
  consuming `for`, `pop` until empty) or state `assume a.len == 0`.
- A link variable used after the destruction or move of its target: use the link before, keep the target alive, or
  write `assume unlinked(..)` before the destruction.
- A call of a function that may wait inside a `lock` block: move it out of the block.
- A global with a non-constant initializer needs an affine type (or must be a linear global that the program
  empties); a `@tls` global is now per thread.
- `assume` is a keyword, and `a->b` is the move call, no longer `a - >b`.

## 0.0.5 — 2026-11-27

Linear types and navigation: structs and enums are move types that must be consumed explicitly unless declared
`copy` or `@affine`, and `class` is gone. The language server answers hover and navigation requests, also for
half-written code, and every error explains its reason, shows the locations involved and gives a hint.

### Language

- A `struct` or `enum` without modifier is a move type and *linear*: the compiler provides an explicit, private,
  field-wise destructor, and every value must be consumed on every path (`T::drop(x)` inside the declaring module,
  a consuming function, or a move). Going out of scope, `discard` and overwriting such a value are errors.
- `copy struct` / `copy enum` declare copy types (copy fields and payloads only, no destructor); `copy` is a
  contextual keyword.
- `@affine` makes a struct or enum affine everywhere: if all its fields are affine, the compiler provides an
  implicit public destructor; otherwise a written `@implicit pub u0 drop(Self self)` must consume the linear fields.
  Type parameters of such a type are implicitly bounded by the new prelude trait `Affine`.
- Destructors are explicit unless marked `@implicit`; a private `@implicit` destructor makes the type affine inside
  its module only. An implicit destructor may take optional fields out of its receiver.
- Enum variants are listed in parentheses like struct fields: `copy enum Color(Red, Green, Blue)`,
  `enum Shape(Circle(f32 r), Rect(f32 w, f32 h))`. The brace form is reported with a fix and still parsed.
- A `context` captures the copy-typed locals it uses by value, also where it only reads them, so a promise such as
  that of `Promise[u0] worker(u8 id) { context { .. id .. } }` may be returned. Writing such a captured copy inside
  the context is an error; explicit links (`&x`, `&mut x`, `with`, `lock`, `for v in &x`) keep the structured rule.

### Tooling

- Language server: hover (the declaration of the name under the cursor in source syntax, its doc comment, and the
  report entry of a remaining runtime check), go to definition, find references across the modules of a program,
  and document symbols (the outline). The compiler builds a definition/reference table after type checking for
  this, also for programs with errors.
- Half-written code: the parser resumes at the next statement or item after a syntax error, a block that is not
  closed yet ends before the next item, and a program with syntax errors is still type-checked, so the errors of
  the intact items are shown (in the editor and by `oofc check` / `oofc build`).
- Every diagnostic of the lexer, parser, resolver, type checker, hybrid borrow checking and static mode says why
  the code is rejected, labels every location it talks about (the move, the link, the lock, the declaration, the
  source of an expected type, the branches of a mismatch, ...) and gives a hint how to fix it; misspelled names
  get suggestions.
- The VS Code grammar highlights the `copy` modifier.

### Fixed

- `swap` of two owners generated C code that did not compile.
- Overwriting an owner in a heap place checked the ownership of the install before the old value was destroyed, so
  an ownership cycle closed by moves in the old value's destructor went undetected; the check now runs after the
  destruction.

### Removed

- `class` (reported with a fix: write `struct`, or `@affine struct` if values may go out of scope) and the
  `@explicit` attribute on destructors (explicit is the default).

### Migration from 0.0.4

- `class C(..)` → `@affine struct C(..)` (or `struct C(..)` if every value must be consumed explicitly);
  `struct S(..)` → `copy struct S(..)`; `enum E { .. }` → `copy enum E(..)` for copy enums, `@affine enum E(..)`
  for enums with move payloads; `@explicit u0 drop(..)` → `u0 drop(..)`; an implicit destructor is written
  `@implicit pub u0 drop(..)`.

## 0.0.4 — 2026-11-26

Editor support and readable diagnostics: a language server shows errors and every remaining runtime check while
you type, and the command line prints diagnostics with source excerpts. The legacy mini-oof compiler is gone.

### Tooling

- Language server `oofc lsp` (Language Server Protocol on stdin/stdout): checks the open files on every change,
  including unsaved ones, and shows the errors and warnings of the compiler and, once a program has no errors,
  every runtime check that hybrid borrow checking could not remove, as a note at its site with its reasons and the
  hints how to make it static. A function without such notes performs no runtime checks.
- VS Code extension in `tools/vsc-extension` (moved from `tools/vsce`): colours `.oof` files and starts the
  language server (setting `oof.server.path`); the language id is `oof`, `.moof` files are no longer associated.
- Diagnostics and the text report are printed with source excerpts: the primary location and every labelled
  location underlined, notes, and hints as help. `--diagnostics=plain` keeps the one-line form
  `file:line:col: error: message`; `--color=auto|always|never` controls colours (`auto` honours `NO_COLOR`).
- A rejected implicit numeric conversion explains why it is not lossless (sign, width, precision, fraction) and how
  to convert explicitly with `as`; integer to floating point mismatches show the table of implicit conversions.
- `--no-cycle-checks` removes the ownership cycle checks and the bookkeeping only they need; ownership cycles are
  then not detected and leak. The report and its summary state how many checks were disabled.
- The crate is renamed to `oof`, the executable to `oofc`; `oofc` without `build`, `check` or `lsp` prints the
  usage.

### Removed

- The legacy mini-oof pipeline (front end and static place analysis for `.moof` files), its tests and command
  line, and the dependencies only it used (clap, toml, lalrpop); the old mini-oof documents in `docs/`.

### Documentation

- The documentation is split into three books: the language reference (`docs/language-reference`, formerly
  `docs/book`), the compiler reference (`docs/compiler-reference`: commands, options, diagnostics, environment
  variables, editor support) and the standard library reference (`docs/stdlib-reference`: the prelude, `std.cmp`,
  `std.io`, built-in types).

## 0.0.3 — 2026-11-23

Fewer runtime checks and smaller heap objects: overflow checks the compiler can prove unnecessary are removed, and
heap objects carry only the header fields the program uses.

### Optimizations (optimized mode, the default)

- Integer range analysis: additions, subtractions and multiplications of integer locals that cannot overflow are
  compiled without overflow check. The analysis follows conditions (`&&`, `||`, comparisons between variables),
  loops (widening to the constants the loop compares with), right shifts, the results of functions, and the ranges
  that fields of a type always keep.
- Loop versioning: an innermost `for i in lo..hi` loop whose unsigned index arithmetic grows with `i` is guarded
  by one test before the loop; when the test passes, a copy of the loop without those overflow checks and without
  the bounds checks they prove runs (matmul 1.70× → 1.19× of C, strproc 1.22× → 1.15×).
- Header elision: a heap object whose type is never linked, viewed, re-parented or moved through a link is
  allocated without header; other objects get only the header fields in use, from zero to four words
  (binarytrees 1.38× → 1.10× of C).

## 0.0.2 — 2026-11-22

Expression-oriented control flow, lambdas and constructors; several syntax changes decided after 0.0.1.

### Language

- Lambdas `(params) => body`: parameter types come from the expected function type and may be omitted there, the
  return type is the expected one or inferred from the body; lambdas capture nothing. (0.0.1 parsed the older
  `fn R (params) { .. }` form but rejected every lambda; that form is removed.)
- A `for` loop whose body has a value collects the values: into an array `[T; N]` when the number of iterations is
  known at compile time, otherwise into a growable array `[T]`; an `if` without `else` whose block has a value is an
  optional `?T`, and a collecting loop drops its `none`s.
- User-defined constructors `Self init(..)` (overloadable, may fail), called as `T(..)` or `new T(..)`; the
  field-wise constructor `Self(..)` is public iff the type and all its fields are public. `@pub_init` is removed.
- Explicit type arguments are written directly after the name: `max[u32](7, 90)`, `Pair[u8, bool](..)`,
  `v.map[u32](f)` (no `::`).
- Global variables are declared without `static`: `u32 MAX = 10`, `smu i64 total = 0`. `static` is reserved and
  reported with a hint.
- Unwrapping an optional is written `opt?!`; `!!` only aborts on the error of a fallible call.
- `@discardable` is renamed `@implicit_discardable`: every result can be discarded explicitly with `discard`; the
  attribute only allows discarding it implicitly with `;`.

### Hybrid borrow checking

- Bounds facts of temporaries survive their last use, which proves bounds checks in loops such as
  `while i < this.observers.len { this.observers[i] }` (six more benchmark sites proven).

### Runtime

- Growable arrays grow with `realloc` (graph benchmark 2.67× → 1.97× of C, parser 1.54× → 1.14×).

### Migration from 0.0.1

- `static T x = v` → `T x = v`; `opt!!` on optionals → `opt?!`; `f::[T](..)` → `f[T](..)`;
  `@pub_init` → make the fields public or write a public `init`; `@discardable` → `@implicit_discardable`.

## 0.0.1 — 2026-11-20

The first release of the new multi-pass compiler: the sequential core of oof with hybrid borrow checking.

### Language

- Structs (always copy) and classes (move semantics), enums with tuple and record variants, field lists in
  parentheses (`struct Point(u32 x, u32 y)`); `@impl(Clone, ...)` for compiler-implemented traits.
- Owners `*T`, links `&T` / `&mut T` without lifetime annotations, optionals `?T`, implicit moves.
- Arrays `[T; N]`, slices `[]T` / `[]mut T`, growable arrays `[T]`, slicing by range (`a[1..]`, `a[3..5]`).
- Control flow, `match` with guards and exhaustiveness checking, loops with `break` / `continue`.
- Error sets (`!E`, `catch`, `!`, `!!`), traits with provided functions, generics with bounds, modules, globals,
  `unsafe` blocks and C interop.

### Hybrid borrow checking

- Every lifetime, ownership, access, bounds and emptiness rule is enforced by a runtime check where the compiler
  cannot decide it statically; the analysis proves checks (erased), refutes them (compile errors) or keeps them.
- The instrumentation report (`--report`, `--report=json`) lists every remaining runtime operation with its
  location, reason and a hint how to make it static, plus the assumptions of unsafe code.
- Static mode: `@static` on items, `--static` / `--static=bounds` for the whole program turn remaining checks into
  errors.
- `--hbc=full` keeps every runtime operation (reference mode for differential testing).
- Growable arrays: `push` (when it reallocates) and `pop` check that no link or slice still reaches the buffer
  (`R`).
- Validation: unit tests, 177 end-to-end programs and a differential fuzzer (optimized vs. `--hbc=full`, with
  sanitizers); the findings of the fuzzer and of a review of the analyses are fixed.

### Compiler

- Passes: lexer, parser, resolver, type checker, monomorphization, MIR construction with drop elaboration, hybrid
  borrow checking, report, C code generation; the C runtime `oofrt`.
- Command line: `build <file> -o <out>` and `check <file>`; `--ownership-repr=parent|label` selects the runtime
  representation of the ownership forest.
- End-to-end test programs (run in both modes and both ownership representations) and a soundness fuzzer
  (`compiler/fuzz`) with differential and sanitizer oracles.

### Not yet supported

- Lambdas: the compiler rejects them; arrow lambdas come in 0.0.2.

### Preview

- Concurrency: `context` blocks yielding promises, shared-mutable (`smu`) variables, `lock` blocks with deadlock
  checks. The design is stabilised in 0.1.0.
