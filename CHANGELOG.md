# Changelog

All notable changes to oof and its compiler. The project follows [semantic versioning](https://semver.org); while
the version is 0.x, the language may change incompatibly between versions.

## Preview (unreleased, branch `preview`)

A snapshot of the work towards 0.0.6–0.0.9 for trying it out; see the language reference for the details marked
"since 0.0.6" to "since 0.0.9". Install with `tools/install/install.sh`.

- A precondition whose values are all constants is computed while the program is compiled, also if it calls functions with
  loops. If it is true, nothing is checked at run time; if it is false, the program does not compile: with
  `u0 set_port([]char text: is_number(text))`, `set_port("80a")` is an error.
- `std.regex`: regular expressions. `Regex(r"(?<year>\d{4})-\d\d")` with `matches`, `find`, `find_all`, `captures`, `replace_all`
  and `split`. A search takes time proportional to the length of the text, whatever the pattern is. A wrong constant pattern is a
  compile error; `Regex::parse` reads patterns that come from outside and says what is wrong with them.
- `IpAddr("127.0.0.1")` in `std.net`: a constructor for a text that is an address. For a constant text, the compiler checks it.
- **Memory safety:** a task that starts in the guard of a `match` and links to the matched part no longer races with the
  other links to the matched value. Their number could get wrong, so that a correct program stopped with a lifetime check
  or a destroyed value was used.
- **Safety:** a floating point operation has the same result for the same arguments, whether the optimizer computes it or the
  processor. A condition such as `u32 at([]u32 xs, f64 x: idx(x) < xs.len)` is checked once at the call and not again in the
  function, but `idx` could have another result there: `mul_add` rounded once or twice, the sign of a NaN differed
  (`copy_sign`), and so could the last digit of `powi` and, on another computer than the one that built the program, of `sin`,
  `exp`, `pow` and the like. The same holds for functions of the C library declared `@pure` in `extern "C"`: `pow(2.0, y)` was
  replaced by `exp2(y)`. So safe code could read and write outside of arrays. NaN is always printed as `nan` now
  (never `-nan`), and `min` and `max` take -0.0 as smaller than 0.0. Every program and thread starts with the usual rounding
  mode, even if a library changed it before (`crtfastmath.o`).
- **Safety:** a `@pure` function, or one called in a condition, can no longer catch a failed allocation (`try_push`,
  `try_reserve`, `try_append`): its result depended on how much memory was left, so a condition could hold at the call and not
  in the function. Use `push`, which ends the program if no memory is left.
- **Breaking:** `mul_add` of `std.math` and `cix.float` is removed. Write `x.fma(b, c)` to round once, or `x * b + c` to round
  twice.
- **Breaking:** `cflags` in `poof.toml` and `OOFC_CFLAGS` accept only flags for clang that are known to keep floating point
  results exact, such as `-O3`, `-march=native`, `-g`, `-fsanitize=address`, `-I` and `-l`. Others, such as `-ffast-math`,
  `-Ofast`, and `-flto`, which hides the needed stack, are errors. The compiler reference lists the supported flags under `OOFC_CFLAGS`.
- The interpreter rounds only once when it converts a 64-bit integer to `f32`, like a built program.
- **Breaking:** a struct or enum without an attribute is a copy type if it can be one: all its fields (payloads) are copy types
  and it has no destructor. A generic type is one for the type arguments that allow it. Its values were moved before, so
  code that relied on "use of moved value" for tickets, tokens or handles made of numbers must declare them `@affine`. `@copy`
  still makes sure that a type is a copy type. A type with a field that gives write access (`&mut T`, `[]mut T`) or is a raw
  pointer (`#T`, `#mut T`), also as a type argument (`Pair[#mut u8]`), is only copied if it is declared `@copy`. An `impl Clone` for a type that is
  now copied is an error: remove it, or declare the type `@affine`. What else changes for a type that is now copied:
  - A move out of an optional leaves `none`, a copy does not: after `struct Job(u32 id)`, `job := this.pending` and
    `while some(job) = this.pending { .. }` no longer empty `this.pending`. Write `replace(&mut this.pending, none)`, or declare
    `Job` `@affine`.
  - The code of a task cannot change a captured variable of such a type: the task gets a copy.
  - A pattern gets a copy of a payload that it matches through a `&mut` link: write `Run(mut i)` instead of `Run(i)` to change
    the payload in place.
- New warning `inferred_copy` for code that loses a change, or repeats an effect, because a type is copied without being declared
  `@copy`: a function like `?Job mut.take() { this.pending }` that does not empty the place, a loop that leaves an iterator
  early and does not advance it, and a function that frees or closes what its argument stands for. `@copy` or `@affine` on the
  type settles it.
- New warnings: `unchanged_condition` for a loop such as
  `while some(job) = this.pending { .. }` that gets a copy and never changes the place, and
  `type_dependent_move` for generic code that empties an optional
  for some type arguments only. Changes to a copy that nothing reads (`mut p := points[0]; p.x = 5`,
  `for mut p in points { p.x = 5 }`) are reported as lost.
- **Breaking:** the random number generator `Rng` is `@affine`: passing it by value moves it, since a copy would give the same
  numbers again. Pass `&mut rng`.
- `@copy`, `@affine` and other attributes without arguments reject arguments: `@affine(4)` was accepted.
- `@affine` is back: the values of such a type are moved, even if all its fields could be copied, and destroyed implicitly. In
  the standard library, atomic integers and the iterators over links to maps, sets, queues and heaps are `@affine`.
- Errors about values that are moved, and about unmet `Copy` bounds, name the only field that prevents the type from being
  copied, or its `@affine`.
- `if some(mut e) = this.slot { e.count += 1 }` warns that the change is lost if `e` is a copy, too, not only if it was moved.
  Without `mut`, the error says how to change the value in place.
- The editor shows `inferred: @copy` above structs and enums that are copied without being declared `@copy`. A click writes the
  attribute.
- The editor checks the sources of the standard library as its modules: opening a file below `liboof/` of this repository
  no longer reports what only the library may do (methods of `[]T`, `@readonly`) or modules generated by the build.
- Fixed: the links in copied elements of a growable array were still counted after a `for` loop had consumed the array, so
  `discard` of their target panicked. A map literal with links in its values was enough: `Map[u32, &Leaf] m = [(1, &*leaf)]`.
- The compiler proves that more loops end: a counter in any part of the condition is enough
  (`while i < text.len && text[i] != ' ' { i += 1 }`), two numbers may move towards each other
  (`while lo < hi { lo += 1; hi -= 1 }`), and a step such as `i +%= 1` counts where it cannot overflow. All loops of the
  runtime written in oof are proven.
- A struct or an enum can be declared inside a struct, as the type of a field: `struct LexerErr(enum Kind(BAD, EOF) kind)`
  declares the type `LexerErr::Kind`.
- A variant can be named without its enum in the arguments of generic calls, too: `unwrap_or(NONE, 7)` for a parameter
  of the type `Opt[T]`. **Breaking:** if an item in scope has the same name, for example a global `NONE`, such an
  argument is ambiguous now, as it already was in all other calls. Write `Opt::NONE` for the variant, or rename the
  item.
- The elements of a tuple can have names: `(u32 quotient, u32 rest) divide(..)`, `(x: 1, y: 2)` and `p.x` next to `p.0`.
  Tuples with and without names convert into each other; `p as (u32 k, u32 r)` renames the elements by position.
- An extension type is called like a constructor to make a value: `fs::Path("a/b")`, `Meters(100)`, `Stack(numbers)`.
  This is the conversion with `as` and allowed where that is; `5 as Meters` works now, too. If the type is made from a
  struct or an enum, the call takes the arguments of its constructors, as before.
- Two variants of an enum with the same name are an error; only the first one could be named before.
- A type alias works wherever the name of its type does: after `use Pair[u32] as Two`, `Two(1, 2)` makes a pair, and
  after `use u32 as Word` there is `Word::MAX`. An `impl` can name its type by an alias, too. **Breaking:** if an alias
  sets only some of the type arguments (`use Gen[T, u8] as Half[T]`), `Half::of(a, b)` is an error, and
  `Half[u32]::of(a, b)` names all of them; before, the arguments of the alias were ignored.
- The initial value of a global is no longer computed by the compiler if it depends on the run of the program.
  `usize N = process::args().len` was always 0 and `u64 SEED = random::next()` the same number in every run; both are now
  computed when the program starts. The same holds for the environment, files, the clock, addresses and free memory.
  **Breaking:** where a constant is needed (`@const`, array lengths, const parameters, `assert` between items) and in
  generators for `@impl(..)`, such a value is an error now, which names the call.
- `poof fmt` has four more rules, all on by default (`ignore = ["block-lines"]` in `[fmt]` of `poof.toml` switches one
  off). `attribute-lines` puts the attributes of an item on the line above it. `struct-fields` puts every field of a struct
  with more than one field on a line of its own. `block-lines` puts the bodies of `if`, `else`, loops and `lock` that are
  statements on lines of their own; values such as `x := if a { b } else { c }` stay. `short-functions` writes a function
  with a body on one line in braces as a block of several lines, or with `style = "arrow"` as `u32 f() => e` if it has a
  value. `block-spacing` also puts an empty line above and below functions, types and other items of several lines.
- `poof fmt` can put the `{` of functions, `impl` blocks, `if`, loops and `match` on a line of its own: set
  `brace-style = "next-line"` in `[fmt]` of `poof.toml`. The default, `"same-line"`, keeps it at the end of the line above
  and now also moves a `{` or an `else` there that was written on a line of its own.
- `poof fmt` keeps the spaces in types such as `sync *T`; it wrote `sync * T`.
- `std.mem` has functions for the values in raw memory: `mem::put` stores one, `mem::take` moves it out, `mem::destroy`
  destroys it, and `mem::destroy_all` destroys several values that may link to each other. They do nothing for types like
  `u32`, so the `drop` of every container needs only one line: `unsafe mem::destroy_all(data, len)`. The page of
  `std.mem` in the standard library reference shows a complete `Vector[T]`.
- Links into a block of `sal.heap` are counted, also if the block is an arena of `u8` whose addresses are cast to other types.
  `mem::take` and `mem::destroy` panic if a link to the value still exists, `heap::realloc` and `heap::dealloc` if one into the
  block does. Until now, such a link could be used after the memory was freed.
  With `--metadata=header`, where these links are not counted, the use of `sal.heap` is an error.
- `drain` ends an array of linear values: `files->drain((f) => f->close())`. `Map`, `Set`, `Deque` and `Heap`
  have a `drain` too, but cannot hold linear values.
  `v->free()` ends an array that is empty, which the program checks where the compiler cannot prove it.
- A generic type or function that destroys values of a linear type argument is reported where the type is chosen
  (`Vector[File]`), no longer inside of its `drop`. So is a container whose `drop` frees a block of `sal.heap` without
  taking the values out.
- A destructor may take `self` apart (`data, len := self`) when a task uses a value of the type that it owns, or a local of the
  function that starts it. This was rejected as if another task could reach the value.
- A failed lifetime check inside of a library function names the line of the program that called the function. If it is about
  an element of a growable array, it also names the places where links to the elements are created.
- The `poof.toml` of a new project (`poof new`, `poof init`) contains the most important settings with their default values
  and a short explanation, so that they can be changed in place.
- Copying, appending and filling plain data is much faster: `copy`, `to_array`, `concat`, `append`, `try_append`,
  `copy_from`, `fill`, `new [x; n]` and loops of your own such as `for x in s => x`, `for x in s { v.push(x) }` and
  `for i in 0..a.len { a[i] = x }` run at the speed of `memcpy` and `memset`. A `push` that finds room no longer calls
  the runtime.
- The values of enum variants take helper attributes, like the fields of a struct: `Add(@arg(help = "the file") [char] path)`.
  Their generator already saw them as fields, but the compiler rejected the attribute with "`@arg` is not a capability of
  function types".
- Generators (`std.meta`) can read doc comments and default values. `doc` of a `Struct`, `Enum`, `Field` and `Variant` is the
  text of its `///` lines, and `default` of a `Field` is the code after `=`, or `none`.
- Variables and parameters in the code of a generator no longer clash with the names of the user. Until now, a parameter `out`
  in a template was an error if the user's module had a function `out`.
- An `impl` of a trait that the module names by its path (`impl shapes::Area for Square`) can call the trait's functions with
  `Self::f()`. Until now, this needed an import of the trait.
- `count[[?u8]](x)`: type arguments may contain a type such as `?T` or `[]T` at any depth.
- A method that reads a global set at program start, such as `u64 SEED = random::next()`, is `@pure` in a program with
  `@impl` of a library trait too, not only without one.
- Templates `code { .. }` can hold the arms of a `match`, fields, parameters and arguments, with a `,` after each, so that a
  generator can collect them in a loop.
- The condition of a parameter, variable or field cannot use the private functions, fields and constants of other modules.
- `cond` of a `Field` in `std.meta` is the condition of the field (`u32 hi: lo <= hi`), so that generated code can test it
  before it calls the constructor.
- A generator can have settings: its parameters after the description of the type, each with a default value. A type gives them
  after the name of the trait, `@impl(Serialize, Deserialize(allow_unknown_fields))`.
- A helper attribute may be declared for several traits: `pub attr(field) for Serialize, Deserialize field(..)`. The
  attribute then works on a type with `@impl` of one of them, and the generators of all of them read it.
- The parameters of helper attributes can have default values, `attr(field) for Serialize field(u1 skip = false)`. The name of
  a `u1` parameter alone means `true`: `@field(skip)`.
- `f32` and `f64` parameters of helper attributes and settings accept negative numbers: `ratio = -1.5`.
- Generators for types with several hundred fields are much faster, and a loop such as `arms = code { $arms .. }` no longer
  reaches the limit of steps.
- Imports and private items that only the templates `code { .. }` of a generator name are no longer reported as unused. This
  also holds for templates in the modules that the generator uses, as their names are looked up in its module.
- After an error that a generator reports, the compiler no longer reports each use of the missing implementation too
  ("cannot find function `Args::parse_or_exit`").
- A function of a trait can be called with the name of a built-in type, `u64::parse_value(text)` with `impl ArgValue for u64`.
  Until now, the compiler looked for a module `u64`.
- An error about a variable destroyed at the end of its scope no longer names `<error>`, a value that the compiler keeps
  for a `!!` in the scope, or "a temporary" that the variable takes its value from.
- Functions that run while the program is compiled, generators among them, can read all constants, not only integers and
  `char`s: texts (`[]char PREFIX = "get_"`), arrays and structs.
- The editor shows the doc comment of a field or variant with an attribute in front, and of an item whose doc comment stands
  after its attributes.
- The compiler computes the initial values of `u1` globals too, also with `@const` and if they call functions or compare
  values of your own types: `u1 URGENT = LEVEL > Level::Low`.
- An associated constant of type `f32` or `f64` has the value that a function computes: `f64 HALF = 7 / 2` was 3, and
  arithmetic on `f32` values was not rounded after each operation.
- Constants are patterns: `match code { NOT_FOUND => .., codes::DENIED | 77 => .., LIMIT..=i64::MAX => .., _ => .. }` compares
  with the values of the constants, wherever a literal can stand. Integers, `char`, `u1`, texts and variants without
  payload are supported, and the compiler must know the value. Two constants may have the same value: the first arm runs, and
  the second one is not reported as unreachable. An unknown name in a pattern is still a new variable; if a constant has a
  similar name, the warnings about the variable and about the arms below it say so.
- Constants of integer types and `char` are written into the code that uses them; until now, functions read them from memory.
- Raw strings: in `r"\d+\.\d*"`, a backslash is an ordinary character. `r#".."#` may contain `"`.
- Texts over several lines stand between `"""` and `"""`. The text starts on the line after the opening quotes, and the
  indentation of the closing quotes is removed from every line. `r""" .. """` and `f""" .. """` work as well.
- The error for an unknown escape such as `"\d"` shows how to write the backslash.
- The editor offers no completions inside of texts any more, except in the holes of f-strings.
- Safe code can no longer set the private fields of a type of another module: `Self(..)` in an `impl` of a trait for such a
  type built a value from any field values, although `T(..)` is rejected there. Libraries whose `unsafe` code relies on
  their private fields could read or write outside of arrays. For the same reason, `Self(..)` no longer goes around an
  `init` with the field types in another module: call `T(..)`.
- Generic code can no longer go around an `init` that replaces the constructor of some instances of a generic type:
  `R[T](a, b)`, and `Self(a, b)` in an `impl` for `R[T]` in another module, are errors if there is such an `init` for
  `R[i32]`, as `T` may be `i32`.
- Code that a generator takes from the user (`meta::source`, the names and types in `std.meta::Struct`) no longer sees the
  private functions and fields of the generator's module. `meta::ident` accepts only names.
  Each piece of code from the user must be one complete name, type or expression: an open quote in it no longer turns code
  of the template into a text.
- An `unsafe` block in the code of a generator no longer holds for the code of the user in it, which needs its own
  `unsafe { .. }`. A generator whose own code contains `unsafe` must be marked `@implements(unsafe Trait)`.
  This includes `unsafe` in f-strings, and in the texts of attributes that the generator makes code.
- Type parameters of the user's type no longer change the meaning of names in the code of a generator: with
  `struct Own[usize LIM](..)`, `LIM` in a template is still the constant of the library.
- A private trait of a library and a trait of the user with a method of the same name no longer make calls in generated code
  ambiguous. The template uses the traits of the library, the code of the user those of the user's module.
- Code of the user such as `&a` or a block keeps its value next to operators of a template: `$t.n` with the text `&a` is
  `(&a).n`.
- A private associated function of another module can no longer be used as a value (`f := Cents::raw`).
- `test::any` is an error as a function value and in the initializer of a global, as in all other places that are not the
  value of a test's global input.
- A private associated constant can no longer be read in other modules (`T::HIDDEN`).
- `@implicit_discardable` also works for functions that can fail: `f()!`, `f()!!` and `f() catch {}` may ignore the value.
  The call needs no `;` any more, also at the end of a block without a value: `for x in xs { set.insert(x) }`.
- `@stack_size(256_000)` on a function of an `extern` block states how much stack the C function needs. The compiler makes the
  stack of a task large enough for it. Without the attribute, a C function counts with 16 KiB, and a task that called one that
  needs more crashed.
- **Breaking:** the standard library is flat and has one module for each subject. The methods of texts, arrays and slices
  are unchanged and need no `use`. The compiler names the new place for each of the old names. To adapt a program:

  | Before | Now |
  |---|---|
  | `use std.string`, `use std.slice` | not needed; the methods are in `std.str` and `std.array` |
  | `use std.mem` for `append`, `fill`, `clear`, `try_push`, ... | not needed; `std.mem` keeps `size_of` and `HeapErr` |
  | `use std.fs.path::{ Path }` | `use std.fs::{ Path }` |
  | `std.env`: `env::args()`, `env::arg(1)`, `env::current_dir()`, ... | `std.process`: `process::args()`, `process::arg(1)`, `process::current_dir()`, ... |
  | `env::var(name)` | `process::env_var(name)` |
  | `std.term`: `RawMode`, `term::is_terminal()`, `term::wait_input(d)` | `std.io`: `RawMode`, `io::is_terminal()`, `io::wait_input(d)` |
  | `term::size()`, `term::Size`, `term::size_changed()`, `term::RESET_CAP` | `io::terminal_size()`, `io::TerminalSize`, `io::terminal_size_changed()`, `RawMode::RESET_CAP` |
  | `random::u64_value()`, `random::try_u64_value()` | `random::next()`, `random::try_next()` |
  | `time::unix_secs()`, `time::unix_nanos()` | `time::now().unix_secs()`, `time::now().unix_nanos()` |

- **Breaking:** `rng.below(n)` requires `n > 0`, because there is no number below 0; it returned 0 before. In return, its
  result is below `n`, so `names[rng.below(names.len as u64) as usize]` needs no bounds check.
- **Breaking:** the methods `overflowing_add`, `overflowing_sub`, `overflowing_mul` and `overflowing_pow` of the integer types
  are gone, and `std.num` no longer exports the type `Overflowing`. The `value` of their result looked like the exact one but
  was silently wrong after an overflow. Use `x.try_add(y)` and the other `try_` methods, or `x.wrapping_add(y)`; the functions
  `add_overflow`, `sub_overflow` and `mul_overflow` of `cix.arith` still return the wrapped result with an overflow flag.
- **Breaking:** a method that returns a position in a text is called `position`, as for slices, and `find` returns the element.
  `t.find("=")` is now `t.position("=")`; `t.find_char(c)` and `t.rfind_char(c)` are gone, since `t.index_of(&c)` and
  `t.last_index_of(&c)` of every slice do the same. The compiler names the new method for each of the old ones.
- **Breaking:** the copy of a text is `t.copy()` only; `t.to_array()` remains for all other slices.
- `q.get(i)` of a `Deque` returns a link to an element, or `none` where there is none, like `get` of slices and maps.
- **Breaking:** `x.signum()` of an integer returns the type of `x` instead of `i8`.
- **Breaking:** the executors of `std.thread` are created by their constructors, `thread::Serial()` and `thread::Pool(4)`.
  `thread::serial()` and `thread::pool(n)` are gone. `Pool(n)` has the precondition `n > 0`: the compiler proves it or
  reports a check at the call, where `thread::pool(0)` panicked inside the library.
- The compiler, `poof` and compiled programs run on Windows (x86-64). `tools/install/install.ps1` installs Rust, LLVM-MinGW and
  z3 if they are missing, and then `oofc`, `poof` and the VS Code extension. Paths may be written with `/` or `\`, and
  `Path` knows drives (`C:/data`) and network shares; programs get paths back with `/`. Not available on Windows: Unix
  sockets, owners and groups of files, and changing permissions other than read-only.
- A function that can fail may return the result of `v.pop()` directly. Until now, clang rejected the generated code.
- A test that ends the program with `process::exit(0)`, or of which no case ran within the time budget, fails. Before, it
  counted as passed. `oofc test` also reports an error if the program that runs the tests ends too early.
- `xs.try_sum()`, `xs.wrapping_sum()` and `xs.saturating_sum()` add integers without a check: where a sum does not fit into
  the type, they return `none`, wrap around or stop at the limit of the type. The report names them where it lists the check
  of `xs.sum()`.
- Functions of the standard library state what they guarantee about their results, and the compiler uses it in the calling
  program: `to_array`, `copy`, `to_upper` and `to_lower` return as many elements as they are given, `concat` at least as many
  as its first text has, `split` at least one part. `copy_from`, `swap_with` and `io::stdin().read(buf)` return at most the
  length of the slices. Checks such as the bounds check of
  `upper[i]` after `upper := s.to_upper()` disappear.
- More of these guarantees: `xs.map(f)` returns as many elements as `xs` has, `xs.filter(f)`, `xs.count(f)` and `xs.count(&x)`
  at most as many, and `s.trim()`, `s.trim_start()` and `s.trim_end()` a text that is not longer than `s`.
- `xs.map(f)`, `xs.filter(f)` and `xs.count(f)` visit the elements of the slice they are called with, also if `f` assigns
  another slice to the variable `xs`. Before, they went on with the new slice.
- In the postcondition of a method of a slice type, `this.len` is the length at the start of the call. The length of a slice
  stays known where only shared links to it exist, also after a call through a function pointer.
- Sums of small numbers have no overflow check any more: where a loop only adds to a variable, the compiler multiplies the
  number of rounds by the largest value that is added. This covers `[1, 2, 3].sum()`, nested loops, and sums in a wider type
  after a test of the length such as `if xs.len > 1000 { return 0 }`.
- The results of `count_ones`, `leading_zeros`, `trailing_zeros` and the other methods that count bits are known to be at most
  the width of the type.
- Conditions can call `len` and `is_empty` of `Map`, `Set`, `Deque` and `Heap`: `f(&Map[u32, u32] m: m.len() > 0)`.
- For a value that must be consumed, the error suggests functions that cannot fail first: `c->wait()` before
  `c->try_wait()` for a `Child`.
- `process::run(["ls", "-la"])` runs a program and waits for it; `process::capture(["ls", "-la"])` returns what it printed, as
  text with `.text()`.
- `Child.wait` and `try_wait` of `std.process` read and discard what the program writes to pipes that were not taken. Until
  now they closed these pipes first, and a program that still wrote to them was killed
  (`c.pipe_stdout(); c.spawn()!!->wait()` returned `Signaled(signal: 13)`).
- A list literal can be passed as a slice of slices if all its elements have the same length: `f(["ls", "-l"])` for
  `f([][]char words)` was an error, while `f(["ls", "-la"])` was not.
- Deadlocks in safe code are fixed: a `lock` block that holds several places could wait for a part of one of them, while
  another task held that part and waited for one of the other places. The compiler did not compare such inner locks with what
  the thread holds. Now only the last place of a block can be locked further: fields count in the order of their
  declaration, elements by their index, `sync` globals in the lock order of the program. Everything else is an error with a
  way out, or a reported check `D` where the order depends on an index or a link. A place locked with `as mut` or for
  reading can be locked further anywhere, since nothing waits inside of it.
- Two targets of a `lock` block that use the same `mut` variable as an index are no longer taken for the same element if
  another index of the block may change the variable in between, as in
  `lock r.v[i].x as mut a, r.v[next(&mut i)] as mut b, r.v[i].z as mut c`. The indices are evaluated from left to right, as before.
- A data race in safe code is fixed: the compiler could leave out an inner lock that is needed. It happened if a function locked
  parts of several `sync` variables one after the other and only one task used some of them: the locks of those can be left
  out, but the compiler left out that of another variable. Two tasks could then write the same part at the same time.
- The language server also runs in the WebAssembly build, step by step on calls of the host, for editors in the browser
  (compiler reference, "The WebAssembly build"). It has two new settings: `flags`, the options with which programs are
  checked (`oof.flags` in VS Code), and `solverAvailable`.
- Editors mark every check that remains at its own operation, with its own explanation. Until now the first arithmetic
  check of a function also listed the others, and a check inside a library function was marked at its first call only.
- Hovering a name that the compiler provides itself shows its declaration, what it does and its errors or panics:
  `io::println` and the other printing functions, `replace`, `swap`, `v.push(x)`, `v.len`, `f->join()`, the memory
  predicates such as `unlinked`, the primitive types, type parameters, and `std` in `use std.io`. Completion and the
  signature help show the same.
- Hovering a literal shows its type and the value that the program sees: the size of a text and its characters, with
  marks for invisible ones (`"a\tb"` is `a⇥b`), the code of a character, the value of `0xFF`, and what the format of a
  hole in an f-string does.
- **Breaking:** `@static` and `@strict` without arguments cover every kind of runtime check, like `@static(all)`. Arguments
  name exactly what is covered, so `@static(bounds)` no longer includes memory safety. There are two new categories:
  `memory`, and `contract` for preconditions, measures and `unreachable` that are not proven. The same holds for
  `@!static`, `@!strict`, `--static`, `--strict` and the keys `static` and `strict` in `poof.toml`; `--static-stack`
  is only about the stack again. To keep the old meaning, write:

  | Before | Now |
  |---|---|
  | `@static`, `--static`, `static = true` | `@static(memory, contract)`, `--static=memory,contract`, `static = "memory,contract"` |
  | `@strict` | `@strict(memory, contract)` |
  | `@static(bounds)` | `@static(memory, contract, bounds)` |
  | `@static(all)` | `@static` or `@static(all)` |
  | `--static-stack` | `--static=memory,contract,stack` |

  If several declarations apply to a function, each category has the strictest mode that is requested for it. An
  `assume` is an error if any of them is static, as before.
- **Breaking:** the block around inner write locks says that it is a frame: `lock w as frame f { lock f.players[i] as mut p
  { .. } }`. A frame keeps only the structure of the value (the lengths of arrays, which object is where), so that several
  tasks write different parts at the same time. A read lock (`lock w as r`) now always keeps everything unchanged: an
  inner write lock in it is an error, and editors offer to insert `frame`.
- Loops that compare the square, a multiple or a sum of their counter are proven to end, for example
  `while d * d <= n { d += 1 }`, and so are loops whose limit is a part of a fixed value (`while d <= n / d`).
- Where a loop is not proven to end, editors and diagnostics mark only its head (`while i < n`), not its whole body.
- A use after free in safe code is fixed: a link to a local variable that was copied after a call (`s := r`,
  `if some(s) = r`, a field, an element, the result of a function) could change the variable without the compiler taking
  it into account. For example, `h.tail = none; redirect(s, other); h.head = none` with a `mut h := list` that `s` links to
  destroyed the nodes of the other list, although its `tail` still linked to one of them. The check before the
  destruction stays now.
- A use after free in safe code is fixed: a loop that searches an index or an array of owners through a variable
  (`mut h := a`) could make the variable lead to another object (`h = other`) while a link to the variable was still in
  use. The compiler then believed the result of the search of the other object, and an entry could be destroyed although
  an index still linked to it. The check before the destruction stays now.
- A use after free in safe code is fixed, also in strict mode: a destructor that takes a part out of its value and destroys it,
  itself or in a function it passes the part to, had no lifetime check there, although an object above the destroyed value
  could still link to the part (`v.b = some(&*v.t.part)`, then `v` is destroyed). A destructor that ran later and followed the link
  read freed memory. The check stays now (`--strict` rejects these programs).
- Data races and accesses outside of arrays in safe code are fixed in nested inner locks. The end of an inner block also released
  the lock of the block around it: in `lock w.items as v { for i in 0..v.len { lock v[i] as mut p { .. } } }`, another task could
  replace the array after the first element, while the bounds check was left out as proven. The program could read or write
  freed memory. And if the nested blocks locked parts of two different `sync` variables, a lock could stay behind for ever, so
  that the program hung. One inner lock without another one inside of it was not affected.
- A data race in safe code is fixed: if `return`, `break`, `continue`, `else return` or an error left a `lock` block, the
  lock was released before the values declared in the block were destroyed. A destructor that writes the locked storage
  through a link ran without the lock, so it could use freed memory. The values are now destroyed first, however the block
  is left.
- **Changed:** leaving a `lock` block early is now as strict as its normal end, so some programs that ran before are
  rejected or stop with a check. A destructor of a value in the block can't lock the same storage again or wait for a task:
  declare that value outside of the block. A link from a variable outside of the block to a value in it, or to the locked
  storage if a destructor runs after the release, is reported: declare the variable that holds the link in the block, too.
- Structs that contain each other through growable arrays, for example `A([B] b)` and `B([A] a)`, no longer stop the compiler
  with a stack overflow.
- A `@linear` enum without payloads in a set of errors is never lost: with `u8 open() !Held | Busy`, `open() catch 0`
  dropped a `Held` silently. The union holds its value now, and it must be used up: `match e { Held h => h->drop(), .. }`. The
  destructor of an enum without payloads runs also for an error that `catch 0`, `catch { .. }` or `?.` drops.
- `oof (Lamp::On as Lantern)` with `ext Lamp as Lantern`, and such a variant as a value of a set, compile now: the code
  generator reported a gap in the compiler.
- `oofc run --interpret --assert-proofs` no longer overflows its stack on structs that contain each other through growable
  arrays.
- `T: Copy`, `T: Clone` and `T: Affine` look at every member of an error union: `[char] | u32` counted as a copy type.
  So the destructor of an error ran twice in `for r in results { return r! }` with a list of `Result[T, D | u8]`.
- The function of an impl may fail with fewer errors than the trait says also if the trait's errors carry values:
  `!ParseErr` for `!ParseErr | IoErr`. It was rejected if one of the enums has a payload.
- An error union keeps an `ext` type apart from the type it is made from and from other `ext` types of it. In
  `!Small | Big` with `ext usize as Small` and `ext usize as Big`, a `Big` arrived in the arm `Small s` of a `match`, and `{e}`
  used the `Fmt` of the wrong type. If the module of `Small` relied on its own checks in `unsafe` code, the program read
  memory that does not belong to the value.
- `{e}` for a value of a set of enums without payloads uses the `impl Fmt` of its enum, if there is one.
- A memory fault in safe code is fixed: for a type declared `@impl(Fmt)`, an `impl Fmt` for some of its instances, for
  example `impl Fmt for G[T: int]`, ran for every instance of the type and read the value as another type. Declaring both
  is an error now, as it already was for `Clone`, `Eq`, `Hash` and `Ord`.
- A type with `never` as an argument, for example a `P[never]` of `@impl(Fmt) struct P[T](?T x)`, can be formatted and
  compared; the compiler stopped with an internal error.
- The error for an `@implicit(on_error)` method of an `ext` type names the reason: a value of the type ends like a value of
  the type it is made from. Before, it asked for `@linear`, which an `ext` type cannot be declared.
- A read outside of an array in safe code is fixed: the compiler believed that a field holds only the values that the
  program itself stores in it. The operations `add_overflow`, `sub_overflow` and `mul_overflow` of `cix.arith` (also as
  `x.overflowing_add(y)` and so on) and `compare_exchange` of `cix.atomic` return a struct that they fill themselves. If
  the program also built such a struct, for example `Overflowing[usize](2, true)`, checks for bounds, overflow, division by
  zero and shifts could be missing for the values of `add_overflow`. The field of a global variable was also believed to
  hold only the values stored in it, although a destructor can read it as 0 before the global is initialized.
- A read outside of an array in safe code is fixed, also in strict mode: a lambda that writes only through a link stored in a
  captured variable (`h := H(&mut list)`, `f := () => { discard h.r.pop() }`) counted as a function without side effects.
  What was tested before the call was believed after it, so bounds checks, divisions by zero, overflows and
  preconditions were not checked. Such a lambda now captures the variable by mutable link. It may also copy the link out of
  the variable or pass it to a function (`change(h.r)`), which was an error before.
- The destructor of a `@tls` variable can no longer start a task: the task would destroy its own `@tls` variables at its
  end, start another task, and so on without end. It is a compile error now, as it already was for initializers.
- A data race in safe code is fixed: a `lock` block in the initializer or in the destructor of a `@tls` variable could lose
  its lock although two tasks started or ended at the same time. The compiler only saw that a task runs them, not that
  the other one does so beside it. If such a destructor waits for a task on a serial executor (`thread::serial()`), that
  is checked at run time now, like any other wait there.
- A `for` loop that moves the elements out of a growable array while a link variable certainly leads to one of them is a
  compile error if the link is used later. So is a link stored in an object (`h.at = some(&mut items[0])`) that is
  certainly there when the loop starts, also without a later use. Before, the check in front of the loop stopped the program.
- `-fsanitize=thread` and `-fsanitize=address` in `OOFC_CFLAGS` check the program itself again. Since the C backend was
  removed, they only checked the runtime, so data races and wrong accesses in `unsafe` code were not reported.
- Changed (memory safety): a foreign function can no longer be declared with a type through which C code could overwrite a
  link or slice (`#mut &T`, `#mut [?&T; 2]`, `#mut []T`), because nothing counts a link that C code stores. Declare
  `#mut #T` and make the link in `unsafe` code after the call. The same holds for the function types that C code gets or
  gives, and these have no links as parameters or results either: use `#T`, and make the link inside of the function.
  Structs with links beside other fields stay allowed.
- Changed: the promise of `@noescape` is stricter. After the function returns, an address it was given is only used
  through a pointer that its declaration shows: the result, or a place whose declared type is a pointer. The function
  never hands it out as a number or as bytes. Remove the attribute from a function that does otherwise, such as one that
  stores where it stopped through a `uintptr_t *` or a `void *`; its argument then counts as kept.
- Fixed (memory safety, `unsafe` code): the compiler assumes that a `@noescape` function may store the pointer it is
  given behind another argument, where the declaration names a place of a pointer (`strtol` and its `end`), or in
  another field of the same struct, and that it may pass it to a function of the program that C code can call, even if
  that function takes an integer. Before, a link made from such an address was not counted. The same holds for links
  to another type made from an address that a foreign function without `@noescape` left as an integer, also when it is
  called through a function pointer, and from a pointer that one function kept and another one returns, even if that
  one is `@noescape` (`pthread_setspecific` and `pthread_getspecific`) (preview).
- The report names the promise of `@noescape` at each call that relies on it: C is assumed not to keep these pointers,
  nor to pass them on as numbers.
- A wrong proof in safe code is fixed: taking the value of an optional leaves `none`, but the compiler still relied on the
  condition of the variable or field (`struct S(?K o: value(&o) > 0)`, then `if some(k) = s.o { .. }`). Checks were removed
  that then failed, such as the test for a division by zero. The condition must hold for `none` now, otherwise it is an error;
  match a link (`if some(k) = &s.o`) to leave the value in place. Known gap: if the condition of a field passes a value to a
  function (`struct S(P p: top(&p) < 4)`), a change further inside of it (`s.p.a = 9`) is not checked yet.
- A use after free in safe code is fixed: a task could destroy a `sync` object while another task still used a link to it.
  In the default mode, the compiler did not count a link in a function that destroys no such object itself, so the
  lifetime check of the other task found none (`--strict` rejected these programs, `--hbc=full` stopped them).
- A deadlock in safe code is fixed: two tasks could exchange links to their `@tls sync` variables and each lock its own and
  the one of the other, also together in one `lock` block. A `@tls sync` variable that the program takes a link to is
  now ordered by its address like other `sync` storage: nesting such locks is a compile error (or checked at run time),
  and one block takes them in a fixed order.
- A write outside of an array in safe code is fixed: a joint assignment in a `lock` block, such as
  `v.at, t[z], v.n = z, 5, n` with `sync Q s: s.at < s.n`, had no bounds check for `t[z]`, because the compiler relied on the
  condition of `s` between the two writes that change it.
- A write outside of an array in safe code is fixed: a lambda in a `lock` block could change the locked variable
  without establishing its condition (`lock at as mut v { set := () => { v = 100 }; set() }` with `sync usize at: at < 4`).
  Assignments in lambdas are checked like the others now. A lambda that writes one field which the condition reads is an
  error, because it doesn't know the other fields: write the whole value, or write outside of the lambda.
- A write outside of an array in safe code is fixed: a `lock` inside a `lock` could name a part of a variable with a
  condition (`lock p as v { lock v.at as mut a { a = 100 } }` with `sync P p: p.at < 4`), and no assignment to it was
  checked. That is an error now if the condition reads the part. A `lock` of a part that the condition does not read is
  allowed, also directly (`lock p.other as mut o`).
- A write outside of an array in safe code is fixed: the initializer of a global variable could take a mutable link to a
  variable with a condition (`mut usize i: i < 4 = 0; bump(&mut i)`) and break the condition through it. That is an error,
  as in functions.
- The metadata of a file tell its owner and group: `m := path.metadata()!!` has the numbers `m.uid` and `m.gid`, and
  `m.owner()` and `m.group()` give the names, or `none` if the system knows none.
- Fewer bounds checks after calls: a function that uses `swap` or `replace` counts only as one that writes what it is given
  links to. Before, its callers forgot all they knew about lengths and values.
- A loop over one field may assign another field of the same value, also behind an index or an owner:
  `for x in t[i].cells { t[i].sums = [x] }`. The loop's links are no reason any more to reject a use of `t[i].sums`
  afterwards: no link to a value can lead into an array whose elements can't contain a value of that type.
- Fewer lifetime checks in structures with a bucketed index (`[[&mut Entry]] buckets`): a loop that searches a bucket
  through a link to it (`bucket := &mut this.buckets[b]`) proves as much as one that reads `this.buckets[b]`.
- Reads of memory as a value of another type in safe code are fixed. With an `@implicit` constructor in `impl List[u8]`, a
  value converted to a `List[Item]` was a `List[u8]`; the same happened with constructors and variants called through an
  `ext` type (`ext List[Item] as Items`), and where the type argument was that of a literal, `Two(List(5), 7u32)`. Only
  the constructors of the instance itself convert now.
- Functions and constants that several `impl` blocks declare for different instances of a generic type are fixed: with
  `impl Code[u8]` and `impl Code[u16]`, the constant `Code[u16]::ID`, the function value `Code[u16]::make`, a call in a
  condition and the constructor `Code[u16]()` could be those of `Code[u8]`. Names for an instance (`use Code[u16] as Wide`)
  name its functions too. A destructor that does not cover all instances of its type is an error: before, the program did
  not compile, or ran it for the wrong values. So is a destructor in an impl of an `ext` type, which never ran, and a path
  that gives the name of the type itself too few arguments (`Pair[u8]::id()`). A constant of a generic type may use another one now
  (`pub usize BYTES = Self::SIZE * sizeof(T)`), and constants that need each other's values are an error; the program
  called them without end.
- The bound of a generic function holds for the type that a literal in its argument takes. With `impl Clone for Box[u8]`
  only, the call `twice(Box(5))` was accepted because `5` could be a `u8`; it became an `i32`, and the function copied a
  value that cannot be cloned, so its destructor ran twice. Such a call is an error now, which points at the literal and
  proposes `5u8`. The same holds for `==`, `<` and the arguments of a generic trait.
- Impls that overlap are found in function types, `ext` types, results, `sync` types and arrays of a generic length too, and
  the impls of two instances may each declare a constructor with the types of the fields, which `Box[u8](5)` and
  `Box[u16](5)` call.
- A clone runs the impl that belongs to its type. `impl Clone for Box[fn T ()]`, an impl for arrays of every length and the
  `Clone` of an `ext` type that is a part of another type (`[Meters]`, a field) were ignored: the value was copied field by
  field, and its destructor ran twice. The same holds for the other traits and for the functions that a destructor calls.
- Conditions can compare with the constants of types: `u32 at(usize i: i < Ring[u8]::SIZE)`, `u8 n: n < u8::MAX`.
- Parts of a value that were destroyed twice in safe code are fixed, also in strict mode. If the destructor takes `self`
  apart (`out, lines := self`), and the value was moved away on one path only while one of its fields was read, the
  destructors of its parts ran again on the emptied value and could read through a null pointer.
- A read outside of an array in safe code is fixed, also in strict mode: the condition of a variable or field was
  believed although something that it reads had changed. It read an object behind an owner, which an older link can
  write (`mut W w: w.q.at <= w.kind`, `struct S(*mut Item o: value(&o) < 4)`), or a `@tls` global, which has another
  value in a task. Such conditions now read only what lies in the value itself: nothing behind a link or an owner, no
  elements of a growable array and no `@tls` global, also not in the functions they call. Declare the condition on a
  field of the object instead, or on a parameter.
- A use after free in safe code is fixed: the proofs about linked structures lost track of a link when the struct, tuple or
  array element that holds it was copied (`b = a`, `g := [a]`), and of an element read from an array of links at a position
  that is not known. A destruction could lose its lifetime check although such a link was used afterwards. Programs that
  use the link after the destruction are rejected now, as elsewhere.
- A use after free in safe code is fixed: "the last node of a list has no successor" was taken for proven for a cursor field
  (`?&mut Node cur`) although a function had made a node with a successor its target. The program panics now.
- A use after free in safe code is fixed: an object could be destroyed without a lifetime check although a data structure still
  linked to it. It happened where a function moved an entry out of a structure with an index of links (`[&mut Entry]`) and
  did something else that the compiler does not follow (a `lock` block, a write through a link to an optional value),
  and where a function put an object that is still linked to into a new one (`new Holder(node)`). The program panics now.
- A use after free in safe code is fixed: a link that is a heap object of its own (`*mut &mut T`, also in a variable, a field,
  an array or the payload of an enum) counts as a stored link now when the compiler proves that no link points to an object
  it destroys. Before, the check was removed although such a link still pointed there. The program panics now.
- A use after free in safe code is fixed: what the initializer of a global variable builds counts now when the compiler proves
  that the links and owners of a data structure always match. Before, a function that only an initializer calls was left out,
  and the check whether an object still has links was removed, for example for a list in a global that its initializer
  builds. The program panics now.
- C functions that call back into the program (`qsort` with a function of the program, for example) count as calls of these
  functions everywhere now. A lock that such a callback takes was removed beside a task, and so were the check for a lock
  that the caller already holds and the stack check of a recursion through C; the destructor of a global could use another
  global that was destroyed before, which is an error now. If the C function was called through a function pointer, the stack
  of a task could be too small for the callback.
- Fixed (memory safety): a destructor could take the value that is being destroyed out of its place, and it was destroyed
  twice. It happened when the place was overwritten, or its array replaced: with `a.c = none`, where the destructor of
  the old value moves the owner out of `a.c` through its link back to `a` (`o := p.c`, `p.c = none`, `replace`, `pop`,
  `swap_remove`, `clear`). The old value leaves its place before its destructor runs now, so the destructor finds the
  new value there.
- A use after free in safe code is fixed: the check whether an object still has links was removed although a calling function
  held one, if the call in between was one through a function pointer that the compiler cannot resolve (more than eight
  functions), or a C function that calls back into the program. It happened with links into lists and trees in a global
  variable. The program panics now.
  Such a lifetime check names the call in the report, and `@noescape` as the remedy where it is a C function.
- A use after free in safe code is fixed: an assignment looked up its place again after the old value was freed. If the
  path to the place goes through a link that the old value holds, it led through freed memory: `a.items[0].up.items =
  new [Item]`, where `up` links back to `a`. The same happened with optionals and whole objects (`a.kid?!.up.kid = none`,
  `*a.items[0].up = A(..)`) and in joint assignments. The place is looked up once now.
- A write outside of an array in safe code is fixed: the destructor of an old value ran in the middle of a joint
  assignment (`g.a, d, g.n = new [i64], D(2), 0`), where the condition of `g` (`g.n <= g.a.len`) does not hold, but the
  compiler relied on it in the destructor. The old values are destroyed after all places are written and all conditions
  are checked now, also in a single assignment.
- A write outside of an array in safe code is fixed: in a joint assignment such as `a, a[7] = new [1], 9` the index was
  checked against the old array, but the element was written into the new one. Every index is checked right before its
  place is written now, against the array as it is then.
- A joint assignment that overwrites links in fields or elements (`ls[0], ls[1] = ls[1], ls[0]`) did not release the old
  links. A lifetime check could then fail in a right program: "the object is destroyed or relocated while links to it
  still exist".
- Reads and writes past the end of an array in safe code are fixed. After `p := &mut l` and `l = *p + 1` the compiler still
  took `*p` for the value before the write, one below `l`, and removed the bounds check of `a[*p]` after a test of `l`.
  The same happened to a midpoint `lo + (hi - lo) / 2` computed in several statements if one of its parts was changed
  through a link in between, if the first statement overwrote one of its ends (`hi -= lo; mid := lo + hi / 2`), or if
  the last statement stood a second time where its operands were no parts of a midpoint any more.
- A use after free in safe code is fixed: a `for` loop over an array that is reached through an index, an owner or a link
  (`for x in rows[i]`) found it again in every iteration without checking. If the body removed the row (`rows.clear()`) or
  replaced the object that owns the array (`t.row = new Row(..)` in `for x in t.row.c`), the loop read freed memory or went
  on in another object. The loop now holds a link to the place of the array, so this is a compile error or a panic.
- Parameters and fields can have default values: `u0 rule(u32 width = 20, char c = '-')` is called as `rule()` or
  `rule(c: '=')`, and `struct Point(u32 x = 0, u32 y = 0)` is constructed with `Point()`. The value is computed at every
  call that leaves the argument out, with the names visible at the declaration. This works for functions, methods, trait
  functions (declared in the trait), structs and the named fields of enum variants. Hover, completion and signature help
  show the default values.
- `new []` takes the element type that is expected, like `[]`: `[u32] a = new []`, `return new []` and an argument `new []`
  for a parameter `[u32]` were errors before, although the message suggested the first of them.
- A name that is only used in an argument given out of order (`Pair(size: STEP, id: 1)`) is no longer reported as unused,
  and editors find it as a reference.
- Where an argument starts, completion offers the names of the parameters that no argument is for yet: after `draw(4, `
  it lists `color:` and `width:`, with their declarations.
- Hovering a parameter where it is used shows its condition and its default value, as at the declaration: `u32 x: x > 10`
  instead of `u32 x`. The same goes for the parameters of lambdas whose function type has conditions. Declarations with
  a line that is too long are broken the way the formatter does it.
- Names in conditions are uses of what they denote. Renaming a parameter also changes its condition (before, `x > 10`
  kept the old name), hover and "go to definition" work there, and a private item that only the condition of a field
  or a postcondition names is no longer reported as unused.
- A use after free in safe code is fixed: the compiler leaves out link counts that cancel each other out, and could give
  back the count of one link for another. This happened where a link replaced the one it was stored through
  (`a.prev?!.prev = some(n)` with `a.prev` linking to `a`), and where a variable that is a link was changed through a
  link to it (`q := &mut p; *q = y`). For the same reason, a correct program could stop at a lifetime check.
- The proofs about linked structures (lists, trees with parent links) had the same fault: after a store through a link that
  is replaced by the store (`a.prev?!.prev = some(n)` with `a.prev` linking to `a`), the compiler lost track of the
  object the link still led to if it was created in the same function, and could remove the lifetime check of `n`.
- Tasks that use the object of a global without `@tls` and `sync` at the same time no longer disturb each other's
  bookkeeping: a program that only read the object could stop with "access conflicts with a held view", and `unlinked`
  could give a wrong answer. Link counts and views of such objects are updated atomically if the program starts a task.
- A data race in safe code is fixed: a global variable that is neither `@tls` nor `sync` never changes, but the object it
  owns could be written through it (`*mut Stats stats = new Stats(0)`, then `stats.hits += 1` in two tasks). Everything
  reached through such a variable is read-only now. Use `*mut sync Stats` and a `lock` block, or `@tls`.
- Read-only links and slices could be used to write: `for c in s` over a `[]Cursor` copied values that store `&mut` links,
  and writing through the copy was accepted. The same held for the conversion of such an array to a growable one, and for
  a `&mut` link behind another link as an argument of `replace` and `swap`, as a slice (`fill(*a)`, `s[0..1]`) and in
  `for &mut x in *a`. All of these are errors now; `for l in s` over a `[]&mut T` gives a `&T`.
- A use after free in safe code is fixed: the guard of a `match` arm could change the matched value through a link, a global
  or a destructor (`some(v) if clear(s) => ..`), and the arm then read a payload that was gone. Variables of copy types
  are now copied before such a guard, and an arm that takes something out of the value or links to it tests its pattern
  again after the guard. The test is a reported runtime check, left out where the guard cannot change the value. A guard
  that assigns to the matched value or moves it is a compile error. While the guard links to a part of the value, it may
  write the other fields beside the value, but not the value itself.
- Crashes and uses after free in safe code are fixed: a link into the payload of an enum (`p` in `if some(p) =
  number(&mut a[0])`) could still be used after the enum had got another variant under another name. This happened
  with two parameters that lead to the same value (`f(&mut v, &mut v)`), after its owner or array had moved (also by
  `pop`), through links stored in an argument, when a function changed an element of an array it was given by value,
  and when a destructor changed the enum after the function had computed the link it returns. While such a link is in
  use, no enum of its type may be changed now, unless it lies in a variable that no link was taken of before. This
  also refuses correct programs that change another enum of the type, such as a loop over one field that fills another
  one (`for x in s.v?! { s.w = some(new [x]) }`, both of type `?[usize]`): change it after the last use of the link,
  or copy the value out first. In return, links into the payload of an optional (`&o?!.x`) are allowed as long as the
  optional does not change, and a `for` loop over an array in a payload or in an element of a growable array finds the
  array once, before its first round.
- Out-of-bounds accesses in safe code are fixed: a link to an element of an array (`l := &mut v[0]`) still leads to that
  element after the array has moved (`w := v`, into a struct or another array, or through a function), but the compiler
  only watched links taken of `w` itself. After a test like `i < w[k].len` a change through `l` could go unnoticed, and
  the bounds check of `w[k][i]` was removed. Preconditions that call a function on a slice of the array were kept in the
  same way. Arrays that a function receives as a parameter or as a result count as linked from elsewhere now.
- Wrong proofs of `@halts` and wrong bounds of the stack are fixed: a function that changes the elements of an array it
  is given by value counted as changing nothing its caller can see. A loop that compares with the length of such an
  element, or a recursion whose measure lies in one or that follows its owners, could be proven to end although it does
  not.
- A link to a byte of a larger value (`x as #u32 as #u8` in unsafe code) no longer keeps what was known about the byte
  or the value when the other one is written.
- A use after free in safe code is fixed: if a function stored a node through a link to a global or to an element of an
  array (`exch(&mut GA, &mut t.next)`) and the caller then read that global or element by its name, or the other way
  round, the proofs about linked structures did not take the two for the same storage. A destruction could lose its
  lifetime check although a link still pointed into the destroyed node.
  The same happened with a node that was stored into an array of owners and read through another name of the array,
  after a swap of two elements, and after a fixed array was overwritten as a whole.
  It also happened with a node stored in a field and read through a link to that field, if the link lay in an array or a
  slice, or if another type of the program contained the type of the field (`?*mut Tree` and `[?*mut Tree; 4]`).
  A function that stores an owner or a link where the compiler can't tell the place (an element reached through a link to an
  array, a field whose link was put into an array or an enum value) now uses no proofs about linked structures at all: its
  destructions are checked at run time, and the report names the statement.
- A use after free in safe code is fixed: the proofs about linked structures took the contents of an array of owners for
  completely known although an element had been stored that they could not name: one from a variable to which a link had
  been stored, or one stored through another name of the array. A read could then not find that element, and a destruction
  lost its lifetime check. In rare cases, a program that reads another element of such an array and uses the link after a
  destruction is rejected now, like every use of a local link that may dangle.
- A use after free in safe code is fixed: a link stored in a `sync` variable inside of a `lock` block (`lock links as mut v
  { v.push(&*job) }`) was treated as gone when the block ended. The object it points to could then be destroyed without
  a lifetime check. The destruction is checked now, and panics if the link still exists.
- A data race and a use after free in safe code are fixed: the object owned by a `sync` variable could be used without the
  lock. `&*s`, `&mut *s` and `&*s.field` gave a link to it outside of any `lock` block, `lock *s as mut v` took no lock,
  and an index or an argument inside of a `lock` target or a link could read a `sync` variable. All of this is an error
  now, which shows the block to write: `lock s as mut v { .. }`. The compiler also checks its own code for it: every
  use of `sync` storage has to lie between taking and releasing the lock.
- A variable that only holds links and is never used ends right after a call has filled it, and a parameter that is never
  used at the start of the function. Before, `l := first(&Item(1))` failed a lifetime check if `l` was not used, because
  the link outlived the temporary value.
- Fixed a crash of the compiler: code after a `return` that matches a value behind a link and binds a part of it stopped
  it with "no entry found for key".
- A data race in safe code is fixed: after `swap(&mut f, &mut g)` of two futures (or `replace`, a `pop` or a store
  through a link to a variable with futures, or `a[0].pop()` on an array of arrays), `f->join()` made the compiler
  believe that the task started into `f` had ended. It could then remove the locks of blocks that this task still ran,
  which corrupted memory. The locks stay now unless the futures are only moved, as in `for t in ts { t->join() }`.
- Wrong values in safe code are fixed: a function used with a function type that has more errors (`fn i64 (i64) !E | G f =
  parse`) returned garbage if one of these errors carries a value, because the two types store errors differently. The
  compiler now puts a function in between that converts the error. It can do so for the name of a function and for a lambda; a
  function pointer in a variable does not convert to such a type any more. Declare it with the larger error type, or pass a
  lambda that calls it: `x => f(x)!`.
- Wrong values in safe code are fixed: a lambda without a declared type that fails with errors of several types
  (`(n) => { if n > 5 { oof G::Val(n) }; parse(n)! }`) returned garbage if one of the errors carries a value.
- `f()!` in a lambda converts the error to the error type that the lambda is expected to have, as in a function: also to a set
  in which an error carries a value, and by an `@implicit` constructor.
- A lambda that is called where it is written (`((i64 n) => n + 1)(3)`) compiles with the full instrumentation (`--hbc=full`),
  too: the code generation reported a call through a value of unknown type.
- A use after free in safe code is fixed for joint assignments that also change a link they go through. With
  `p := &mut *m`, `h := &mut *p` and `h.kid, p.v, p = none, 5, k`, where `k` links to the object in `h.kid`, `p` was still
  taken for a link to the owner of the object when that was destroyed, and the lifetime check was removed. This is an
  error now.
- A needed bounds check could be removed after a joint assignment to a variable with a condition. With
  `mut Q p: p.at < p.n` and `p.at, p.n = z, n`, the compiler compared the new `p.at` with the old `p.n`, and an index
  proven by that read out of bounds. In a joint assignment it relies on no declared condition any more until all places
  are written.
- A use after free in safe code is fixed for lists with a second link into them, e.g. a cursor beside `tail`. If a function
  hung a node behind the target of such a link without looking at the link, the compiler still believed that nothing
  comes behind that target, and `c.next = none` could lose its lifetime check.
- A use after free in safe code is fixed for objects with two links to the same other object, e.g. an item with the links
  `parent` and `window` to the panel that owns it. The compiler could take the paths on which such an item exists for
  impossible, and the lifetime check of its destruction was removed although a link to it was left.
- A use after free in safe code is fixed for owners in an optional of an optional (`?(?*mut Node)`, also by way of a
  generic struct like `Cell[?*mut Node]`). The compiler could take a node for one that lives on although it was destroyed
  as part of such a field, and removed the lifetime check.
- Function pointers that were converted to a type with more errors and written through a cast of a raw pointer are
  followed now. A call could free storage that a link still pointed into without a lifetime check, and a correct program
  could stop with "call through a function pointer outside its target set". That also happened to a program that throws a
  function pointer as an error (`oof f`) and calls it where it is caught.
- Another use after free in safe code is fixed. If a node was destroyed that held an object in an enum payload or another
  field the analysis does not follow, and only a variable (or an array of links in a variable) linked to that object, the
  destruction could lose its lifetime check: the compiler asked only whether links in struct fields point there.
- A use after free in safe code is fixed: passing a link to a function (`take(n)`) made the compiler believe that the
  linked object itself was handed over. It could then prove a rule about links that did not hold, and a child taken out
  of a destroyed structure could keep a link to its parent without a lifetime check.
- Links could break the condition of a `sync` variable: with `sync usize at: at < 4 = 0`, a function that took `&mut at`
  as a `&mut sync usize` could store any value, and an index proven by the condition read out of bounds. Such a link is
  an error now, as it is for other variables; change the variable in a `lock` block of its own.
- A `sync` optional that was `none` and was filled through a `&mut sync` link or by a task was not destroyed at the
  end of its scope: its destructor did not run, and its memory was never freed.
- A `@pure` function can no longer take a `&mut sync T`, just as it cannot take other mutable links.
- Links made from a raw pointer that is kept in a field, a tuple, an array element or the payload of an enum are checked
  again: if the struct could hold links as well (`struct Mark(#mut Q raw, ?&i32 other)`), or if an object kept its own
  address, the destruction of the target and moving an owner into its own object went unchecked, and the program could
  read freed memory. Raw pointers in variables were not affected.
  Kept in a field, a raw pointer to a payload bound in place (`if Slot::Full(q) = &mut e { m.raw = &mut q as #mut Q }`)
  is an error now, as it already was in a variable. In return, the address of a variable of a loop body may be kept in a
  field that outlives the body.
- A double free in safe code is fixed: `for x in a` moved the elements out of a growable array although a link to one of them
  still existed, and a write through that link freed what the element owned a second time. The loop now has the relocation
  check of `pop`, once before the first element. Some correct programs panic there now: the check counts every link into the
  elements that still exists when the loop starts, even if the body would clear it before using it. Clear such a link before
  the loop, or link to an object that the element owns.
- `?.` and `?->` may follow a call that can fail: `data := r.json()?.get("data")?.to_str() else { .. }`. If the call
  fails, the rest of the chain is skipped and the chain is `none`, so one `else` handles "failed" and "missing". The
  error is destroyed; use `catch e { .. }` where its reason matters. A call at the end of a chain still needs `catch`,
  `!` or `!!`. The errors about a call in front of an `else` (`f().g() else x`, `f()!.g() else x`, `f() else x`) say
  that `else` handles `none` and not an error, and offer `?.` or `catch`, which editors insert.
- A task that the initializer of a shared global starts has its own `@tls` variables now, initialized before it runs,
  as the reference says. Before, it read variables without a value, which crashed if they owned something.
- Fixed two wrong proofs about floats, which could remove a needed check in safe code. A literal of the type `f32` was
  compared by the digits that are written instead of by its value: `0.0999999999999` counted as smaller than `0.1`,
  although both are the same `f32`. And behind `if x != x` with a constant NaN in `x`, every condition counted as proven,
  because the compiler took the branch for unreachable.
- In conditions, a literal that is too large for `f32` or a whole number that a float cannot represent exactly is an error
  now, as it is everywhere else (`a < 1e39`, `a < 16777217`).
- `time::now()` gives the current date and time in UTC, a `DateTime`, which formats as `2026-12-24 20:53:48`.
  `DateTime::from_unix(secs)` and `.unix_secs()` convert it from and to seconds since 1970.
- More types of the standard library can be formatted: `Instant`, `process::Output` and `Code` of `std.meta`.
- `xs.sort_by(x => key)` sorts by a key, which is computed once per element, and `xs.keep(x => cond)` removes the other
  elements from a growable array.
- `sum`, `fold` and `reduce` on slices: `items.sum(i => i.price)`, `xs.fold(1, (acc, x) => acc * *x)`. An integer sum
  that does not fit in its type panics like `+`, and the report lists this check.
- Methods of slices, arrays and growable arrays that take a function: `any`, `all`, `find`, `position`, `count`, `map`,
  `filter`, and `min` and `max` with a key. `words.min(w => w.len)` is a link to the shortest word, the first one if
  several are equally short. The function gets links to the elements, and none of the methods needs runtime checks.
- The report also lists the integer operations inside library functions that may panic, at the call in your program, for
  example `(0..=n).len()`, where the number of values may not fit. Before, such a program had `0 checks`.
- The types of lambdas are inferred in calls of generic functions: in `smallest(words, w => w.len)` with
  `?&T smallest[T, K: Ord]([]T xs, fn K (&T) key)`, `w` gets its type from `words` and `K` from the body of the lambda.
  Before, `w` needed a type or the call the type arguments. Lambdas are looked at after all other arguments. A type that
  stays open is one error, at the parameter of the lambda, and its hint shows how to write the type. Among functions with
  the same name, a lambda selects one that takes a function with as many parameters.
- A further use after free in safe code is fixed: if a node was moved into the node it used to own
  (`a.next = none`, then `g.spare = [none, some(a)]`) and that one was destroyed, a link to the first could lose its
  lifetime check. The compiler took the former owner for an object that survives. The same held for the payload of an
  enum and for a node further up the list. A link from a child to its parent had the same fault where the parent was
  destroyed inside an array or an enum of another node, no matter whether it was moved there, created there or had been
  there all along and only the child was taken out.
- One more use after free in safe code is fixed: if a growable array links to structs stored *inside* the nodes of a list
  (`marks.push(&mut node.mark)`), destroying a node could lose its lifetime check although the array still linked into
  it. The compiler only asked about arrays that link to the nodes themselves.
- Another use after free in safe code is fixed: a function that wrote through a link to a struct stored *inside* a node
  of a linked list (`&mut node.mark`), destroyed the node and used the link again could lose the lifetime check of the
  destruction. The compiler took the struct for an object of its own, because nothing in the function said that it is
  a part of the node. The same held for a struct in an array or a tuple of the node.
- A use after free in safe code is fixed: with a link to a struct that is stored in an object (`k := &mut node.mark`),
  the compiler did not see that `node.mark = Mark(..)` changes what `k` reads, and could take a branch for impossible
  that is taken. The lifetime check of a destruction behind it was removed then. The same held where the struct lies
  deeper inside the object, in an array or in a tuple, and for an optional struct that was set to `none` after its
  payload had been used.
- Fixed a memory-safety hole of const parameters: a value that a generic function computes for another one
  (`pick[M - 1]()` with `u8 M` = 0) could lie outside of the parameter's type. The analyses then took `M` as -1 while
  the program ran with 255, so a bounds check could be removed that was needed. Such an instance is an error now,
  which names the value and the instances that lead to it. So is an undefined value (`pick[10 / M]()` with `M` = 0,
  before an internal error of the compiler) and a function that needs ever new instances of itself (`f[N + 1]()` in
  `f[usize N]`, before the compiler ran out of memory).
- Fixed a memory-safety hole of collecting loops: a `for` loop that collects into an array wrote its elements
  without a check and relied on a count that could be wrong. In a function with the const parameter `N` and a global
  of the same name, `for i in 0..N => i` took its length from the global and ran as often as the parameter said, so
  `f[3000]()` wrote 3000 elements into an array of 2; a bound such as `~10u8 as u16` was counted with a wrong value
  (see below). Such loops wrote past the array or left a part of it uninitialized, also with `--hbc=full`. A bound
  that names a const parameter is no constant now (the loop gives a growable array). Where the loop is built, the
  compiler computes the count once more from the loop itself; a loop that it cannot see filling its array checks
  every write and that the array is full at the end, with bounds checks that appear in the report.
- Fixed `break` and `continue` in the condition of a `while` loop: the type checker took them for jumps of that loop,
  the generated code for jumps of the loop around it, or the compiler stopped with an internal error if there was
  none. They belong to the `while` loop. A collecting loop around one could return an array that was not full.
- Fixed the values of constant expressions: they were computed as numbers without the types of their operands, so
  `u64 HALF = ~0u64 / 2` was 0 and `u8 K = ~0u8 / 128 + 1` was 1, in the generated code, in the facts of the
  analyses, in array lengths, in associated constants and in the interpreter alike. An operator computes in the type
  its operands show now, else in the declared type of the global, with the same rules as in a function: `200u8 + 100`
  and `1u8 << 9` are errors, `200u8 << 1` is 144, `250u8 +% 10` is 4. The wrapping and saturating operators are
  constant expressions too. The operand of a conversion computes as in a function, so `[u8; (1 << 40) as usize]` is an
  error (the shift of an `i32`). Lengths and discriminants without types are still computed as plain numbers.
- A constant expression without a value is reported once, at the operation that fails, also if it stands in a global
  that a length or a discriminant reads: the error shows the reads that lead there, says which operand gives the
  operation its type, and the hint is an expression that works, e.g. `S as usize * 100`.
- A lifetime check that stays only because a destructor may store a link into the destroyed value names this destructor,
  in the report and in the error of strict mode. Before, strict mode suggested the `assume unlinked(b)` that was already
  there, while a warning called the same `assume` unnecessary.
- Fixed two more memory-safety holes of `unlinked`. After `n := &mut o` and `assume unlinked(*n)`, an assignment to `o`
  itself (`o.at = some(c)` with a linked `c`) did not end what the `assume` states, so `*n = ..` destroyed the linked
  object without a check. And a variable that a link points to took over `unlinked(b)` with the value of `b` (`a = b`),
  so the link outlived the variable.
- Fixed a memory-safety hole of `unlinked`: after `assume unlinked(x)` (or in the branch of `if unlinked(x)`) the
  compiler removed the check of destroying or overwriting `x` although a destructor that runs before this check may
  store a link into what `x` owns, or move a linked object into it; the link then read freed memory. The check stays
  now unless every destructor of `x` leaves its value without such links. The same holds for an optional that is `none`
  before a destruction whose destructors may fill it.
- Fixed uses after free where a function hands a structure on while its caller links into it: a function puts a list it is
  given into a global through a link (`shelf.put(list)`), returns a link into a list it has just put away, takes a list
  from a place that only its caller knows, or destroys a value whose destructor puts the list away. The compiler took
  the list for one that still belongs to the caller's variables and could remove the lifetime check of a node that is
  reached through the global as well. Now storage counts as gone unless every place it may be put in is known.
- Fixed a use after free with two destructors in one destruction: the destructor of a value stores a link to a part of
  the value in an object it owns, and the destructor of that object then moves a linked object through this link into
  the value that is being destroyed. The compiler looked at the links from before the destruction and removed its
  lifetime check; now it takes what every destructor leaves for the next ones into account.
- The destructors of a global's value all run before any part of the value is freed, as for local variables. Before, a
  destructor that followed a link to another part of the same global could read freed memory, also with `--hbc=full`.
- An array of linear elements, such as `[Future[i32]]`, must also be empty after the destructors that run in the same
  destruction. A destructor could add a future to the array when its scope ended, and nobody joined the task.
- Fixed a memory-safety hole of constant indexes: an index written as a typed literal (`tab[200u8]` into a
  `[u8; 100]`) was neither rejected nor checked at run time, and neither was a plain literal into an array whose
  length is a const parameter (`xs[5]` in `u8 sixth[usize N](&[u8; N] xs)`, called with two elements); both read
  and wrote past the array, also with `--hbc=full`. A typed or converted literal beyond a known length is the same
  error as `tab[200]` now, and a constant index goes without the run-time check only if it is below the length of
  the array in that instance.
- A type whose values need more than 2^60 - 1 bytes (1152921504606846975) is an error: "type is too large:
  `[u64; 2305843009213693952]` needs at least 18446744073709551615 bytes", at the variable, field or variant that
  mentions it. Before, the C compiler rejected some of these programs ("array is too large") and `oofc check`
  accepted them. A length of an instance that does not fit a `usize` is called "too large" (it was "negative").
- The released compiler checks its own arithmetic: a computation of an analysis that leaves its range stops the
  compiler with an internal error instead of going on with a wrong number, which could count as a proof. A panic of
  the compiler ends with the request to report it with the program.
- A constant length that does not fit `usize` is an error ("the length 18446744073709551619 is too large"); before,
  `[7u8; 18446744073709551615 + 4]` was an array of 3 elements. A shift in a constant expression that loses bits
  (`3 << 127`) is an error like any other overflow; before, the bits were dropped.
- Fixed an unsound case of the conditions: a comparison of two exact results whose bounds lie far apart could remove
  the check of a later division, of other arithmetic or of an index. In `x := r * 9223372036854775808`, `y := c - a`
  (of `usize` values), `if x <= y { 100 / r }` the compiler knows that `x` is at most about 2^127 and `y` at least
  -(2^64 - 1); it computed the distance between the two bounds past the range it computes in, took the wrapped number
  for a fact, and everything followed from it, also "`r` is not 0". A distance or a sum of offsets that does not fit
  is no fact now.
- An optional slice that holds an empty slice is `some`, also if the slice has no storage (`[]`, a view of a growable
  array that never allocated). It read as `none`, both after `some(s)` and after a store into the payload (`o?! = s`,
  through a binding or link to the payload, `swap`, `replace`, the result of a call or a join).
- Copies of values that store links are counted whatever they are stored in. Some were not: a struct, tuple, enum or
  array with links in `some(..)`, also when it is converted to `?S` or returned by `swap_remove`; `[x; n]` of a temporary;
  and arrays of more than 64 elements or values nested more than eight levels deep. The linked object could then be destroyed
  while the copy existed, and the program read freed memory, in the default mode and with `--hbc=full`. Now the
  lifetime check stops it.
- Fixed: the compiler removed the ownership check of a store through a link read from a link variable that was
  redirected through a link to it (`&mut &mut Node lm = &mut m`, `*lm = ..`); such a store could close an ownership
  cycle without a panic. The check stays now.
- Taking a value out of a place is checked like a write to it. Before, a shared arm on an optional (`if some(q) = &o`)
  did not keep its value: `o?!`, `o else d`, a call that takes `o`, or a function that is given `&mut o` could take it
  while `q` still linked to it, and `q` then pointed to an object that was gone. The access check stops
  this now; before, the program could crash also with `--hbc=full`.
- Warnings and advice also show while the program has errors. Before, one broken function hid the warnings, the runtime
  checks and the inferred attributes of all others. Now the editor and `oofc check --report` show them for every
  function that the errors do not affect: not for the broken function and its callers, whose checks may change with the
  repair. The errors still show first. A program with errors is still never built or run.
- `bounds`, the category of `@strict`, `@static` and their flags, includes the bounds of slices: `xs[lo..hi]` is an error
  if the compiler cannot prove `lo <= hi && hi <= xs.len`. Before, no category included them, not even `all`.
- A destructor that changes storage which a destruction is walking is stopped (preview). An implicit destructor that
  popped, pushed, cleared, overwrote or swapped the elements of a growable array being destroyed, reached through a
  link, made the walk destroy a value twice or read freed memory. Such a change now stops the program with the
  frozen check `F`, which names the walk. The check is static wherever its function cannot run during a destruction.
  It does not cover every such change yet; the book lists what is missing (`hbc/destruction.md`, "Frozen storage").
- Overwriting runs the destructor of the old value after the store (preview, *since 0.0.10*): `p = e` evaluates `e`,
  stores the new value and then destroys the old one, so its destructor sees the new value in `p` and never a half
  destroyed place. Before, the old value was destroyed first; a destructor that replaced an owner above the place
  could destroy it a second time. Old values without a destructor (and without futures) are destroyed as before, at
  no cost (book: `ownership/lifecycle.md`, "Overwriting"). A joint assignment `p, q = x, y` stores all new values
  first and then destroys the old ones, in the order of the places; before, a destructor could run between the
  stores, see a field condition broken or free the array the next store went into. A joint assignment of fields with
  conditions may now write any number of values of move types (before: at most one).
- Errors of conditions show a counterexample in more cases, on a line of its own directly below the code:
  "Counterexample: for `price = 401`, `count = 10` the result is 4010, and `4010 <= 4000` is false". The compiler runs
  the function with the inputs that the solver proposes and with other likely ones, so there are counterexamples now
  for branches, early returns, loops, slices (`a = [0]`) and calls such as `n.min(8)`, and every one is confirmed by a
  run. A condition that "never holds" shows the value too ("`small` returns 3, and `3 < 3` is false"). Programs without
  errors do not compile slower: the search starts only when a condition is not proven.
- The advice for an integer operation that may overflow (`@nopanic`, `@static`, `@strict`, `--report=panics`) says
  where its limit comes from: "4294967295 is the largest `n` for which `n * n` fits in `usize` (64 bits); any smaller
  limit works too". If the operation is part of a condition, the first help is the test in front of it
  (`n <= 4294967295 && n * n <= seats.len`), which editors insert. The other forms are written with the operands of
  the program (`n.try_mul(n)`), and a function that returns `u1`, an optional or a result is not advised to return an
  optional. The help for `-x` named the method `checked_neg`, which does not exist; it is `try_neg`.
- A help that only repeated the title of a quick fix is no longer printed; editors show the fix as before.
- `Formatter` is no longer a copy type. An implementation of `Fmt` could store a copy of the formatter and write to it
  after the text had been freed (a use after free in safe code); `x = *out` is now an error. Implementations that write
  to `out` or pass it on compile as before.
- Messages explain themselves instead of naming files of the documentation: the note of an unproven condition says
  what the compiler proves conditions from, the error of an unknown library module lists the modules there are, and
  hovers name the page of the reference (`Language reference: Capabilities`).
- Options that were silently ignored now work or are errors that say why. `--warnings=error` also holds for
  `oofc test`, `poof test` and `oofc check-fn`: a program with warnings runs no test. `--time-passes` also works for
  `oofc test`, `oofc check-fn` and `oofc run --interpret`. Errors are: `--schedule-seed` without `--interpret`; `-g`,
  `--link-lib`, `--link-search` and `--runtime-asserts` with it; the options about the report and `--reaching` with
  `--no-tests` for `oofc check-fn`; and `-o` without a path.
- `oofc test` and `poof test` print the report that `--report` or `--report-file` asks for, before they run the tests;
  they ignored these options before. The report includes the checks in the test functions.
- `@strict` accepts the categories of `@static`: `@strict(bounds)`, `@strict(arith)`, `@strict(stack)`,
  `@strict(all)` and combinations, `--strict=<categories>` for the whole program and the key `strict` in `poof.toml`.
  A check of the category that the compiler would insert is an error, but the program may write it itself:
  `@strict(bounds) u32 at([]u32 xs, usize i) { assume i < xs.len; xs[i] }` compiles, and `@static(bounds)` rejects it.
  Plain `@strict` and `--strict` are unchanged. Declarations of a function, its `impl` block, its module and the
  flags combine: the strictest mode applies, and the categories add up. The error offers the missing precondition
  and, where the condition can be written, the `assume` (`assume i < xs.len`, `assume d != 0`), which editors insert.
- Fixed (memory safety): a check on an object that unsafe code views as a value of another type (`&mut *p` for
  `p = &mut *a as #mut A as #mut B`) did not find the object's metadata if no check named the type `A`, and passed.
  Such objects keep their metadata now (preview).
- Fixed (memory safety): a link `&*p` for `p = &*a as #A as #B` did not keep the destruction of the `A` from being
  proven safe in optimized builds. Links into storage that unsafe code uses as another type count against that storage
  now (preview). Using an object as a value of another type is still undefined behavior; programs without such uses,
  and pointers that only come from foreign code (`malloc`), are not affected.
- The language server checks an open module only with its program (preview): a module opened next to the program
  that contains it, whose file name sorts first, was checked a second time as a program of its own. The diagnostics
  after an edit of a module of a 14,000-line program arrive after about 3.0 s instead of 4.1 s.
- An edit stops the language server's check of the older text sooner (preview): the object invariants, the checks
  proven by conditions, the overflow ranges and the call summaries stop at their next function, not at the end of
  the analysis (on a 50,000-line program up to 8 s later).
- Fixed (memory safety): a struct with a destructor of its own whose field moves away on one path only
  (`if early { take(p.x) }`) lost the links in its other fields for the analysis when its destructor ran, although the
  fields are destroyed later. A value between the two that `p.y` still linked to was destroyed without a check, even
  with `--strict`. The links now count until the last part of the struct is destroyed.
- Fixed (memory safety): a destructor that removes elements through a helper function could free an object that another
  variable of the same scope still linked to, for example a node taken out of the tree before. The variables that end
  together counted as gone before their destructors ran. They count until the last destructor ran now, and the lifetime
  check in the helper function stops the program.
- Fixed (memory safety): a destructor that left a link into storage its value owns in the value itself
  (`self.own.at = some(&*self.r)`), which a destructor running after it in the same destruction moved on
  (`self.out.at = self.at`), left a dangling link without a check: the destruction gave every destructor the links
  of the value from before any of them ran. It now composes them in sequence (to a fixpoint), and a link a
  destructor leaves in its receiver is a lodged link of the destroyed value.
- Fixed: an `@implicit` destructor used as a function value is a compile error now (before, the analyses did not
  see the calls through the pointer, and the backends rejected the program).
- Fixed (memory safety): the destruction of the globals after `main` (and of a thread's `@tls` globals when it
  ends) ran destructors that could reach globals destroyed before, unchecked: a destructor that read such a global,
  or followed a link into one, read freed memory. The teardown order is now specified (reverse initialization
  order, `@tls` globals before the shared ones; book: `items/globals.md`, "Teardown order"), and code run by the
  destruction of a global that uses a global destroyed before it, or may follow a link into one (judged by type),
  is a compile error with the hint to declare that global first.
- Fixed: replacing a growable array by the result of one of its own methods (`x = x.concat("b")`,
  `p.name = p.name.to_upper()`) failed its lifetime check at run time, as the slice of the receiver passed to the
  method stayed counted until the end of the statement. A link that is only passed to calls which can neither
  return nor store it now ends with the last such call, so these assignments need no check; a slice that a callee
  returns or stores keeps the old value counted as before.
- Fixed (memory safety): an `@implicit` destructor runs on a copy of the destroyed value, and a link into that copy
  (`self.h.at = some(&self.room)`) that it stored elsewhere dangled once it returned, unchecked even with
  `--hbc=full`. The end of a destructor that links into `self` is now a lifetime check on the copy (`L`, proven
  where no such link leaves the destructor; no check count in the test corpus changed).
- Fixed (memory safety): an `@implicit` destructor that stored a link into storage its receiver owns behind a link
  the receiver holds (`self.h.at = some(&mut *self.r)`, also through a callee) left a dangling link without a
  lifetime check: the destruction that ran it did not see the link, and freed the storage right after. The
  destruction now treats such a link as a link into the destroyed value, so its check stays (or the program is
  rejected where a variable read afterwards may hold the link); the error names the destructor.
- Pass arrays to slice parameters without `&` again (D-2026-12-22q): an array `[T; N]` or a growable array `[T]`,
  a place or a temporary value, converts implicitly to a shared slice `[]T` once more, so `total(week)` and
  `Url::parse(f"{scheme}:{rest}".to_str())` compile without `&`. The conversion is the same borrow as `&a`, which
  stays valid (code migrated to `&a` needs no change), and the report lists the same checks for both. A mutable
  slice `[]mut T` still needs `&mut a`; passing the list itself is an error whose fix writes the `&mut`.
- A call whose aggregate result goes to a whole local that nothing else reaches during the call (the local is no
  argument of the call and its address is never taken) writes the result straight into that local, and a function
  builds its aggregate result in the address it returns it through: the copies of the result after the call and at
  the `return` are gone.
- The C runtime gives no empty slice, which may have no address, to `memcpy` or `memchr` (empty text writes, an
  empty path or variable name, an empty `leave` sequence of the raw terminal): the calls were undefined behavior
  even for no bytes. A test builds the runtime's edge cases with AddressSanitizer and UndefinedBehaviorSanitizer.
- The runtime in oof is the default (D-2026-12-22j, 0.0.21 preview): every program links the runtime library for
  text buffers and the integer, `bool`, `char` and string formats; `OOFC_RUNTIME=c` selects the C runtime's
  versions instead, kept for one release as the oracle.
- The runtime library (D-2026-12-22j, 0.0.21 preview): the exported runtime functions in oof (`rt.text`, `rt.fmt`)
  are compiled once per compiler, clang and flags into the cache of the compiled runtime; `OOFC_RUNTIME=oof` links
  them into every program instead of the C runtime's versions. A module of `rt` with exports has no globals and no
  string literals, since the library takes nothing from a program's C parts.
- Formatting in oof (D-2026-12-22j, 0.0.21 preview): the runtime module `rt.fmt` writes integers in every radix,
  `bool`, `char` and strings padded to a format specification, exported as `oofrt_fmt_*` (floats stay in C). A
  differential test compares it with the C version on 4008 values and specifications.
- Text buffers in oof (D-2026-12-22j, 0.0.21 preview): the runtime module `rt.text` holds the buffers behind
  `.to_str()` and `std.fmt`, exported as `oofrt_text_*`; the C runtime keeps weak definitions, which programs link
  until the compiled runtime layer is cached (a differential test compares both versions on 200 sequences of
  writes). The stack bounds count an exported function's frame like that of the weak C definition it replaces.
- Exported runtime functions (D-2026-12-22j, 0.0.21 preview): a function of the runtime written in oof becomes
  callable from C with `@export("oofrt_x")` (only in modules of `rt`; a C signature, a symbol starting with
  `oofrt_`). The LLVM backend defines the symbol as an alias of the function, every program using the module
  compiles it, and hybrid borrow checking treats it as called with unknown arguments.
- The runtime in oof begins (D-2026-12-19a, D-2026-12-22j, 0.0.21 preview): a new liboof layer `rt` holds the parts
  of the runtime ported from C, compiled with each program that uses them by its backend. The layer is always
  compiled in `@static(all)` mode (a check left in it is a compile error), and the report's summary counts the
  runtime functions and their `unsafe` contexts (e.g. `; the runtime in oof: 7 functions, 2 unsafe contexts, no
  checks`). The first module is `rt.decimal`: `f64::parse` and `f32::parse` read numbers with it instead of the C
  runtime, reaching `strtod`/`strtof` through the runtime's system table `rt.sys` rather than C headers (a
  differential test compares it with the C version on 20019 texts).
- Generic supertraits (D-2026-12-22o, preview): a supertrait may be a generic trait with arguments in terms of the
  declaring trait's parameters, `trait Counted: Source[u32]`, `trait IndexMut[K, V]: Index[K, V]`. Impls need the
  supertrait's impl with the substituted arguments (the error names them), and provided functions and generic code
  bounded by the trait call the supertrait's members with them. `IndexMut[K, V]` now requires `Index[K, V]`, so a
  type with only `IndexMut` is an error instead of being indexed through it. A trait in scope brings its supertraits
  into scope for method calls on concrete types.
- `oofc run` checks and reports in the same invocation (preview): the diagnostics follow `--diagnostics` and
  `--color`, and the report that `--report` requests goes to standard error (standard output is the program's), so
  `oofc run --interpret --report` shows the report and then runs the program, as `oofc check` and a run did in two.
  `--report-file=<path>` (`build`, `check`, `run`) writes the report to a file instead, JSON unless `--report` names
  another form; it is written only for an accepted program, after the diagnostics and the summary and before the
  program runs, so a tool that watches it can tell the compiler's output from the program's. A program with errors
  is not run (exit code 1, no report file).
- Checked preconditions (D-2026-12-22l, *since 0.2.10, preview*): a call whose precondition the compiler cannot
  prove is no longer an error. The compiler checks the condition at run time right before the call and lists the
  check in the report, category *precondition* (`C0001`), with why it is not proven (the failing inputs, where the
  solver finds some) and how to remove it: guard the call (`if x != 0 { div(10, x) }`, also as an editor fix), add
  the condition to the caller's own preconditions, or require proofs with `@static`. A failing check panics with
  the call's location and the condition (*the precondition `x != 0` of `div` does not hold*). Proven calls stay
  free, and the callee still relies on its preconditions. `@static`, `--static` and strict mode keep the old error,
  now with a note that it would be checked otherwise; a `@nopanic` function cannot contain such a check. Calls
  through function pointers with conditions are checked at the call as well. Postconditions, loop invariants, the
  conditions of variables and fields and `ensure` stay static.
- Preconditions of trait implementations; `q[i]` and `m[&k]` like `a[i]` (D-2026-12-22l, *since 0.2.10, preview*):
  an implementation of a trait member may state its own preconditions, also stronger ones than the trait's
  (`u32 .pick(usize k: k < 3)`); every call names the implementation, in generic code once instantiated, and is
  checked against them at the call. `Deque.index`/`index_mut` require `i < this.len()` and `Map.index`/`index_mut`
  `this.contains(key)` (`Deque.len` is now `@pure`; `contains` is pure where the key's `Hash` and `Eq` are, and a key
  type whose `Hash` has side effects keeps the old behaviour, without the precondition): `for i in 0..q.len() { s += q[i] }` and
  `if m.contains(&k) { m[&k] }` have no checks, also none inside the implementations, and an unproven `q[k]` or
  `m[&k]` has one reported precondition check at the call, which panics there. Fixed: a test of a method call on a
  link (`if b.has(k)`) did not prove the same call in a precondition of a method called on it (`b.get(k)`), and the
  `@pure` functions of the library that only a condition calls were left out of the program.
- `oofc check-fn <file> <fn>` (D-2026-12-21k, *since 0.2.9, preview*): runs the tests whose `@test(sut = ..)`
  covers the function (`--reaching`: also those whose systems under test call it; `--no-tests`: none), then lists
  everything that can go wrong in the function and the functions it calls, in groups — what may panic (the checks that remain, allocations, the stack,
  the preconditions of calls), what is assumed (`assume`, postconditions, loop invariants), what is trusted
  (`unsafe`, foreign calls, calls through pointers, proofs by the solver), what may not halt and what waits for input
  or other threads — each with its place, the chain of calls that reaches it, why and a hint. For everything that may
  panic, a search tells whether it fails (for an input, shrunk to the boundary), cannot fail or stays open: the facts
  of the conditions and z3 decide the arithmetic, bounds and measure checks of the whole call tree, and the MIR
  interpreter runs the function with the inputs its preconditions admit (every one up to 65536; pure functions
  only, unless `--allow-effects`; within `--budget`). Nothing is removed: a site that cannot fail gets a suggestion
  that lets the normal build prove it. `--own` lists only the function's body and its calls by what the callees may
  do; `--json` prints the result as JSON; `--require-proof` makes an open entry exit code 3. See the compiler
  reference, "`oofc check-fn`".
- Example `examples/args` (D239): a command-line parser as a library annotation. `@impl(Parser)` on a struct with
  `@arg(short, help, default)` on its fields generates `parse_args` (flags, values, defaults, numbers, required
  options, `--help`) and `help()` at compile time; the generated parser needs no runtime checks.
- Expansion view (D239, 0.0.18 preview): in the editor, hovering over the trait of an `@impl(Trait)` whose generator
  ran shows the code the generator produced.
- Generators run (D239, 0.0.18 preview): `@impl(Trait)` of a trait whose generator a library declares runs the
  generator at compile time on the interpreter (sandboxed: no input or output, at most 10 million steps and 256 MiB)
  with the description of the type as written, and adds the code it returns to the type's module. The code is
  type-checked, checked for memory safety and reported like written code; its errors and report entries are shown at
  the `@impl(..)` with the generated line as a note. Names in a template resolve in the generator's module (it may
  call the library's private helpers), the user's names from the description where the user wrote them. `f.attr[h]`
  reads a helper attribute as its record (`?h`; the declaration declares the struct `h`), `meta::error(span, msg)`
  reports an error at the user's code, and a panic, the step limit or input or output in a generator is an error
  that says why. `std.meta::Code` is the code as text now (`Code::empty()`, `.copy()`, `meta::ident`, `meta::text`,
  `meta::int`, `meta::source`); the warning that generators do not run is gone.
- Templates of generators (D239, 0.0.18 preview): `code { impl Count for $(ty) { .. } }` is a
  `std.meta::Code` value, the content with its holes `$(e)` / `$name` numbered and the spliced codes. The compiler
  checks the content's syntax with the holes in place (items, members of an impl or statements) and that every hole
  is a `Code`; `code` stays an ordinary name elsewhere.
- Helper attributes of generators (D239, 0.0.18 preview): `attr(field) for Parser arg(?char short, [char] help)`
  declares `@arg(..)`, data for the generator of `Parser`, written on a type declared `@impl(Parser)`, its fields,
  variants, methods or their parameters. Fields, enum variants and parameters take attributes now (only helper
  attributes). The compiler checks every declaration and use (unknown name, missing `@impl`, wrong place, argument
  names, types and constants) and keeps the values for the generator.
- Generators (D239, 0.0.18 preview, first part): a library declares a free function `@implements(Trait)`
  (`Code derive(&Struct s)`, with the descriptions of `std.meta`) the generator of its trait, and `@impl(Trait)` on a
  struct or enum requests the impl from it. The compiler checks the declarations (one generator per trait, its
  signature, the kind of type it serves) and records the requests; it does not run generators yet (that needs
  compile-time evaluation), so a request is reported with a warning.
- Compile-time evaluation, `@const` (D238, *since 0.0.17, preview*): where a constant is needed, calls with constant
  arguments are evaluated by the compiler on the MIR interpreter: array lengths and repetition counts (`[T; f(3)]`),
  values given for const parameters (`Matrix[f64, size(2)]`) and initializers of immutable integer or `char` globals.
  `@const` on a global requires it, with an error that says why a value cannot be computed (an `extern` call,
  `unsafe`, shared storage or tasks, a global read that changes at run time, output, a panic, or the step limit of
  10,000,000 steps) and labels the code; a module-level `assert(cond)` is a static assertion. The values are
  computed in stages before type checking, ordered by what their computations may use, so a value may depend on a
  type whose length was computed before; values that need each other are one error labelling the whole cycle.
- The error about a private field, function or constructor used in a `@test` names the `@test(sut = ..)` that
  makes it visible (preview), e.g. `@test(sut = office::Office)`; outside of tests it does not.
- Casts keep facts (*since 0.2.8*, preview): `d = x as T` of integers is `x` where every value `x` may have fits
  `T`: always for a widening cast (`sold.len as u64` keeps `sold.len > 0`, so `total / sold.len as u64` needs no
  division check), for a narrowing or sign-changing cast only where the facts bound `x` to the range of `T`
  (`len <= 1000` before `len as u32`; `x >= 0` before `x as u64` of an `i32`). A cast that may wrap gives no fact.
- Facts about `@pure` calls across the conversion of an array or growable array to a slice (preview): two slices
  of a whole array are the same argument, so `if valid(&ticket) { admit(&ticket) }` proves the precondition
  `valid(ticket)` of `admit`; a write to the elements, a `push`, another array or a part (`ticket[1..]`) still end
  or give no fact. Condition texts write link arguments of calls without doubled parentheses (`valid(&ticket)`, not
  `valid((&ticket))`).
- The error of a `@halts` function that waits for input points to `@halts(input)` (preview): a call of a function
  that only waits for input says "which waits for input" instead of "is not proven to halt", and the hint to prove
  such a function (which cannot be proven) is left out.
- Loops that input ends (*since 0.2.8*, preview): a loop that is not proven otherwise and ends by what a wait for
  input returns (`while io::stdin().read_line(&mut line)`, `while console::read(&mut b)! > 0`) waits for input, also
  through functions that only wait: `@halts(input)` and `halts = "all"` accept it, and the library's `read_line`
  halts once its input arrives. Fixed: `@halts(input)` was checked only in programs that declared some function
  `@halts`, so `--halts=all` and the default disagreed about the same function.
- Indexing traits (D-2026-12-21h, preview): `x[k]` on a user type is `*x.index(k)` of the prelude's generic trait
  `Index[K, V]`, and `*x.index_mut(k)` of `IndexMut[K, V]` where the element is changed (assignments, compound
  assignments, `&mut x[k]`, `mut.` methods, nested `m[a][b] = v`). A type may implement `Index` for several key
  types; the key's type selects the impl. The calls return links and are analysed like any method returning a link
  into its receiver, with the index expression named in the report; arrays, growable arrays and slices keep their
  built-in indexing. `Map` (`m[&k]`) and `Deque` (`q[i]`) implement both traits. Changing `x[k]` of a type without
  `IndexMut` is an error that labels the `Index` impl and shows the missing one. The error for moving a value out
  of a temporary place names it as "a temporary value" instead of `` `*a temporary` ``.
- Float counterexamples (0.2.8 preview): an unproven condition that compares floats is searched for inputs that
  break it like an integer one, with the IEEE 754 semantics of floats (rounding, underflow to 0, overflow to infinity,
  infinities and NaN), and the error shows them exactly and briefly: ``the postcondition `div != 0` of `div` does not
  hold``, *for a = 1e-45, b = 2.0 (allowed by the preconditions) the result is 0.0*. Special values are tried first,
  which keeps the search cheap even for an `f64` division. Every error of such a condition also gets a note that
  float arithmetic rounds and that float conditions are never proven from arithmetic. Proofs still never use floats.
- Assumed conditions in the editor (0.2.8 preview): the check of an `assume` (a statement or a postcondition
  `assume c`) is marked like any other runtime check, as an information note at the condition (``runtime check S0001
  in `div`: the program assumes `div != 0`, and checks it at run time``). It may panic, but the report lists it only
  with `--report=all` (D157), and the editor showed the report's default contents; it now adds these checks.
- `poof run` and `poof build` summarize the runtime checks (D-2026-12-22m, 0.0.22 preview): after a build, one
  line counts the checks per category with the change since the last build of the mode (`runtime checks: 2 (2
  bounds); +1 / -0 since the last build`), followed by the checks that are new, with location and reason, on
  stderr. The report of each build is kept in `target/<mode>/report.json`; checks are matched between builds by
  function, kind, category, operation and message, with the line relative to the function as tie-breaker, so
  shifted lines do not make checks new. `poof check` prints the diagnostics and the full report; `poof report` is
  now its alias. The `report` setting gets `"new"` (the default) and `"summary"` (the line only; the default of
  `release`) besides `"off"` (now: nothing on builds), `"text"`, `"json"` and `"all"` (the full report on builds,
  as before); `--report=<setting>` overrides it per command.
- Repetition of `Clone` values (*since 0.0.10, preview*): `[x; N]` and `new [x; N]` accept a value of a move type
  implementing `Clone`. `x` is evaluated once, cloned `N - 1` times and moved into the last element (destroyed for
  `N = 0`), also in generic code bounded by `T: Clone`. A move type without `Clone` is an error that proposes
  `@impl(Clone)` or the bound, instead of "not supported yet".
- Supertraits and bounds on trait parameters (the rest of D162, *since 0.0.10, preview*): `trait Ranked: Named`
  makes every ranked type a named one. Each impl of `Ranked` needs an impl of `Named` for the same type, a bound
  `T: Ranked` includes `T: Named` (transitively), and the provided functions of `Ranked` call the members of `Named`
  through `this`. The parameters of a generic trait take bounds, `trait Labeled[T: Fmt]`, which its members may use
  and every impl's arguments must satisfy; provided functions of a generic trait call its other members through
  `this`. Missing supertrait impls, cycles of supertraits and arguments violating a bound are errors that label the
  requirement in the trait's declaration.
- One lambda parameter without parentheses (D-2026-12-22h, 0.0.22 preview): `x => e` is `(x) => e`
  (`apply(2, x => x * 3)`); several or typed parameters keep the parentheses. After the head of `if`, `while`,
  `for` and in match arms, `=>` keeps its meaning (a body or an arm). A bare lambda captures like any closure
  (`each(&xs, x => total += x)`); `x => y => x + y` nests to the right and is rejected, since it returns a closure.
- Sorting any ordered elements (Q118 c, preview): `sort()` and `reverse()` of slices, arrays and growable arrays
  exchange the elements in place instead of copying them, so they need `T: Ord` (`sort`) or nothing (`reverse`)
  rather than also `T: Copy`. A list of owned names (`[[char]]`) or of move structs declared `@impl(Eq, Ord)` sorts
  directly. Text, slices, arrays and growable arrays implement `Eq` and `Ord` element by element (text by its bytes,
  so `"Zoe" < "ann"`), and these comparisons and the sort get no runtime checks.
- The LLVM backend is the default (D72, *since 0.0.19*): `oofc build`, `oofc test`, `oofc run` and `poof` translate
  the functions into LLVM IR and compile it with clang (`OOFC_CLANG`), also without `-g`. Programs behave the same
  (output, exit status, panic messages, report and stack bounds; the test suite runs every program with both
  backends). `--backend=c` still selects the C backend, which is removed in the same version (below).
- The C backend is removed (D72, *since 0.0.19*): every program is built by the LLVM backend, with the same runtime checks, report
  and stack bounds; `--backend=c` is an error with a hint, `--backend=llvm` is accepted and changes nothing. clang
  (`OOFC_CLANG`) now compiles the C parts and the runtime too, and `CC` only links: the stack bounds come from
  clang's frame sizes and the calls in its optimized IR for every part, whichever compiler links, so every build has
  them (before, a C compiler without frame reports left every recursion with its stack check). The test suite, the
  test runs of preconditions and the ThreadSanitizer run build with the LLVM backend.
- No run-time checks of the `sync` lock discipline (owner decision 2026-12-21, preview): the compiler enforces that
  every access to `sync` storage holds its lock in every mode, so the runtime no longer re-checks it, also not with
  `--hbc=full` (the access checks look only at the views of `lock` blocks, match arms and tasks, and the lock word
  no longer records the writing thread). Access checks and view registrations therefore no longer keep the locks
  of uncontended blocks. Instead, a routine ThreadSanitizer run builds every program of the test suite that starts
  threads or takes locks with clang (`cargo test --release --test programs -- --ignored tsan`, see the compiler
  reference, *Testing the compiler*).
- Object invariants beside tasks (preview): a program that starts a task no longer loses every inferred object
  invariant. A struct keeps its invariants if no value another thread may reach (what a task uses by link or copy,
  a task's result, `sync` storage, globals) can hold or lead to it; a value moved into a task counts as staying, since
  it is isolated (check `T`). A doubly linked list, an LRU cache or a tree with parent links beside an unrelated
  `thread::spawn` is back at zero lifetime checks (eight structure programs: 74 checks and 73 counting operations
  fewer), and a list moved into a task needs none either. A list a task reads by link keeps its checks.
- Structures destroyed where they were built (preview): a destruction at the end of a function is proven by the
  types alone if nothing outside the function's frame — what its parameters and result reach, globals, values
  other threads reach, raw pointers, foreign code — can hold a link into a type of the destroyed values. A text
  adventure whose rooms link to each other and to the player in a growable array of `main` is at zero lifetime
  checks and zero counting operations, and the LRU cache benchmark loses its check at the end of `main` (corpus:
  68 lifetime checks and 53 counting operations fewer). A function that receives a value that can link into the
  structure, or that starts a task, keeps the check.
- Slices reach arrays only (preview): a destruction at the end of a function whose parameter is a slice, such as
  `[]char src`, is no longer kept for objects that hold a `char` in a field of their own, since a slice is always
  made of an array; arrays of `char` in the destroyed objects still keep the check. The tiny Lisp interpreter of the
  tests (`user_interp`) is at zero lifetime checks and zero counting operations (it had 1 and 13). A parameter that
  is a link or a slice and ends after the destroyed values no longer hides the end of the function either.
- Sums kept through updates (*since 0.2.8, preview*): `x += e` and `x -= e` (by a constant or by a value the update
  leaves unchanged) keep the equations about sums and differences of the old `x`, restated for the new one (Hoare's
  assignment rule), through joins and loops. The textbook invariants `while left > 0 ensure issued + left == count {
  left -= 1; issued += 1 }` and `for n in requests ensure free + sold == 100 { if n <= free { free -= n; sold += n }
  }` are proven without the solver, and after the first loop `ensure issued == count` follows from the invariant and
  the failed test. Wrong invariants and updates on one path only are still rejected.
- Collecting `for` with `=>` bodies (D-2026-12-22c part B, 0.0.22 preview): `ls := for i in 0..10 => if i % 2 == 0
  => i` collects the even numbers into `[i32]`, as the collecting `for` of D65 does with braces; nested collecting
  loops give nested arrays and are never flattened. A loop that initializes a variable without having a value is
  now one error at the loop, labelling its body (*this `for` loop has no value for `x`*, also for `while` and
  `loop`), instead of an error about a variable of type `u0`.
- Arithmetic of postconditions at calls (0.2.8 preview): callers learn a postcondition's sums, differences
  and products with the arguments in place of the parameters, folded with constant arguments (`left := reserve(8, 3)`
  of `ensure reserve == free - count` gives `left == 5`, also without the solver). The fact engine solves a sum or
  difference for an operand with constant result and operand, relates a defined sum or difference to its operands
  (`a - b <= a` for `b >= 0`) and undoes it (`(a - b) + b == a`), so `ensure reserve + count == free` and
  `ensure reserve <= free` of `free - count` are proven without the solver.
- Const generic parameters (D164, *since 0.0.11, preview*): generic parameters that are compile-time values of an
  integer type, `u1` or `char`, `struct Matrix[T, usize R, usize C]([[T; C]; R] cells)`, `T sum[usize N](&[T; N] xs)`.
  The values are given explicitly (`Matrix[f64, 3, 3]`) or inferred from array lengths, may be computed with `+ - * /
  %` of constants and other const parameters (`[T; N + 1]`), are introduced in impl headers at their positions (`impl
  Matrix[T, R, C]`), and can be bounded by conditions (`usize N: N > 0`), checked at every instantiation. In bodies a
  const parameter is a constant; each set of values is an instance of its own (`sum[i32, 3]`), so the analyses know
  the lengths and `for i in 0..N { xs[i] }` has no bounds check. Arguments of the wrong kind, values that violate a
  bound and parameters that cannot be inferred are errors that label the parameter's declaration.

- `oofc run` and the MIR interpreter (D238, *since 0.0.17, preview*): `oofc run main.oof [-- args]` builds and runs
  a program; with `--interpret` it runs in the compiler's interpreter instead, without a C compiler (the WebAssembly
  build always interprets, for the playground). The interpreter uses the layouts of a native build and reproduces
  the output, exit status and panic messages of the native program, including the runtime checks of hybrid borrow
  checking: it counts links, keeps views and decides the ownership check as a native build with the metadata in a
  table does. Tasks run on one thread in a deterministic schedule (round robin, or the interleaving
  `--schedule-seed=<n>` draws), with the locks and concurrency checks of the runtime; a deadlock is reported with
  what each task waits for. Error traces are recorded as natively. The program sees a deterministic system: files
  in memory, an empty environment, a virtual clock and seeded random bytes, and a part of the C library for the
  program's own `extern "C"` declarations (`memcmp`, `strlen`, `malloc`, `qsort`, `write`, ...). Stack checks fail
  as natively, measured on the interpreter's stack. Anything the interpreter cannot run yet stops with "not yet
  supported by the interpreter" (exit status 125), and what it cannot offer (the network, processes, other foreign
  code) panics with "cannot run in the interpreter" and the reason. A step limit stops programs that do not
  terminate. A recursive `fib` runs about 70 times slower than natively.
- Bodies with one expression (D-2026-12-22c, 0.0.22 preview): `=> e` stands for the block `{ e }` after the
  head of a function or method (`f32 div(f32 a, f32 b) => a / b`, also after `ensure` and `decreases`), a branch of
  `if` (`if c => x else if d => y else => z`), and the head of `while`, `for` and `loop` (`while c => i += 1`). Pure
  syntax: the parser builds the block. In the branch `if c => a` an `else` belongs to the `if`; the `=>` after a
  condition is never the start of a lambda.
- Inferred attributes in the editor (*since 0.2.8, preview*): hovering a function, at its declaration or a call,
  names the attributes the compiler infers for it, declared or not (`@pure`, `@nopanic`, `@noalloc`, `@nowait`,
  `@halts` or `@halts(input)`), and for each one that does not hold the first reason in one line ("not `@nopanic`:
  `a / b`: a division by zero (or an overflow) is not excluded (line 2)"). The same attributes, without the declared
  ones, show as code lenses above the function, one per attribute and `insert all`; clicking one writes it on a
  line of its own above the signature (command `oof.insertAttributes`, applied through `workspace/applyEdit`, so
  Neovim's and vim-lsp's code lenses work too). The setting `oof.inferredAttributes` shows them as an inlay hint
  before the return type instead (`inlay`) or not at all (`off`). Writing one of them leaves the lenses of the
  others, also while the checks of the edit run and while a written attribute does not hold.
  They are read from the capability check, the purity check and the termination inference that the language server
  runs anyway. The signature in hover and signature help shows the postcondition (`ensure c`, `assume c`); the hover
  line on functions that halt only once their inputs arrive is now part of the attributes.
- Inferred error sets (D249, 0.0.20 preview): `T f(..) ! { .. }` fails with the error union of everything its body
  forwards, throws or returns as a stored result's error; functions that call each other get the least sets (a
  fixpoint from the empty set). A bare `!` is an error in function types, trait members and functions without a
  body (hint: write the set); an empty set is a warning with a fix that removes the `!`, and a `pub` function of a
  library gets the lint `inferred_error_set`, whose fix writes the set. Hover shows the inferred set.
- Error unions (D249, 0.0.20 preview): an error type may join any types, `u32 load() ![char] | u32 | ParseErr`.
  The union is a set (order and repetitions do not matter); `oof v` converts a value to its member (a string
  literal to `[char]`; a value that fits several members is an error with a hint), `!` forwards unions and enum
  sets whose members are all members, and `match` tells the members apart by type patterns (`[char] msg =>`,
  `u32 code =>`, `ParseErr p =>`) next to the variants of enum members, exhaustively. A union is a tag plus its
  largest member; members of move types move and drop normally, without runtime checks, and `{e}` works when
  every member implements `Fmt`. A bare type parameter next to other members is an error (hint: wrap it), and
  such unions are error types only. A set of variant ids now converts to a set that holds values, and a lambda
  without an expected type fails with the union of what it raises (before: an error for several types).
- Closures (D169, *since 0.0.14, preview*): a lambda may use the variables, parameters and `this` of the enclosing
  function. It captures what it reads by link, what it writes by mutable link (also counters and other copy values),
  moved values by move, and copies immutable numbers, links and function pointers; the captures are taken anew at
  every call, so the closure sees the variables themselves. A closure can be called, bound to an immutable variable
  and passed to a parameter of function type that the function only calls or passes on (inferred, no annotation);
  returning, storing, linking or assigning it, passing it to a function pointer or using it in another
  `thread::spawn` block is an error that labels the closure, its capture, the escape and the calls that passed it
  there. Closures cost nothing at run
  time: their calls are direct calls with the captures as arguments, and a function a closure is passed to gets an
  instance for it (`each[main::lambda#1]` in the report) — no environment object, no allocation, no runtime check of
  their own.
- `lock` through links to shared storage (D-2026-12-22b, 0.2.8 preview): a lock target that is a link to
  `sync` storage (`&sync T`, `&mut sync T`, in a parameter, a `mut` variable or a field) locks the storage it points
  to, `lock l` = `lock *l`, also in multi-locks and for the lock order. Before, `lock l` took a held view of the
  task-local link variable and excluded nothing. A write lock through `&sync T` is one error that labels the
  parameter (also of a lambda) and offers `&mut sync T`, without follow-on errors.
- The solver in the playground (0.2.8 preview): the WebAssembly build of the compiler asks its host for z3 through
  three imports of the module `oof_host` (compiler reference, "The WebAssembly build"); the website answers them with
  z3 4.16.0 compiled to WebAssembly, loaded when a program first needs it, with the same verdicts as the native
  compiler. A host without a solver answers "no answer", as `--solver=none`.
- `oofc check` assumes frame sizes (0.2.8 preview): a check builds nothing, so it reports the stack checks of a build
  with the default toolchain (GCC 10 or later), also where `$CC` is clang or there is no C compiler (the playground,
  the language server): a recursion with a bounded depth has no stack check `P` there. The summary (and the JSON field
  `stack_checks_assuming_frames`) notes the checks that this leaves out; `oofc build` with a C compiler that reports
  no frame sizes keeps them, as before.
- Errors of conditions (follow-up to postconditions, *since 0.2.4, preview*): the error of a postcondition or a
  loop invariant is at the condition, with the return (`returns `a + b` here`) or the end of the iteration as a
  label. Where the solver finds inputs of the function for which a condition fails — a postcondition, a
  precondition at a call, a field's condition — the error says it *does not hold* and shows them (*for a = 11,
  b = 11 (allowed by the preconditions) the result is 22*, *it fails for x = 0*); the inputs must refute the
  condition with the facts alone and reach it on every path. Such errors hint at changing the condition or the
  preconditions instead of offering `assume`. The long explanation of what conditions are proven from is replaced by
  a one-line note pointing to the language reference.
- Termination follow-ups (D-2026-12-13b, *since 0.2.8, preview*): `@halts` on a trait member makes every
  implementation `@halts` (an implementation that is not proven is an error that names the member; one declared
  `@diverges` or `@halts(input)` is an error), and calls through a bound `T: Trait` rely on it, so a generic `@halts` function that
  calls `x.size()` on `T: Size` is proven. Without it, each instance is checked through the implementation it calls,
  as before. `--report=termination-json` prints the termination report as JSON (functions with status and
  declaration, sites with a stable `kind`, calls, counts), and hover over a function that halts only once its inputs
  arrive says which call waits for input.
- Systems under test (D-2026-12-21i, *since 0.2.7, preview*): `@test(sut = stack::push)` names what a test tests,
  a function, method, type or module, or a list of them (`sut = [stack::Stack, stack::twice]`), next to
  `exhaustive`, `sample` and `seed`. The test sees the private items of the modules of its systems under test as if
  they were public: functions, types, fields and constructors; their conditions and invariants still hold, and only
  builds for testing contain tests. `oofc test --sut <path>` and `poof test --sut <path>` run the tests whose systems
  under test cover the item (a type covers its methods, a module its items); the language server shows the tests of
  a function on hover (`tests: 2 (pushes, both)`).
- `assume` wherever `ensure` can stand (D-2026-12-21j, *since 0.2.5, preview*): a postcondition `R f(..) assume c
  { .. }` is checked at run time at every normal return, a loop invariant `while c assume inv { .. }` (also after
  `loop` and `for` heads) at the head of the loop, when it starts and before every further iteration. Both are
  runtime checks of kind `S` like the statement (reported as assumed, forbidden in static mode) and known afterwards
  as with `ensure`: callers learn the postcondition (except conjuncts that read through links, read globals or call
  functions), the loop's body and the code after it the invariant. The compiler tries to prove every `assume`, in
  every position, from the same facts as `ensure`: one it proves generates no check and warns, now suggesting
  `ensure` (with the fix that replaces the keyword) or its removal; before, only constant conditions counted as
  proven and the warning suggested the removal only. The errors of an unproven `ensure` — statement, postcondition
  or loop invariant — offer replacing it by `assume`.
- Measures for termination (0.2.8 preview): `while c decreases e { }`, `loop decreases e { }` and a function header
  `R f(..) decreases e` declare an unsigned measure that every iteration (every recursive call) makes smaller. The
  compiler proves the decrease from the facts it knows, and the measure then costs nothing; otherwise the check `M`
  stays, is reported like the checks of hybrid borrow checking and panics if the measure did not decrease. Either
  way the loop or recursion counts as proven to halt (also for `@halts`); `--strict` and `--static` reject an
  unproven measure. A recursion that also calls itself through a function pointer is not proven by its measure
  (only calls by name check it).
- Relations at joins (0.2.8 preview): where paths meet, the facts keep every order between two values that each
  path implies (the join of difference-bound matrices), at loop heads the orders that hold on entry and that every
  iteration preserves, and an overwritten variable leaves the orders that ran through it (`best > 0` after
  `if x > best { best = x }`). Measure checks are decided on each path into the end of an iteration, also for
  differences (`decreases hi - lo`). A binary search over a slice runs without bounds and overflow checks and with
  its measure proven, and so does Euclid's algorithm with `decreases b`. Only in functions whose conditions or
  checks the facts decide.
- Ranges of saturating arithmetic (0.2.8 preview): the range analysis gives the result of `+|` and `-|` the range
  of the exact operation clamped to the type, so `x +| 5` of a `u32 x < 10` is in `5..=14` and the checks that
  depend on it go. Termination proves doubling by a saturating addition from a positive start
  (`while slots < members { slots = slots +| slots }`).
- Differences from the ends of a range (0.2.1 preview): the fact engine reads `i != 0` of an unsigned `i` as
  `i >= 1` (and a difference from the maximum of a type as a bound below it), so `t / d.max(i)` after
  `if i == 0 { return 0 }` needs no division check and `d.max(i)` passes a precondition `k > 0`, without the solver.
- Negated tests of `@pure` calls (0.2.1 preview): an early exit on a negated call establishes the call after it:
  after `if !p.ordered() { return 0 }`, the precondition `p.ordered()` of `gap(p)` is proven, and `half(n)` after
  `if even(n) { return 0 }` is refuted (an error: `even(n)` never holds there) instead of not known.
- The solver for runtime checks (D216, 0.2.6 preview): the overflow, division and bounds checks that the facts of
  the conditions leave open go to z3 too, in the functions that have such facts, with the facts about their operands:
  `q.z - q.x - 1` with `z > x`, `t / (q.z - q.x)` and the midpoint `a[w.lo + (w.hi - w.lo) / 2]` of two ordered
  bounds need no checks. The report lists them as `the overflow check of ..` among what the solver proved, and the
  summary counts conditions and checks apart (`summary.solver_proven_checks` in JSON).
- Conditions in overflow and bounds checks (0.2.0 preview): the facts that prove conditions now also remove the
  overflow and bounds checks the range and bounds analyses leave, in functions that have facts only conditions give
  (preconditions, conditions of variables, fields and globals, `@pure` calls, postconditions). With `struct Q(u32 x,
  u32 z: z > x)`, `q.z - q.x` needs no overflow check; with `struct B(usize n: n > 0 && n <= 64)`, `a[b.n - 1]` on
  an array of 64 elements needs neither check. The element of `ps[i].z - ps[j].x` is one element where `i` and `j`
  hold the same value.
- Refilling a moved-out value field by field (D-2026-12-21f, *since 0.2.8, preview*): after `old := *b`, the fields
  of `*b` may be assigned one by one, and `*b` holds a new value (constructed like one assigned as a whole, its
  destructor included) once every field is assigned on every path. Using the place before that — reading it or a
  field of it, linking to it, moving it, or the end of its scope — is a compile error that names the missing
  fields, the move and the assignments so far. Before, such a place was accepted and destroyed as an empty shell
  plus the assigned fields.
- Termination, `@halts` and `@diverges` (D-2026-12-13b, *since 0.2.8, preview*): every function is expected to halt, and
  the compiler tries to prove it without annotations, on the code after hybrid borrow checking: counting loops
  (`for` over ranges and collections the loop does not resize, `while i < n`, steps the range analysis knows to be
  at least 1, halving towards 0), draining loops (`while some(x) = work.pop()`), recursions whose depth the stack
  analysis bounds (a decreasing parameter, a cursor measure over fields, also through several functions), unsigned
  parameters that decrease in every recursive call, and descent along owners (recursion on what a parameter owns,
  loops that move a cursor to what the current object owns) while the structure does not grow. What is not proven is
  an advice: an information note in the editor and an entry of `--report=termination` with why and how to prove it.
  `@halts` makes it an error with every site and the chain of calls to it, and requires the callees to be proven;
  `@diverges` says that a function may run forever (unlike `never`, which never returns) and turns the advice off;
  its callers get one advice at the call. `--halts=all|advice|off` (`halts` in `poof.toml`): `all` makes every
  unproven function of the program an error and requires each foreign function to say `@halts` or `@diverges`.
  `@halts(input)` says that a function halts once its inputs arrive: the library's reads of the console, pipes and
  sockets and its waits for other processes are declared so, and a `@halts` function may not call them. Foreign
  functions are taken to return unless declared `@diverges`; a wait for a lock ends if every function that may hold
  the storage is proven to halt. A task runs the initializers and destructors of its `@tls` globals and `main` those
  of all globals; in a program that hands raw pointers or functions to foreign code, a foreign call that a function
  used as a value may come back through is not proven.
- Parameterized tests (0.2.7 preview): a `@test` function may take parameters of integer, `u1`, `char` and plain
  enum types; their preconditions are the input space, and the test runner runs the test once per case, each in a
  process of its own that starts with the initial values of the globals. `@test` runs every input up to 1024
  combinations, otherwise the boundary values and a seeded sample (1024 in all); `@test(exhaustive)` every input;
  `@test(sample = N, seed = S)` a sample of its own. A failing case (a false `assume`, any panic) is shrunk towards
  the lower bounds by bisection and shown with the command that reruns exactly it: `oofc test main.oof fib_grows
  --case n=93`. `limit = test::any()` (new module `std.test`) makes a mutable global an input, restricted by its
  condition. An `ensure` in a test must be proven for every admitted input (the solver tier may prove it); unproven,
  it fails the test instead of the build. `oofc test` and `poof test` take a test name, `--case` and `--budget`
  (10 s per test by default); the language server shows a test's input space on hover. Tests without parameters
  run as before.
- Recursion measures over fields (0.2.3 preview): the stack plan bounds the depth of a recursion — also a mutual
  one — by a cursor that its functions pass on by link, `seq.len - pos` for a position and a sequence in the struct
  behind a link parameter (`s.toks.len - s.at` in a recursive descent parser). The measure is inferred: every call
  within the recursion passes the link on, `pos` only grows (`pos += c`) and nothing resizes `seq` (checked through
  the link, in the functions it is passed to and, by type, through every other link), and every cycle of calls has a
  call made after consuming, where `pos <= seq.len` is known. A precondition `s.toks.len <= n` bounds the depth by
  `n + 1` rounds of the recursion's functions, so they need no stack check `P`. Without such a precondition the
  depth is bounded by the input: the recursion's functions check nothing, and every call that enters the recursion
  checks once that the stack holds `seq.len - pos + 1` rounds (`P`, reported at the call, an error under
  `--static=stack`); recursions that call each other with the same link share one check. The bytes per round come
  from the frame sizes after code generation, like the reserve. Where the C compiler reports no frame sizes (clang),
  every recursion with a bounded depth keeps the checks of its functions instead.
- The solver tier of conditions (D216, 0.2.6 preview): an obligation that the compiler's facts neither prove nor
  refute goes to the SMT solver z3, with the facts at its point. It reasons about the machine integers exactly
  (every value in the range of its type, arithmetic defined only where the checked operation does not panic), so
  `w * h <= 10000` follows from `w <= 100 && h <= 100`, while `x * 2 >= x` for an unbounded `u8 x` does not. Calls
  of `@pure` functions are unknown functions of their arguments. The limit is z3's deterministic resource limit
  (`--solver-rlimit=N`), never a time limit; `--solver=none` turns the tier off. The report lists the conditions
  the solver proved as a class of their own (`solver_proven` in JSON). **Building the compiler now needs libz3**
  (`pacman -S z3`, `apt install libz3-dev`, `brew install z3`), or `--features bundled-z3`.
- Test runs of preconditions (D212, 0.2.2 preview): `--report=panics` runs the pure functions whose preconditions
  bound their integer parameters for inputs the preconditions admit (every input up to 1024 combinations, otherwise
  the boundary values and then a sequence of a fixed seed, at most 256; one parameter's sampled witness is narrowed by
  bisection) and shows the smallest input that panics under the site where it panics, with the bound that excludes
  exactly the failing inputs when they are the largest or the smallest (`fib(94)` overflows although it meets
  `n <= 100`: `n <= 93` would exclude it). Only pure functions run (D213), in a child process of a second build;
  the runs share a budget of 500 ms (`OOFC_PROBE_MS`). The lines are test results, never errors or warnings, and
  absent when nothing panicked.
- Loop invariants and the `ensure` statement (D215, 0.2.5 preview): `for i in 0 .. n ensure s <= i { .. }`,
  `while c ensure inv { .. }`, `loop ensure inv { .. }`. The compiler proves the invariant when the loop starts and
  on every path into the next iteration (the end of the body and each `continue`); it is then a fact at the head of
  every iteration and after the loop (after a `break`, only what holds there). The invariant of a `for` loop over a
  range may name the loop variable, meaning the value of the iteration about to start. The statement `ensure c`
  proves `c` where it stands and makes it a fact afterwards: the static partner of `assume`, never checked at run
  time. A failed proof is an error that says whether entry or which iteration path fails.
- Postconditions (D214, 0.2.4 preview): `u32 max(u32 a, u32 b) ensure max >= a && max >= b { .. }`. The condition
  after `ensure` may use the result (named like the function), the parameters (their values at the start of the call)
  and what the preconditions may; the compiler proves it at every normal return (not at error returns) and callers
  know it after the call. An unproven return is an error that names the postcondition and the return.
  **Breaking:** `ensure` is a keyword.
- Calls of `@pure` functions in conditions and `assume` (D213, 0.2.1 preview): `u32 smallest([]u32 xs:
  is_sorted(xs))`, `p.ordered()`, `has(xs, &k)`. The compiler names a call by the function and its argument values
  and knows it from a call before it (a test, an `assume`, a precondition), also with copied arguments; the fact ends
  when an argument changes or, for a call reading through links, at any write that may reach its memory.
- `@pure` functions (D213, 0.2.1 preview): a function declared `@pure` has no side effects. It takes no mutable
  link, reads no global whose value may change, does no I/O, never waits or locks and uses no raw pointers, nor does
  anything it calls: like the other capabilities, `@pure` is transitive, so helpers need no attribute (a foreign
  function counts only if its declaration says `@pure`, a function pointer only if its type does). It may allocate
  and panic. The compiler checks it in every mode, per instance of a generic function, with one error per function
  that labels every side effect and the chain of calls down to it. Conditions may also call functions without the
  attribute that are shown pure. Implementations of `@pure` trait
  members are `@pure`; the members of `Eq` and `Ord` are. The read-only functions of `std` on integers, bits, floats, slices
  and text (`abs`, `count_ones`, `sqrt`, `contains`, `starts_with`, ..) are `@pure`. **Breaking:** an implementation of `Eq` or `Ord` must be
  free of side effects.
- **Breaking:** the integer methods that return `none` instead of panicking are named after the `try_` convention
  of the standard library: `x.try_add(y)`, `try_sub`, `try_mul`, `try_neg`, `try_div`, `try_rem`, `try_shl`,
  `try_shr`, `try_abs` and `try_pow` (before: `checked_add` and so on). `try_div` is `none` for a division by zero
  and for `MIN / -1`. A call with the old name is an error that names the new one, with a fix that renames it;
  `wrapping_*` and `saturating_*` keep their names.
- The instrumentation report lists the integer operations that may panic and that the compiler cannot prove safe, as
  checks of the category `arithmetic`: `V` for `+`, `-`, `*`, negation and shifts that may overflow, `Z` for `/`
  and `%` that may divide by zero (or compute `MIN / -1`). Each entry carries the advice `--report=panics` gives
  (the missing precondition such as `d != 0` or `b <= a`, with its quick fix, or a wider type, `+%`, `+|`). The
  summary counts them among the checks (`3 checks (2 arithmetic, 1 bounds)`), so "0 checks" now also means that no
  arithmetic check is left. The further arithmetic checks of a function are listed one line each after its first
  one; `--report=all` explains each. `--no-arith-report` (`arith-report = false` in `poof.toml`) leaves them out,
  and `--static=arith` (`static = "arith"`) makes them errors with the same advice. `+%`, `+|`, `try_add` and
  operations proven safe have no entry; `@nopanic` is unchanged.
- Static mode takes categories of further checks as arguments, which add up: `@static(bounds, arith)`,
  `@static(stack)`, or `@static(all)` for every category (also those added later). `arith` makes the arithmetic
  checks of the item errors and `stack` its stack checks, as the flags do for the whole program; `@static` alone
  keeps its meaning. The flags take the same names, `--static=all` or `--static=bounds,arith,stack` (several
  `--static` flags add up), and `static` in `poof.toml` takes `"all"`, a list such as `"bounds,arith"` or an array
  `["bounds", "stack"]`. Each error labels the attribute that requests the category and hints how to allow the
  checks again. An unknown argument (`@static(bound)`) is an error that lists the categories and suggests the
  closest one.
- **Breaking:** `--static-stack` is short for `--static=stack`, so it now also requires static mode (memory safety)
  for the whole program, like every other `--static` flag.
- The language server shows the arithmetic checks as the entries of the report they are, like the other runtime
  checks (information notes; the further checks of a function are related locations of its first one), instead of
  separate hints with the code `arithmetic`. The VS Code extension no longer underlines them in green (the setting
  `oof.highlightArithmeticChecks` and the colour `oof.arithmeticCheck` are gone).
- **Breaking:** an array `[T; N]` or a growable array `[T]` no longer converts to a slice by itself: a whole list is
  passed as a slice with an explicit link, `total(&week)` for a `[]u32` parameter and `zero(&mut week)` for a
  `[]mut u32` (also `Path p = &name` for a `[char]`), so that the borrow is visible where the list is passed.
  `total(week)` is an error that names the slice type and the parameter, and its fix (a quick fix in the editor)
  writes the `&`. Range indexes (`week[1..]`), owners passed as links, string literals and f-strings passed as
  `[]char`, and arrays converted to growable arrays are unchanged (language reference: Conversions, "No implicit
  slice of a whole array").
- The error for a linear value consumed on some paths only labels the branch on which it escapes (`b` is not
  consumed if this condition is false) and, for an `if` without `else`, hints at an `else` that consumes it,
  `else { orders::cancel(b) }`. Changes to the declaration of the type (removing `@linear`, adding an error-path
  destructor named `drop`) are suggested only in its own module; elsewhere the error-path hint proposes a public
  method such as `give_up`, since the destructor of a linear type is never `pub`.
- Fixed: a linear value consumed on some paths only was accepted, and destroyed implicitly on the other paths, once
  one of its fields had been read (`if o.id == 0 { orders::ship(o) }`, also with the field copied into a variable
  first, or in a consuming `for` loop) or moved out on another path. Such a value is now reported like any other
  linear value that a branch misses, with the label on that branch and the hint to add an `else` that consumes it.
- The destructor of a linear type is always private: `pub u0 drop(Self self)` on a `@linear` type is a compile
  error now, like `@implicit pub` before, since a public destructor lets every module destroy the values and the
  type gains nothing over an affine one. The module offers public consuming functions instead
  (`pub u0 close(Self self) { Self::drop(self) }`). The public error-path destructor of `std.io::BufWriter` is
  therefore `give_up` (`w->give_up()`; before, `w->drop()`).
- Calling the destructor of a linear type outside of its module (`o->drop()`, `Order::drop(o)`) now says that
  the destructor is private to the type's module, labels the functions that consume the value there and hints at
  passing the value to one of them, `orders::cancel(o)`. Before, it was reported as an ordinary private function
  with the hint to declare `drop` `pub`, pointing at the type when the compiler provides the destructor. The error
  for a forgotten linear value also names the consuming functions of the current module now (`refund(Order o)`),
  except the function the error is in.
- Fixed (memory safety): a function that stores a link behind one argument and reads it back through another one
  that reaches the same storage (`&mut shelf` passed twice, a desk that links to the shelf, or a link to the shelf
  the function stored itself) acted on a link the caller did not see: the caller looked for what the function finds
  there in its storage as it was before the call. An item moved through such a link, a link returned or stored
  from it could then dangle without a lifetime check. The caller now resolves the call in its storage with every
  link the function may store there, and keeps the checks on regions it reaches only through those links.
- The object invariants follow `replace` on a slot — a field or variable that holds a pointer or an optional
  pointer, as in `replace(&mut this.head, none)` — as the moves it performs: the old value leaves the slot and the
  new one enters it. Before, such a call was a write the inference could not follow, and it gave up the invariants
  of the fields the slot may be; a list whose `pop_front` takes the head out with `replace` now keeps no lifetime
  check and no counted link.
- The object invariants no longer give up a function with many paths. A function with about ten guarded
  statements (`if i < p.spare.len { .. }`) has more paths than the inference follows one by one; it used to drop
  every invariant such a function could touch, and the lifetime checks those invariants proved came back all over
  the program. Now the function is checked in pieces: the invariants must hold wherever its paths join, and the
  paths go on as one from there. An invariant that is broken across a join of such a function is still dropped,
  and the report names the join.
- Fixed (memory safety): the object invariants were assumed to hold right behind `push`, `pop` and the other
  built-in operations on an array of owners or on an index, and behind the memory predicates, although the check
  of a function executes these in the middle of a window, where an invariant may be broken. A function that
  broke an invariant (stored a `tail` that is not the end of the list), called such an operation and only then
  destroyed a node lost the lifetime check of the destruction, and the program read through a dangling link. The
  invariants are now assumed only behind calls of functions that establish them.
- A function that returns an element of a slice parameter (`u32 slot([]u32 slots, usize i) { slots[i] }`, also
  through variables that hold only such elements) returns, for a constant array or a slice of one passed for it, a
  value in the range of that array's elements: `day_name(slot(slots[..], i))` needs no `assume`, and the overflow
  checks the range excludes are removed.
- The elements of a constant array are in the range of its constants: an array variable that is only ever assigned
  literals of constants, of which no element is assigned and no `mut` link or `[]mut` slice is taken, holds values
  between the smallest and the largest of them, and so does every shared slice or link of it. `slots := [3u32, 5, 6]`
  proves `day_name(slots[0])` (`slots[0]` is 3), `for s in slots { day_name(s) }` and the same over `slots[1..]`; the
  range analysis removes the overflow checks it proves (`a[i] * 20` of `u8` elements up to 6). A parameter slice says
  nothing about its elements.
- Preconditions, conditions of variables and division checks use the range of the values a function returns: the
  compiler already computed it for overflow checks (for every function returning an integer, the hull of what it
  returns on all paths, with the ranges of its callees), and now `day_name(two())` with `u32 two() { 2 }`, a
  `weekday(n)` returning `(n + 3) % 7`, or `t / count()` with a `count` that returns at least 1 need no test or
  `assume`. The range is the same for every call (a result that depends on an argument is any value of its type), and
  a recursion keeps the range of its type unless its rounds of summaries bound it. The summaries are computed only
  for a function whose obligations its own facts do not prove.
- Fix: a raw pointer to storage that holds a pointer (a link, slice, raw pointer, owner) exposes the shared link it is
  made of even when it is only passed to an intrinsic or a `@readonly` runtime function: `volatile::read` or
  `atomic::load` through it returns an address as an integer, and `addr as #mut T` writes the link's target. Before,
  facts about a variable behind such a link survived the write (`x := 0u8; poke(&x); x + 10` lost its overflow check
  and wrapped).
- The help of a `@nopanic`, `@noalloc` or `@nowait` error fits the sites it reports: each labelled site and call
  contributes its own remedy, once, in order. A `push` in `@nopanic` code is answered with its fallible form
  ("write `log.try_push(x)` instead: it fails with `HeapErr::OutOfMemory` ..."), an overflow with bounds on the
  operands of that operator, its wrapping and saturating forms and `checked_add` and friends, `!!` with `catch` or
  `!`, a runtime check with the "how to remove it" advice of its report entry, a call of a library function with a
  `try_` form with that form. When the error labels only some of the sites, the help points to `--report=panics`
  (`allocs`, `waits`) for the others; removing the attribute stays the last option. The precondition advice for a
  multiplication no longer suggests a saturating `*|`, which does not exist; it names `saturating_mul`.
- The branch after `else` may be an expression without braces: `if c { .. } else return x`, `else break`,
  `else oof::Missing`, `x := if c { 1 } else 2`. It extends as far as an expression does and ends with the statement.
  Braces stay required after the conditions of `if` and `else if`; a missing one is now reported as such, with a
  note that only the `else` branch may go without them.
- `catch` chains: a `catch` after a `catch` handles the errors of the handler before it, so the alternatives are
  tried in order, `parse_call(ts) catch parse_id(ts) catch parse_number(ts)!`, without parentheses. After a block
  handler the next `catch` handles the block's last expression. `r catch v else w` and `o else v catch w` keep their
  meaning; a nested `Result[Result[T, E1], E2]` is handled by `(r catch v) catch w`.
- A call of a fallible function can be matched by `Result` patterns without storing it first:
  `while Ok(e) = parse_expression(ts) { .. }`, `if Err(e) = f()` and `match f() { Ok(v) => .., Err(e) => .. }` take
  the call as its `Result[T, E]` value, like `r := f()` followed by the match. Bare `Ok`/`Err` are resolved from the
  result type and the bindings get the substituted types; before, the call was reported as unhandled. With another
  pattern (`if some(x) = f()`) the call must still be handled, and the error now points at the pattern and proposes
  `Ok(x) = f()` or a handler. A `match` on a call that is reported as unhandled no longer warns about unreachable
  arms.
- The empty list `[]` takes its type from the context wherever one is expected, also where it meets another
  branch: an empty array `[T; 0]`, a growable array `[T]`, the empty slice `[]T` / `[]mut T` (linked to no storage)
  and a link `&[T]` (to one static empty growable array, so it outlives any temporary). `count(m.get(&p) else [])`
  with a `?&[Operator]` from a map and a parameter `[]Operator`, `if some(l) = m.get(&p) { l[..] } else { [] }` and
  `&[T] f(..) { m.get(&k) else [] }` now compile; before, `[]` stayed a `[never; 0]` there. `x := []` asks for the
  element type (`[u8] x = []`), and `[T; 0] a = []` explains that an empty array stores nothing and proposes `[T]` or
  `[]T`.
- `unreachable` and `unreachable("reason")` claim that a point is never reached (type `never`: a match arm, an
  `else` branch). The compiler proves the claim with the range analysis of integers, characters and booleans and a
  search of the paths into the point (`_ => unreachable` after `if c == '+' || c == '-'` is proven), and then
  generates no code; otherwise it is a runtime check with the new code `N` (category *reachability*) that panics with
  `reached unreachable code: <reason>`, listed in the report, by the language server and by `--report=panics`, and
  rejected by `@nopanic`, strict and static mode. An `unreachable` reached whenever its function runs is a compile
  error, or a warning if a call that may not return lies on the way to it. `unreachable` is the provable assertion,
  `oof "..."!!` the general panic. **Breaking:** `unreachable` is a keyword; the optimizer hint
  `cix.hint::unreachable()` keeps its name (it is called through its module).
- Facts about values behind links and in globals survive calls that cannot write them: each function gets an
  inferred *write summary* (the types of the values it and everything it runs may write through links or in
  globals), and a fact such as `ts.pointer < ts.tokens.len` stays across `precedence.get(&key)?!.clone()`, so the
  precondition of the next call is proven. Calls through function pointers, context starts and foreign code still
  end every such fact; a call that writes a value of an overlapping type ends it.
- An increment stored straight back into a field, `ts.pointer += 1` through a `&mut` link or in a local struct, is
  proven not to overflow where the field is known to be below another value of its type (`ts.pointer <
  ts.tokens.len` from a test or a precondition), as it already was for variables; a write to the field, a call that
  may write it or a write through another link in between keeps the check.
- Growable arrays grow without panicking through `std.mem`: `v.try_push(x)`, `v.try_reserve(n)` and
  `v.try_append(items)` fail with `HeapErr::OutOfMemory` (re-exported by `std.mem` from `sal.heap`) when no memory
  is left, and leave the array unchanged; `push` and `append` still panic. A `push` onto an array that a successful
  reservation made room for is known not to allocate, so `@nopanic` code can grow arrays (D-2026-12-12d).
- `io::try_print`, `io::try_println`, `io::try_eprint` and `io::try_eprintln` print like their plain forms but fail
  with the first write error (`!IoErr`) and are usable in `@nopanic` code. Writing formatted text never panics any
  more: a formatter keeps its first failure (a failed write, no memory for the text of `.to_str()`) and drops later
  writes; the `try_` prints report it, `.to_str()` panics when it ends, the plain prints ignore it as before. The text
  is streamed, so a failed print may leave partial output. Values written by their own `Fmt` may still panic through
  that code, which `@nopanic` reports (D-2026-12-12d).
- Every `try_` function of `std` is `@nopanic` and reports all failures as errors, running out of memory included
  (D-2026-12-12d), so `@nopanic` code may call `io::try_readln`, the `try_` methods of files, sockets and the
  console, `env::try_current_dir`, `random::try_fill`, ... The plain forms (`readln`, ...) still panic.
  **Breaking:** `File::try_read_text` and `try_read_bytes` fail with `FsErr | HeapErr`, `env::try_current_dir` with
  `EnvErr | HeapErr` (also `sal.env::current_dir`), `io::Reader::try_read_line` with `ConsoleErr | HeapErr`, and
  `IoErr` includes `HeapErr` (`OutOfMemory`): a function that forwards these errors with `!` adds `HeapErr` to its
  error type, and an exhaustive `match` on `IoErr` gets the arm `OutOfMemory`.
- Arithmetic that panics whenever it runs is a compile error also when its operands are variables: the range
  analysis that removes overflow checks reports `x + 3` after `u32 x = u32::MAX`, a division by a variable that is
  always 0, a shift by a variable that is always out of range and the negation of a variable that is always the
  smallest value, with the same message as for constants and the variable labelled with its value. Only operations
  that fail for every value the analysis considers possible are reported, in both `--hbc` modes. The code after such
  an operation is analysed as if its check had passed, so it gets its own errors.
- The language server shows the arithmetic checks that remain (overflow, division by zero, shift amount, negation)
  as hints with the code `arithmetic`, and slices whose bounds are not proven as information notes like bounds
  checks; the hover explains each check and how to make it static, with the missing precondition as a quick fix.
  A note marks the operation itself (`s + x` of `s = s + x`, each operation of `a * b + c`, a whole `s += x`), and
  `--report=panics` locates the operation there too.
- The VS Code extension underlines the arithmetic checks that remain with a green wavy line over the whole
  operation (theme colour `oof.arithmeticCheck`, setting `oof.highlightArithmeticChecks`): VS Code draws a hint
  only as faint dots at its start.
- `poof <command> --help` (or `-h`) prints the help of that command instead of a usage error.
- Added `poof fmt [<paths>] [--check] [--diff]`, a source formatter: indentation, spacing, one statement per line,
  braces of multi-line blocks and breaking of over-long lines, keeping comments and blank lines; optional rules
  `trailing-comma` (on by default), `sort-uses` and `blank-lines`, configured in `[fmt]` of `poof.toml`. The
  formatter checks that the formatted text keeps the program's tokens and parses before it writes a file.
- Fixed (memory safety): one expression could move the same value twice: `[x, x]`, `Pair(x, x)`,
  `Shape::Two(x, x)` and `f(x, x)` with `x` of a move type compiled (also as `[v, v]` in a generic function
  instantiated with a move type), and the value was destroyed twice at run time. The operands of an expression are
  now checked one after the other, so the second use is reported as a use of a moved value, labelled "moved here
  more than once" (also for `new [x, x]`, which was rejected already but blamed an earlier loop iteration).
- Fixed (memory safety): the object invariants could keep a claim that a function no longer establishes. A
  function with many copies of searches is checked again without them, and that body may take in the copies of
  other small callees, with calls of their own; the check of the function was then not repeated when a fact of
  such a callee fell (what a returned object holds), and its old result went on vouching for an invariant it
  breaks. A lifetime check that relied on the invariant was removed and the program freed an object a link still
  pointed to. The check of a body now depends on the body as it is executed at the time.
- Fixed an unsound case of nested `lock` blocks: storage could move from the storage of an outer block into that
  of a block inside it (`swap(&mut a.items, &mut b.items)`, or a function that is lent both) without the isolation
  check of values that move into `sync` storage. A link of the outer block into it then read the storage of the
  inner block after that had released its lock: a data race. Such a move is now checked like a value that comes
  from outside (proven where no link is in use), and a callee that may return a link into what it moves is a
  compile error. Moves between the bindings of one block (`lock a as mut x, b as mut y`) are unaffected.
- Fixed an unsound case of `sync` storage: a function that reached locked storage only through a link stored in a
  value it was given (`put(&mut holder, y)` with `holder` built from `&mut d.items` inside the `lock` block) could
  move `y` into the storage without the isolation check of values that move into `sync` storage. A link into `y`
  taken before then read the storage outside of any lock. The value is now checked at the call like the argument
  of a function that is given the link itself; a callee that could move in a value the caller cannot check is a
  compile error.
- Fixed (memory safety): a value taken out of storage that the caller of a function may still link into (an
  element popped from an array parameter) and then stored somewhere else by a callee — `add(&mut list, item)`,
  or a callee that reaches the list only through a link stored behind its parameter — lost that origin when the
  temporary it travelled in ended. The list then counted as storage nothing links into, and the lifetime check
  where it destroyed what the value owns was removed: the caller's link dangled. The destination now stays as
  closed as the storage the value came from.
- Fixed an unsound case of `sync` storage: a link taken before a value moved into `sync` storage kept reaching the
  value afterwards, outside of any lock (`l := &y[0]`, then `lock shared as mut d { d.items = y }`, then `*l`: a data
  race). A value that owns heap storage now moves into `sync` storage only while no link points into what it owns: by
  an assignment, `push`, `replace` or `swap` through the binding of a `lock` block, through a function that is lent
  the binding for writing, as the first value of a `sync` variable or of an object behind a `*sync` owner. The
  lifetime analysis proves it where the value is built in place or its links have ended; a link variable that is used
  after the move is a compile error that names the link and its later use; otherwise an isolation check `T` stays and
  is reported. The server of `estd.web` keeps two such checks (a connection that is parked, and the array its expired
  connections are moved to), and its to-do example one more for the list it stores back.
- Fixed an unsound case of `lock` blocks with several targets: two targets that were the same `sync` storage were
  locked once and bound twice, so `lock *a as mut x, *b as mut y` with `a == b` handed out two mutable bindings to
  one value. The targets of a block must be different storage unless both bindings only read. Naming the same
  storage twice is a compile error; targets reached through links that the compiler cannot tell apart get an
  access check `A` that compares them before the locks are acquired (reported; proven for variables named
  directly, links to different local variables and storage of different types). The lock order is unchanged.
- Fixed a missed link count: a link into a value stayed uncounted across a call to a function that starts a task
  with the value, so the isolation check of the task start passed although the link was alive, and the link
  dangled once the task destroyed the value. A function that starts or joins a task now counts as reading every
  link count, as the task start itself does.
- Fixed (memory safety): a function that moved an owned value between two places it reached only through links
  stored behind a parameter (`h.to.next = replace(&mut h.from.next, none)`, also in a destructor or with the holder
  passed by value) did not tell its callers. A link into the moved object was then not seen where its new owner
  was destroyed, and the lifetime check there was removed: the link dangled. The callers now treat the regions
  behind such an argument as one.
- Fixed: a call through a function pointer read from a parameter, a struct field or a global whose address is taken
  somewhere (`peek(&f)`, `if some(f) = &route.after`) panicked with "call through a function pointer outside its target
  set" if another function was stored through a link, in an array or on the heap elsewhere: the functions passed to the
  parameter, built into the field or given to the global at its start were left out of the targets.
- Hybrid borrow checking: `sync` storage locked for writing is a region of its `lock` block, like a local: no link
  into it exists when the block starts, since links taken through a binding end with their block. Pushes onto its
  arrays, overwritten fields and values moved out are proven without checks, also in functions the binding is
  passed to, and a value taken out of a block and returned is tracked by the caller. The storage is not treated
  this way if a value that may still be linked is stored into `sync` storage of its types somewhere in the program
  (a `sync` variable initialized with the result of a call counts as such),
  if it owns `sync` objects, or if it is locked through another binding (an inner lock).
- Hybrid borrow checking: a raw pointer made from a link stays contained on its way to a `@noescape` foreign
  function or a comparison when it is copied into another pointer variable or travels in a tuple of pointers and
  numbers (`k, d := (a as #u8, b as #u8)`), so the link does not escape and the checks on its target go away.
- Hybrid borrow checking: a call through a function pointer that no function reaches calls nothing, and no
  function counts as called through a pointer on its account. A target that was converted to the type of the
  pointer from a type with another error set keeps the call through the pointer (it was left out of the targets
  before, and a call of it panicked).
- Hybrid borrow checking: an optional link in a variable that failed its `some(..)` test holds no link on that path
  (`row := find(table[..], key) else return none` destroys `table` without a check).
- Hybrid borrow checking: a link to a local that escapes counts only at the destructions the escape may precede;
  an early return before the local is handed to a function that keeps links to it needs no check.
- Hybrid borrow checking: `replace(l, v)` with a link variable `l` no longer ends what the compiler knows about
  where owned values were taken from; the value it returns can be put back without an ownership check.
- Hybrid borrow checking: an ownership check is proven if the moved value comes from tracked regions and the
  destination lies in none of them, also across calls (`object.insert(key, value)` with a value nothing else links
  into). The web examples of the standard library extensions keep 19 (to-do API, 46 before) and 12 (site, 37
  before) runtime checks, none of them ownership checks.
- `std.fs::File` is affine (planned for 0.0.16; linear before): a file closes itself where it is destroyed (out of
  scope, overwritten, `discard f`, inside a destroyed struct or array, at an error exit), ignoring a failure to close,
  like a file object of Python. `f->close()` (panics on a failure) and `f->try_close()` (returns it) close a written
  file where the result matters. The destructor is `@implicit pub` now, so `f->drop()` is an error: `discard f` closes
  a file early. The pipe ends of `std.process` are files and close themselves too; `sal.process::close`, which
  closed an optional pipe end, is gone. Destroying a file adds no runtime check.
- Language server: typing no longer waits for the compiler. The front end of an edited text runs in the background;
  hover, completion and go to definition are answered meanwhile from the last analysis where the edit cannot have
  changed the answer (another top-level item before the first changed line). The diagnostics are checked once the
  edits pause for `oof.diagnostics.delay` (200 ms by default), a newer edit cancels the check of an older text, and
  the diagnostics of the file edited last are published first. On a 4,200-line module whose check takes 1.9 s, a
  hover right after a keystroke takes 4 ms instead of 95 ms, and the diagnostics after a burst of keystrokes arrive
  2.2 s after the last one instead of 3.4 s.
- Language server: completion names an imported module by the name its `use` binds (`parser` for
  `use src.parser`, `fs` for `use std.fs`), and an item imported with `as` by its new name. Accepting the item
  inserted the module path before (`src.parser`), which is valid only in `use` items.
- The directory handles of `sal.fs` (`Dir`, `DirHandle`), the sockets of `std.net` (`TcpStream`, `TcpListener`,
  `UdpSocket`, `UnixStream`, `UnixListener`) and of `sal.net` (`Socket`), and `sal.net::Lookup` are affine like a
  `File` (planned for 0.0.16; linear before): each closes (or releases) itself where it is destroyed, ignoring a
  failure. `close` and `try_close` stay for closing early and seeing a failure. The destructors of `sal.fs` and
  `sal.net` are `@implicit pub`, so `d->drop()` and `s->drop()` are errors (`discard s` closes a handle early); the
  empty error-path destructors of the `std.net` sockets are gone. `Path::remove_dir_all` no longer collects its handles to close them on an error.
  Destroying a handle adds no runtime check.
- Ranges are values (planned for 0.0.16): `lo..hi` and `lo..=hi` outside of a `for` loop head, an index and `in`
  make a `Range[T]` of the prelude (`std.range`), a copy struct with the fields `lo`, `hi` and `inclusive` that can be
  stored, passed and returned. `for i in r` counts through an integer or `char` range like a written range, `x in r`
  calls `r.contains(&x)`, `a[r]` slices with a `Range[usize]`, and `r.len()`, `r.is_empty()`, `==` and `{r}` work.
  Loops, slices and `in` over written ranges still never build a value.
- Text and other sequences implement `Eq` and `Ord` (planned for 0.0.16): arrays, growable arrays and slices whose
  elements implement a trait implement it too, with the results of `==` and `<` (element by element,
  lexicographically, a prefix first) and through the same code. So a struct with a `[char]` field can declare
  `@impl(Eq, Ord)`, generic functions bounded by `T: Eq` or `T: Ord` accept text, and `names.max()` works on a slice
  of texts. `std.collections` no longer implements `Eq` for text and bytes itself, and explicit impls of `Eq` or
  `Ord` for sequences are errors. For a sequence field whose elements lack the trait, the `@impl` error names the
  element type.
- `@impl(Ord)` lets the compiler implement `Ord` for a struct or enum (planned for 0.0.16): the fields are compared
  in declaration order and the first that differs decides; an enum compares the positions of its variants first. So
  `<`, `.max`, `.min` and `.clamp` work on such types. Every field must implement `Ord`, and `Ord` does not imply
  `Eq` (`@impl(Eq, Ord)` gives both).
- An LLVM backend (D72), as a preview: `oofc build --backend=llvm` translates the functions of the program into
  textual LLVM IR, which clang compiles; the rest (types, the per-type code of destruction and ownership checks,
  global data, `main`) and the runtime stay C. The runtime checks, their sites and the report are the same as with
  the C backend, which stays the default. Constructs the backend does not translate yet are a build error that names
  them; the test suite runs every program with both backends and lists the ones the LLVM backend skips.
- Debugging (D245): `oofc build -g` (`--debug-info`) and `poof build` (dev) emit DWARF debug information with the
  LLVM backend, which `-g` selects (`-g --backend=c` is an error): a line table from every statement to its `.oof`
  line, the functions under their oof names, the parameters and variables declared in the source, and the types
  under their oof names (`[char]`, `?Point`, `Map[u32, [char]]`, enums as their tag and payloads). The build is not
  optimized unless `OOFC_CFLAGS` asks for it; the program and its report do not change. lldb formatters and gdb
  pretty printers show oof values as oof writes them (`"text"`, `len=3 {..}`, `some(7)`, `Rect(w: 2, h: 3)`, links
  as their targets, `Map` as its entries); `oofc debug-support --print-path` writes them to the cache directory, and
  their command `oof-break-panics` stops at the oof line of a panic or failed runtime check. `poof debug [--gdb]
  [-- <args>]` builds with debug information and starts lldb (or gdb) with both loaded. The VS Code extension adds
  the debug type `oof` (lldb-dap): F5 in an `.oof` file builds and debugs it. See the compiler reference,
  "Debugging".
- Faster builds of large programs: `oofc build` and `poof build` (dev) split the generated C code of a program with
  more than about 200 KB of C into several translation units with a shared header and compile them at the same time
  (one per 128 KB, at most one per core; `OOFC_C_UNITS` sets the number). A generated program of 21 000 lines builds
  in 6.2 s instead of 14.7 s on 8 cores (`poof build`: 5.3 s instead of 9.3 s). The stack bounds are computed over the calls between all units. Release builds (`-O2` and
  above) keep one unit, since calls between units are not inlined.
- Hierarchical locks (D142): inside a read lock on `sync` storage, places within it are locked further through the
  binding (`lock w as r { lock r.players[i].stats as mut s { .. } }`), so tasks write different parts of one value
  at the same time while the outer lock keeps its structure. Inner locks nest in tree order (inside the place of the
  innermost block; siblings together in one block, `lock r.v[i] as mut a, r.v[j] as mut b`), which the compiler
  checks with errors that name the held block and the fix; a read lock whose inner locks write may only name the
  places of its inner locks (and the length of an array it holds). The inner locks live in a side table of the root
  with intention marks on the arrays, owners and optionals on the way, so the layout of the type does not change;
  such a read lock is taken as a *frame*, which frames share and readers wait for. Under a write lock, or a read
  lock whose inner locks only read, inner locks cost nothing. Links taken through the binding of an inner lock must
  not outlive its block, like those of every `lock` block. Deadlock freedom is mechanised for the side table.
- A test of an index inside a `lock` block on `sync` storage now proves the index of the inner locks in the block
  (`lock w.players as ps { if i < ps.len { lock ps[i].stats as mut s { .. } } }` has no bounds check): what a block
  reads under its lock stays known until the block ends, also across its inner locks, since other tasks cannot resize
  the array an inner lock holds. A test before the block or in an earlier block still leaves the check. For such an
  index the report no longer suggests a precondition, which cannot hold once other tasks run, but the test inside
  the block, with a quick fix that wraps the statement in `if i < ps.len { .. }`.
- A write (or `&mut`, or a mutating call) through the binding of a read lock on `sync` storage, or of an inner read
  lock in it, is reported as a place locked only for reading (``cannot write `ps[i].stats.score` here: it is only
  locked for reading``) instead of as a place behind an immutable link. The error labels the read lock and the `sync`
  declaration, and proposes an inner write lock on just the changed part, as a fix for an assignment
  (`lock ps[i].stats as mut s { s.score += 10 }`), as well as the write lock of the whole place the block holds.
- Fix: an inner write lock was accepted under a root lent for reading only (`lock *w as r { lock r.v[0] as mut s
  { .. } }` with `&sync World w` or `*sync World w`), and through a read-only owner `*T` on the way to its place (also
  behind the binding of an inner read lock), so a function could write what its caller lent for reading only. Both
  are now compile errors that label the read-only parameter or owner, with the fix `&mut sync T` (or `*mut T`).
- Fix: an inner lock on the whole place of a read lock was accepted (`lock players as ps { lock ps as mut q
  { q.push(..) } }`): it changed the structure that other tasks' frames read without a lock of their own (a data
  race with `ps.len`), and under an inner read lock two tasks could wait for each other. Inner locks now lock parts
  of what a read lock holds; the error proposes the write lock of the whole place (`lock players as mut ps`).
- Futures of tasks that use local variables by link may be collected by a `for` loop that initializes a local
  (`workers := for _ in 0..8 { thread::spawn { .. } }`, also with filters, nested blocks and `match` arms in the
  body, and with an explicit type `[Future[T]] workers = for ..`). The collected array is treated like one the futures
  are pushed onto: it must be consumed by a `for` loop that joins or cancels its elements in the scope of those
  variables; returning it, storing it in a field or passing it to a function stays an error.
- No access checks for the locks of `sync` storage: an access through a link into `sync` storage — in the
  function of the `lock` block or in any function it calls, e.g. a method called on the binding — holds the lock,
  since such links come only from the binding and do not leave the block. A method like `u64 .limit() { this.limit }`
  called both on a plain value and on the binding of a `lock` block had a check `A` because of the block ("a caller
  may hold a view ... in a `lock` block on `sync` storage"); it now has none (the todo-api example of the web
  package: 78 instead of 173 checks). Accesses that may conflict with `lock` blocks on ordinary storage, match arms
  or tasks keep their checks, and those still read the lock state at run time.
- Fewer access checks in code run by tasks: a function run as a task is checked against the views held where the
  task is started (and those the starting code runs under), like a called function, instead of every `lock` block
  and match arm of the program. The helpers a server's workers call (`Json::str`, request routing, connection
  handling) had a check `A` because some handler matched a value of the same type in place ("a caller may hold a
  view ... in a match arm that binds it in place"); the todo-api example of the web package has 4 access checks
  left instead of 32.
- Root types of views and accesses are compared by their concrete types when the program has no generic code left
  after instantiation: the generic types (`[T]`, `?T`, ...) that stand for "a generic container may hold the value"
  are no storage root's type, and no longer make a view on a `Pen` meet an access to the elements of a `[Conn]`
  (todo-api: no access checks left).
- Fix: a link taken through the binding of a `lock` block on `sync` storage could outlive the block
  (`keep = &r.n`, used after the block) and race with other threads, with no check in the report. Such links (also
  derived ones: fields, slices, method results, inner blocks and match arms) now must not leave the block: storing
  one where it outlives the block (outer variables, fields, growable arrays, the result, parameters, functions that
  keep it, tasks) is a compile error that labels the binding, the link, the store and the later use, with the hint
  to copy the value out. The separate error for links into enum payloads kept after a `lock` block is replaced by
  it.
- Shared storage is declared `sync` (D244; replaces `smu`): `sync i64 counter = 0`. Links and owners say with `mut`
  whether they may write it: `&sync T` gives read locks, `&mut sync T` also write locks (`*sync T` / `*mut sync T`
  likewise). A call shows what it lends: `add(&mut counter)` for writing, `show(&counter)` for reading only; locking
  through a `&sync T` for writing, and `&x` where a `&mut sync T` is expected, are errors with fixes. `mut sync` is
  an error with the fix `sync`, and the old spelling `smu` an error with the fix to the new one (`&smu T` becomes
  `&mut sync T`), reserved through 0.1.x.
- A task's accesses through its own link need no access check (D243): in `thread::spawn adapt(&mut n)` (also
  `thread::spawn { adapt(&mut n) }` and `pool.spawn adapt(&mut n)`) the task's view on `n` protects the task, so the
  accesses `*x` in `adapt` — and in the functions it passes `x` to — are proven when every call passes a link no
  view of other code covers. They stay checks for functions also called with a link a running task may hold a view
  on, through unresolved function pointers, and for accesses through stored links. A call that definitely passes a
  link to a variable a running task holds a view on is a compile error where the callee conflicts with the view
  (labels: the call, where the link was taken, the task start, the access in the callee). The advice of access
  checks says "the task's future" (not "the context's") and how the caller's view is held ("for a task it started
  and has not joined yet", or that the function runs as a task or through a pointer).
- `estd` left the compiler (D237): its libraries live in the repository `oof-cc-estd` and are dependencies now
  (`poof add git@github.com:koppiju/oof-cc-estd.git//tui`, then `use dep.tui`). The layer `estd` is gone; a path
  `estd.x` is an error that says so and names the `poof add` command. The snake game and the tests of `tui` moved
  with it.
- Dependencies (D237): the path root `dep` names the modules of libraries outside liboof: `use dep.tui` is the
  file `src/lib.oof` of the library `tui`, `use dep.tui.widgets` its `src/widgets.oof`. `oofc build --dep
  tui=<dir>` gives a dependency (`--dep tui/ansi=<dir>` one of `tui`); each package uses only the dependencies it
  declares, and the errors say which one is missing and how to add it. Dependencies are user code, analysed with
  the program; their tests are not run with the program's. The language server finds the dependencies that `poof`
  recorded and completes, hovers and goes to definition into their files.
- `poof add <git url>//<dir>` adds a library from a directory of a git repository (`--as`, `--tag`, `--branch`,
  `--rev`; a local directory without `//` is used as it is), writes it into `[dependencies]` of `poof.toml` and
  pins its commit in the new lock file `poof.lock`; `poof remove` and `poof update [<name>]` complete it.
  Repositories are cloned once into the user's cache and every used commit is checked out there; builds resolve the
  dependencies of dependencies from the lock file, offline when cached, and report one name from two sources.
  Libraries are packages with `kind = "lib"` and `src/lib.oof`; in a library, `poof test` also runs the integration
  tests `tests/*.oof` (compared with `tests/*.stdout`).
- Native libraries (D247): `oofc build --link-lib <name> --link-search <dir>` links C libraries into the executable
  with both backends, and a package declares the ones it needs in `[native]` of its `poof.toml` (`links = ["ssl",
  "crypto"]`, `search`, `pkg-config = ["openssl"]`); poof collects them over all dependencies. A library the linker
  does not find is an error naming it, the package that asks for it and the system package that provides it.
- The build tool `poof` has a book of its own, the poof reference (`docs/poof-reference`): getting started, the
  commands, the project file `poof.toml`, the modes and troubleshooting. The compiler reference keeps a short pointer.
- `catch` takes a value without braces and chains with `else` (D241): `f() catch 0`, `f() catch fallback`,
  `f() catch return 1`; braces only for statements or the error (`catch { .. }`, `catch e { .. }`, where a name
  followed by a block binds the error and anything else is a value). `catch` is now a binary operator on the level of
  `else` instead of a postfix operator, and both associate to the left, each removing one layer of its operand:
  a `Result[?u32, E]` is handled by `r catch 0 else 0`, a `?Result[u32, E]` by `o else 0 catch 1`. The value given
  is the inner one (`some(0)` after `catch`, `Ok(0)` after `else`). Code that relied on `catch` binding to the call
  next to it in a larger expression (`a + f() catch { 0 }`, `*s.get(i) catch { .. }`) now needs parentheses; the
  error at the unhandled call says so. `discard f() catch e { .. }` and postfix operators after a `catch` block
  (`f() catch { none }?.len()`) keep their meaning, and `a else b else c` its value.
- `Result[T, E]` implements `Fmt` when `T` and `E` do: `{r}` writes `Ok(42)` or `Err(BadDigit)`.
- The generated C code (and the order of diagnostics and reasons) is the same in every build of a program: the
  type checker and monomorphization visit the items in a fixed order, so instances and types get the same ids.
- Builds link the runtime from a cache (`OOFC_RT_CACHE`, default `~/.cache/oof/rt`): `oofrt.c` and the C helpers
  of the SAL port are compiled once per C compiler, flags and runtime version instead of in every build, which saves
  about 0.3 s per build (a small program now builds in about 0.1 s). The frame reports are cached with them, so the
  stack bounds stay proven. `poof`'s `dev` mode compiles the generated C code with `-O0`.
- `oofc build --time-passes` (or `OOFC_TIME_PASSES=1`, also for `poof`) prints the wall time of every pass and of
  its parts — loading and parsing per library layer, type checking, monomorphization, MIR construction, each analysis
  of hybrid borrow checking, C code generation, each C compiler run with its flags, linking — as an indented table
  with the share of the total and sizes such as the number of analysed functions and generated C lines.
- A link into the elements of a growable array that is used after a `push` or `pop` on it on every path is a compile
  error (D236): it would dangle whenever the array grows there, so the program no longer depends on the capacity a
  run happens to have. The error labels the link, the operation and the later use and proposes an index, a copy or
  moving the operation before the link. Where the compiler is not sure (the link is used on some paths only, may
  point elsewhere, or is a slice of a possibly empty array) the relocation check stays, and the report no longer
  claims that "some of the paths" rule the link out when the link is there on every path.
- liboof's SAL moved: the interface to `liboof/sal/api/`, the ports to `liboof/sal/ports/<port>/`.
- The same error for a call that may relocate an array it is lent (D236 through calls): `add(&mut players, "bob")`
  while `&Player leader = &players[0]` is used afterwards is rejected when `add` (or a function it passes the link
  on to) may `push` onto or `pop` from the array. The error also labels the `push` inside the callee; a callee that
  replaces the array's buffer first, or keeps the link, leaves the check in place.
- Errors of every type have error traces (D227): `e.trace()` and `{e:trace}` work on the error bound by
  `catch e { .. }` also when it is carried as a value (`![char]`, a struct, an enum with payloads). All value errors
  share one trace key, so the thread's trace belongs to the value error in flight whatever its type, and a forward
  that converts the error to the function's error type continues the trace instead of restarting it. Panics with a
  value error no longer print the trace of an unrelated variant that happened to have the id 1.
- A type may implement a generic trait once per set of arguments: `impl FromError[FsErr] for Response` and
  `impl FromError[NetErr] for Response` no longer conflict. `x!` in a function returning `Response` picks the impl
  for the error type of `x`, else the one for a type it widens into, else the one for a type it converts to;
  several on one level are an error that labels them. An explicit call takes the impl for its argument types.
- **Threads (D232, planned for 0.1.0).** `thread::spawn { .. }` replaces `context { .. }`: it runs the block on a
  thread of its own and gives a `Future[T]` (formerly `Promise[T]`; `Promise` is now reserved for coroutines and an
  error with the fix `Future`), consumed by `f->join()` or `f->cancel()`. The call form `thread::spawn f(a, b)`
  evaluates the callee and the arguments before the spawn; a fallible callee gives a future of a `Result`. Executors
  are values of the new module `std.thread`: `thread::serial()` (one thread, tasks in order) and `thread::pool(n)`
  (n threads, one queue), used as `ts.spawn { .. }` / `tp.spawn f(x)`. A join of a pool task that has not started
  claims it and starts it at once (leapfrogging, D183), so tasks may join tasks of their own pool; a task of a serial
  executor holds it like a lock and must not wait (a compile error, or the deadlock check `D`). `thread::cancelled()`
  replaces `context::cancelled()`. `spawn` is a contextual keyword (coloured as one); a bare `spawn` is reserved for
  coroutines. `context { .. }`, `context::cancelled()` and `Promise` are errors with machine-applicable fixes. All
  static guarantees of contexts carry over unchanged: captures by copy, move and view, isolation, structured joins,
  futures on the spawn tree, deadlock freedom. Diagnostics, the report and the references call spawned code a
  *task* (lifted as `main::task#1`); completion offers `spawn` after `thread::` and after an executor.
- Item imports bind only the items (Q116b): `use .x::{ A }`, `use std.foo::{ A, B }` and `use P::*` no longer bind
  the module name `x` / `foo` as well, so it stays free for other names (a parameter `text` next to imports from
  `estd.tui.text`). Only `use P` and `use P as m` bind a module. Naming a module that is only item-imported
  (`foo::B`) is an error that explains this, with a fix that names the imported item directly or adds `use P`.
- **Errors are values (D228), in summary.** `Result[T, E]` is the single error mechanism: `T f() !E` is the same
  signature as `Result[T, E] f()`, a call's outcome can be stored and handled later (`catch`, `!`, `!!`, or `match` on
  `Ok` / `Err`), and any type can be an error type — usually an enum, or an enum set `!ParseErr | RangeErr` of
  several. Variants carry payloads (`oof::Unexpected(c, at)`), `!` converts errors by `@implicit` constructors, and
  `Fallible` / `FromError` connect other types to the operators. Error sets are gone: `errset E(A, B)` is now
  `@copy enum E(A, B)`, a union `use A | B as U`, `!empty` no clause and `!all` a type parameter; the old forms are
  errors with a fix that rewrites them. Payload-free error enums still travel in one word, so the common case costs
  what error sets did. The entries below describe the steps.
- Editors (VS Code grammar, Vim syntax): `errset` is no keyword and `empty` / `all` no built-in types any more;
  `Result`, `Fallible` and `FromError` are coloured like built-in types and `Ok(..)` / `Err(..)` like constants.
- Named enum sets are deprecated (D234): `use A | B as U` is a warning with the fix `enum U = A | B`. A removed
  `errset U = A | B` is now rewritten to `enum U = A | B` as well. `std.io::IoErr` is the union enum
  `pub enum IoErr = FsErr | NetErr | ConsoleErr | EndErr`; the references, tests and examples declare union enums
  instead of named sets.
- Union enums (D234): `enum X = A | B` declares a new enum whose variants are those of its members (enums, enums
  with payloads, other union enums, which are flattened). Its variants are named like those of an enum (`X::V`, bare
  `V` in patterns and where an `X` is expected, `oof::V` in a `!X` function). Members convert implicitly into it
  wherever an `X` is expected (declarations, arguments, returns, `oof e`, forwarding with `!`, function pointers,
  stored results); `X` never converts back into a member, and two union enums with the same members are different
  types. A variant name that several members declare is written through its member (`FsErr::NotFound`); only
  its bare use is an error, which lists the qualified forms and labels the declarations.
  The variants keep their variant ids, so converting into a union enum costs nothing (one addition for the
  discriminant of a C-like member); `Fmt`, `==` and copying come from the members. The language server shows the
  declaration on hover, completes `X::` and the variants in patterns, and leads from `X::V` to the member's variant.
- The language server explains the error syntax as D228 defines it: hover on `oof`, `!`, `!!`, `catch` and the error
  clause `!E` (which is `Result[T, E]`) speaks of variants, error types and stored results, and `|` / `&` between
  two type names shows what an enum set type is. Completion in a `match` on a stored result offers `Ok` and `Err`.
- Diagnostics speak of variants, error types and error clauses instead of error ids and error sets (`` `Empty` is
  not a variant of `RangeErr`, the error type of this function ``, `` `main` cannot have an error clause ``). The
  internal "any error" type left over from `all` is gone: comparing two set values converts both to the set of their
  enums. MIR dumps write set types as `set(enum#4 | enum#7)` and call outcomes as `result(u32 !enum#4)`.
- The references describe errors as enum values (D228): the error set chapter is now an appendix that maps old code
  to the new forms (`errset E(..)` → `@copy enum E(..)`, unions → `use A | B as U`, `!all` → a type parameter),
  error handling speaks of variants and error types, and the prelude page documents `Result`, `Fallible` and
  `FromError`.
- Enums declare constructors like structs: `impl E { pub Self init(..) { Self::V(..) } }`, called as `E(args)` with
  the usual overload resolution (variants stay `E::V(..)`; `E(..)` of an enum without `init` is an error that suggests
  a variant). An `@implicit` one converts like that of a struct, which makes an error enum with one variant per
  error type the natural target of `!`: with `@copy pub enum AppErr(Fs(FsErr e), Parse(ParseErr e))` and
  `@implicit pub Self init(FsErr e) { Self::Fs(e) }`, `File::open(p)!` in a `!AppErr` function forwards
  `AppErr::Fs(e)`, and `catch e { match e { .. } }` sees the original error. Signature help shows the constructors
  of structs and enums.
- A fourth library layer, `estd`, the extended standard library (D233): larger, opinionated libraries shipped with
  the compiler (`liboof/estd/a.oof` is `estd.a`). It builds on `std` and `cix` only, not on `sal` and not on foreign
  functions, so it is portable wherever `std` is; the compiler enforces this like the other layer rules, with a note
  that explains why. Its modules follow the rules of the whole library (no runtime checks, nothing that may panic, a
  doc comment and a reference page for every public item).
- Terminal control (D233): `sal.console` gains `is_terminal`, `size`, raw mode (`enter_raw`, `leave_raw`), waiting
  for input with a timeout and a resize flag, and the new module `std.term` offers them in the style of `std`
  (`term::size()`, `RawMode::enter()` restored by its destructor, `term::wait_input(d)`, `term::size_changed()`). The
  runtime restores a terminal in raw mode whenever the mode ends: at exit, before a panic message (which is therefore
  readable on the normal screen) and on SIGHUP, SIGINT, SIGQUIT and SIGTERM; SIGWINCH interrupts a wait.
- `estd.tui`, the first library of `estd` (D233): terminal user interfaces in the style of ratatui. A `Terminal`
  (alternate screen, raw mode, hidden cursor, restored on drop, exit, panic and signals) hands out blank `Frame`s;
  the program draws into one (`f.set(x, y, '@', style)`, `f.print(x, y, text, style)`, its own `Widget`s) and
  `term.draw(f)` writes only the cells that changed since the last frame. `term.poll(timeout)` returns key events
  (`Key::Char('q')`, arrows, function keys, Ctrl and Alt) and `Resize`. Styles with named, 256 and RGB colours and
  attributes; wide characters take two cells. Frames drawn off screen give their text for tests.
- `estd.tui` widgets and layout: `Block` (plain, rounded, double, thick or hidden borders with a title),
  `Paragraph` (styled lines, aligned, optionally word-wrapped and scrolled), `List` (a menu with a selected,
  scrolled-to item) and `Gauge`; `Line`s of styled `Span`s; `Layout::vertical([Length(3), Fill(1)]).split2(area)`
  divides a rectangle by lengths, percentages, fill weights and minimums, with margins and spacing.
- A snake game built on `estd.tui`, `compiler/examples/estd/snake.oof`: arrow keys, a growing snake, food, score,
  pause and game over, about 200 lines without a single runtime check.
- A local growable array of links that is only pushed, popped, indexed and destroyed (the queue of a breadth-first
  search) holds its links uncounted, like a variable: the retains of the links pushed into it and the release walk
  when it is destroyed go.
- A link or slice held while a local array grows stays uncounted if nothing links into that array: the slice of the
  out-edges of a vertex that a breadth-first search holds while it pushes their targets onto its queue (an array of
  the type of the edges) no longer keeps the relocation checks of every edge array in the program, nor the link
  counts they read. A graph with unique ids is left with its bounds checks only.
- Object invariants about the elements of growable arrays: the objects of an array of owners have distinct keys
  where an object is added only after a search for its key found none, the links of an element lead to elements of
  the same holder, and two arrays of links mirror each other (out-edges and back edges). `remove_vertex` of a graph
  with unique ids destroys its vertex without a lifetime check. A graph whose ids may repeat keeps the check: with
  two vertices of one id, removing an edge by id may take the edge to the other one.
- Count updates of links whose target type is a start root type, and that only ever come from `&*owner` or `&*link`,
  go straight to the count byte of the link's address: no root lookup in the table (dlist −2.8 %, lru −4.4 %,
  graphdel −9 % instructions). `--runtime-asserts` builds the runtime with its internal assertions, under which
  every such update checks that it hits the first byte of a live start root; the program tests and the fuzzer use it.
- Count fusion follows every copy of a link whose count it leaves out (each with the slots that may hold it), and
  a slot in an object that a variable still owns is no longer forgotten when another value is destroyed: the link
  that the new node of a list append stores in `prev` takes over the count that the old tail link gives up.
- A function returning `u1` that shows an optional behind a link parameter to be `none` (`u1 empty(&?*mut T s)`)
  tells its callers so: after `if empty(&tt) { .. }` the branch knows `tt` is empty, and a store into it needs no
  lifetime check. Only for parameters that keep their argument's link for the whole body.
- What is known about an empty optional (`if some(_) = &n.left { return }` before a store into `n.left`) now
  outlives the writes and calls that cannot reach it by type: a write through a link ends it only if the written
  part may hold the optional, and a call only if the callee (or a function it calls) writes such a part, by
  field-write summaries over the call graph. A rotation that empties `y.right`, repairs parent links in a callee
  and stores into `y.right` needs no lifetime check (`--no-empty-slots` turns the rule off, for measuring).
- A copy of a stored link needs no count of its own while the stored link stays put and counted, even across a
  lifetime or relocation check: such a check only tests whether the count is zero, and the stored link keeps it
  above zero either way (*covered* links). `t := this.tail` in `push_back` of a doubly linked list costs nothing.
  Heap objects that counted links only ever point to as a whole (never to a field inside) are not registered in the
  bitmaps of the metadata table: allocating and freeing writes one count byte (`--no-start-roots` registers them).
- The collections of `std.collections` implement `Fmt` when their elements do: `io::println(m)` writes a map as
  `{k: v, ..}`, a set as `{a, ..}`, a deque and a heap as `[a, ..]`.
- Raw pointers are formattable: `{p}` writes the address of a `#T`, `#mut T` or `#own T` in lower-case hex with
  `0x` (`0x55d0082b5310`, null `0x0`), padded like a number; formatting never reads through the pointer, so it needs
  no `unsafe` and no check. A derived `Fmt` writes raw pointer fields the same way, so
  `@impl(Fmt) struct Vector[T](#own T buf, usize cap, usize len)` prints `Vector(buf: 0x55d0082b5310, cap: 8, len: 4)`.
- `@impl(Tr)` on a generic type: a field that cannot implement `Tr` for any type arguments (`#own T` for `Clone`) is
  an error at the declaration, with a hint showing the impl to write by hand; an instance the request does not cover
  (`Box[S]` for `@impl(Fmt) struct Box[T](T x)` and an `S` without `Fmt`) is explained where it is used — in holes,
  `==`, `in`, trait bounds and method calls — by the field that does not implement `Tr`, instead of a hint to add
  the `@impl` that is already there.
- `cix.mem` is typed like `sal.heap` (D231): `copy[T](#mut T dst, #T src, usize count)`, `move[T](..)` and
  `set[T](#mut T dst, u8 byte, usize count)` count values of type `T`, not bytes. A count whose size
  `count * sizeof(T)` does not fit into a `usize` panics before any memory is touched. With the weakening of raw
  pointers, a vector copies its `#own T` buffer without casts (`unsafe mem::copy(buf, this.buf, this.len)`); a call
  written for the byte-level functions that no longer fits explains the typed signature.
- Raw pointers lend themselves as weaker ones (D231): where a `#T` is expected, a `#mut T` is accepted without a
  cast, as a `#own T` already was where `#mut T` or `#T` is expected. The address is copied and an owning pointer
  stays owned. A pointer never becomes stronger implicitly: `#T` → `#mut T` and a plain pointer → `#own T` are
  errors that explain why and show the explicit conversion.
- `errset`, `all` and `empty` are removed (D228): an `errset` declaration is a compile error whose fix rewrites it as
  `@copy enum E(..)` or `use A | B as U` (the declaration is still read that way, so checking continues), and
  `!all` / `!empty` are unknown error types with a hint what to write instead. The three words are ordinary
  identifiers.
- `errset` is deprecated (D228): a declaration gets a warning whose fix rewrites it as `@copy enum E(..)` (an
  enumeration) or `use A | B as U` (a union); the predeclared sets `all` and `empty` are deprecated as well.
- liboof declares its errors as enums (D228 migration): `@copy pub enum FsErr(NotFound, Denied, ..)` instead of
  `errset`, and `pub use FsErr | NetErr | ConsoleErr | EndErr as IoErr`; the error ids are CamelCase like all other
  enum variants (`FsErr::NotFound`, `ParseErr::InvalidDigit`, `HeapErr::OutOfMemory`). Programs that name a library
  error id write it the new way; `{e}` prints `NotFound`.
- Lambdas can fail (D228): where `fn T (..) !E` is expected, a lambda fails with `E`; without an expected type, its
  error type is inferred as the union of the enum sets it forwards and raises (or the one other error type).
- Enum sets of enums with payloads (D228): `ParseErr | IoErr` with `ParseErr(Unexpected(char c, Pos at), End)` holds
  a value of either enum. Errors are raised into it (`oof::Unexpected(c, p)`), forwarded into it (`next(i)!`), matched
  with their payloads (`ParseErr::Unexpected(c, at) => ..`), written by their `Fmt`, and widened to larger such sets.
  The compiler lays such a set out as an enum with one variant per member enum. A set of variant ids does not
  convert into one yet, and linear enums cannot be members yet.
- `Fallible[T, E]` and `FromError[E]` (D228, prelude): `catch`, `!` and `!!` handle any value whose type implements
  `Fallible` (through `into_result`), and `x!` in a function that returns a `FromError` type instead of failing
  returns `R::from_error(e)`. A type parameter can be an error type now (`u32 twice[E](E e) !E`); monomorphization
  instantiates error types.
- `!` converts an error to the function's error type by an `@implicit` constructor (D228, D224): `v :=
  fs::read_text(p)!` in a function failing with `AppError` calls `AppError::init(FsErr e)`. The error trace keeps
  the raise and records the forward.
- `oof::V(args)` raises a variant with a payload of the function's error type (D228), positional or named
  (`oof::Unexpected(c, Pos(1, i))`, `oof::ParseErr::Unexpected(c: c, at: p)`), and `oof::V` a variant without payload
  of an enum that has payloads; a name that is no variant of the error type is an error that says so.
- Any type can be an error type (D228): `u0 check(u32 n) ![char]` fails with text, `!ParseErr` may be an enum
  with payloads or a struct. `oof e` converts `e` to the error type (`oof "zero"`), `catch e` binds the error as
  an owned value, `catch { .. }` destroys it (an error for a linear error type), `!` forwards into the same error
  type, `!!` names the type in the panic and prints the value if its type implements `Fmt` ("unhandled error of
  type `[char]` from call to check: zero"), and traces record raises (`oof value`) and rethrows (`oof e`). Error
  types that are `u0`, generic or hold links are errors that say why. Enum sets keep their one-word error; other
  errors are held next to the error word.
- Results are values (D228): a call's outcome is stored where a result is expected (`r := f()`,
  `Result[u32, E] r = f()`, arguments and fields of a `Result` type) and handled later: `catch`, `!` and `!!`
  apply to any result, and `match` tells `Ok(v)` from `Err(e)`. A value converts to a result as `Ok`
  (`Result[u32, E] r = 5`), a result to one with a larger error type, and a fallible function may return a stored
  result as its outcome (`r := g(); ..; r`, `return r`). Dropping a result unhandled (`r;`, `discard r`) is an
  error; a result is copied if its value and error types are copy types and linear if one of them is linear.
  Stored results use the enum layout; the conversion from and to a call's one-word outcome costs a branch.
- `Result[T, E]` (D228): the prelude enum `Result(Ok(T value), Err(E error))`, which the compiler knows. A function
  may write its signature as `Result[T, E] f()` instead of `T f() !E`; both are one signature, also in function
  types and trait impls, so either form fits a pointer or trait function written in the other. A return type
  `Result` together with an error clause is an error. Diagnostics show the outcome of a call as `Result[T, E]`.
- `io::readln(prompt)` shows a prompt before reading a line: it writes `prompt` to standard output without a line
  break and flushes it, then reads like `io::readln()`, so `k := usize::parse(io::readln("num > "))!!` replaces an
  `io::print` before the read. A string literal or an f-string picks it; `io::try_readln(prompt)` returns the
  errors instead of panicking (D218).
- `errset` is sugar now (D228): an enumeration declares a copy enum without payloads whose variants are the error
  ids, a union the type alias of the set of its operands. The name of an error set stands for the set of its ids,
  so error values keep their representation, every program behaves as before, and the generated C is the same
  apart from the numbers of the ids. Error sets and enums mix freely in set types (`!IoErr | Unit`).
- Enum set types (D228): `A | B` and `A & B` combine C-like enums that are not generic and error sets into a set
  of variants, in any type position (`NumErr e = ..`, error clauses `T f() !ParseErr | RangeErr`,
  type arguments) and as named sets (`pub use ParseErr | RangeErr as NumErr`). Sets compare by contents (`A | A` is
  `A`, `(A | B) & (B | C)` is `B`); an empty intersection, `all`/`empty` as operands, enums with payloads and
  generic enums are errors with a reason and a hint. A value converts implicitly to a superset (an enum to a set
  containing it, a set to a larger set), also through function pointers and trait impls (an implementation may
  fail with fewer errors); there is no implicit narrowing. A function may fail with an enum's variants
  (`u32 digit(char c) !ParseErr { .. oof::BadDigit .. }`), forwards with `!` into larger sets, and `catch e` gives
  a value of the enum; error traces record its raises and forwards, and `e.trace()` reads them. `match` on a set
  names variants through their enums or the named set, `oof::Enum::V` raises a variant, and same-named variants
  of two enums in one set are written through their enums. After `as`, a set type needs parentheses
  (`x as (A | B)`); `x as u8 | y` stays arithmetic.
- Every enum without payloads that is not generic implements `Fmt` (first step of D228): `{c}` writes the variant
  (`Red`), `{c:#}` qualifies it (`Color::Red`), and width and alignment pad it like a string (`{c:>8}`), as for error
  ids. `@impl(Fmt)` on such an enum is redundant (a warning with a fix that removes it); an `impl Fmt` written by
  hand replaces the provided one. Internally, the variants of these enums are numbered in one sequence with the
  error ids (*variant ids*), so that errors of different enums can share one result later; error ids keep their
  representation, only their numbers change.
- Error traces (D227): every site where an error leaves a function records itself in a fixed buffer of its thread
  (`oof::E` as "raised", `oof e` as "rethrown", `f()!` as "forwarded"; nothing is recorded on success and nothing
  allocated). A panic with an error (`call!!`, `oof e!!`) prints the trace after its message, oldest site first with
  file, line, column and function, so two `oof::INVALID_OPERATOR` in a parser are told apart. `oofc` and `poof`'s
  `dev` mode record traces; `--no-error-traces` and `poof`'s `release` mode generate no code for them (then the
  panic says so), `--error-traces` (or `error-traces = true` in `poof.toml`) keeps them in a release build.
- A caught error reads its trace (D227): `e.trace()` in a `catch` block returns a copy of it, a
  `std.fmt::ErrorTrace` that prints one site per line, and `{e:trace}` writes it into an f-string. If a later error
  replaced the thread's trace, or the build records none, it says so.
- Language server: postfix completion. After `x->` and `x.`, the free functions visible here (bound by name in the
  module, its imports and the prelude, or public in a module imported by name) whose first parameter takes `x` by
  value (`->`) or by link (`.`) are offered after the members; accepting one rewrites the receiver into the call
  (`p.show` becomes `show(&p)`). An owning raw pointer gets `ignore` and the functions that free it, with `unsafe`
  and the conversion they need: in a destructor, `buf->` offers `heap::dealloc`, which writes
  `unsafe heap::dealloc(buf)`. After the `.` of a module (`heap.`), its items are offered as after `heap::`, and
  accepting one writes `heap::alloc`.
- The language server shows inferred types as inlay hints where they would be written: before the name of a
  variable declared without a type (`i32 x := 32`, `for` variables, lambda parameters, one hint per unpacked
  target) and after a generic type written without its type arguments (`Map[usize, [char]] m = for ..`,
  `Set[i32] s = [1, 2]`). Clicking a hint writes the type; long types are cut off with `…` in the hint only. There
  are none for pattern bindings, and none where the initializer names the type (`p := Point(1, 2)`,
  `start := Instant::now()`) unless the editor setting `oof.inlayHints.types.whenObvious` (default off) asks for
  them too. The editor setting `oof.inlayHints.types.enabled` (default on) switches the type hints off; other
  clients may also pass `"types": false`.
- Language server: the message of a remaining runtime check is its headline only, and the hover at the operation
  lists what is checked, why it can't be proven and how to remove it without repeating the headline; editors show
  the message in the hover too, so the details were shown twice. Errors and warnings keep their notes in the message
  (the hover does not show them).
- `@implicit(on_error)` may mark any consuming method `u0 name(Self self)` of a linear type, not only its
  destructor (D226): `@implicit(on_error) u0 abort(Self self)` rolls a transaction back where an error leaves a
  function that holds it, while `commit` stays the explicit consumer on every other path. The method takes `Self`
  by value and nothing else, returns `u0`, has no error set and no type parameters of its own; a type has at most
  one (marking two names both). Its body takes `self` apart like a destructor's, and an empty body gives the fields
  up in error mode, as before. The editor's hint at an error exit names the calls it makes (`on error:
  stream->drop()`, `tx->abort()`), the hover names the method, and each `error_releases` entry of
  `--report=json` adds the call (`"call": "tx->abort()"`).
- Iterators (D225): `for` loops over any type through the iterator traits of the prelude, which programs implement
  for their own types: `Iterator[T]` (`?T mut.next()`; `for x in it` moves the iterator into the loop, `for x in
  &mut it` iterates it in place), `Iterable[T]` (`for x in &c` and `for &x in c` call `c.iter()`), `IterableMut[T]`
  (`for x in &mut c`, `c.iter_mut()`) and `IntoIterator[T]` (`for x in c` consumes `c` through `C::into_iter(c)`).
  Ranges, arrays, growable arrays and slices keep their direct code. Unpacking (`for (k, v) in &m`) and collecting
  loops work as before, including the conversion into collections (`Set[[char]] names = for (n, _) in &ages {
  n.copy() }`). A container that can only be linked to gets the error "cannot consume" with the fix `for x in &c`.
  The iterator of a container holds an ordinary link to it: a loop that only reads needs no runtime check, and
  changing the container while a link from the iterator is used gets the usual relocation or lifetime check (a
  compile error where it would always fail).
- Generic traits, the part iterators need (D225, first part of D162): `trait Iterator[T] { .. }`, impls naming the
  arguments (`impl Iterator[u32] for Counter`), and members returning some type that implements a trait
  (`Iterator[T] .iter()`), which each impl chooses. A type implements a trait at most once, so calls on a known type
  take the arguments from its impl (`c.next()` has type `?u32`). Bounds with generic traits, calls through type
  parameters and several impls per type with different arguments are not supported yet (errors that say so).
- `std.collections` implements the iterator traits: `Map` yields `(&K, &V)`, `(&K, &mut V)` or, consumed, `(K, V)`
  in the order of the entries; `Set` `&T` or `T`; `Deque` `&T`, `&mut T` or `T` from front to back; `Heap` `&T`
  (array order) or, consumed, `T` largest first. The iterator types (`MapIter`, `SetDrain`, ..) are public. `Deque`
  is now two stacks back to back instead of a ring buffer of optionals, so that iterators can link to its elements
  (same operations and amortized costs). All of it stays proven statically.
- The functions of the generated C code have internal linkage (`static`), so that the C compiler can inline small
  functions such as the `next` of an iterator: a loop over the 1M entries of a map with `for (k, v) in &m` runs in
  about 10 ns per entry instead of 15, the index loop over `key_at`/`value_at` in about 5 ns instead of 8.5.

- Object invariants are inferred and prove lifetime checks of linked structures, without annotations: facts about
  the optional fields of objects that every function restores before it hands control on (a list without `head`
  has no `tail`, the target of `tail` has no `next`, `prev` mirrors the `next` that owns the node, a `parent` link
  points to the node owning it through `left` or `right`, the target of `tail` is owned by its list), facts about
  variables at loop heads (a list taken apart by an in-place `reverse`, a trailing cursor) and writes through links
  to owner slots (tree rotations). An overwritten slot they show empty needs no check; a destruction is proven where
  no field outside the destroyed nodes can point into them and no caller holds a counted link. The counting only
  those checks read goes with them. On the structure corpus the lifetime checks of the positive programs go from 97
  to 15 and the link counts from 97 to 41 (a doubly linked list, a singly linked list with `reverse` and a search
  tree with parent links keep no lifetime check). A remaining lifetime check names the invariant that would have
  proven it and the write that breaks it, and for an overwritten slot offers the `assume` that states it is empty
  (with a quick fix in the editor). The inference rests on the whole program (a library checked alone gets an
  optimistic report) and on raw pointers staying within the value they were taken of (language reference:
  "Object invariants", unsafe code obligation 7); it is off in programs with threads. `--no-object-invariants` turns
  it off.
- Moving out of the target of an optional owner (`T x = *o?!`, `a, _ := *o?!`, `x := (*o?!).f`) takes the owner
  out of the optional, leaving `none`, and frees the allocation once the moved-out parts are gone. The target was
  moved out while the optional kept pointing to it, so it was destroyed again with the optional: the links in it
  were released twice (a lifetime check failed later at a safe destruction of their target, with full
  instrumentation only) and owners in it were freed twice. Through a mutable link (`*(*slot)?!` with
  `slot: &mut ?*mut T`) the move is now allowed and leaves `none`, like taking any optional there.
- The heap storage owned by a `@tls` global is followed like that of a local of the thread's first function, of
  which every function using the global is handed a link: a check in a function that grows or replaces that storage
  (`memo.insert(n, r)` on a thread-local `Map`) is proven if no caller, at any depth and through recursion, holds a
  link into it over the call. A global that a function may reach without a call the compiler sees (an unresolved
  function pointer, an `@implicit` destructor, the initializer of another global, an entry hook, a test, `extern`
  code, or a thread's first function that is also called) is left as before. `--no-thread-locals` turns the
  analysis off.
- A lifetime or relocation check whose link counts no remaining operation adds to is proven after count fusion:
  when every link that could point into the checked storage is either never counted or counted and released again
  by a fused pair, the count the check reads is zero whenever it runs. It is removed together with the counting only
  it read (`--no-untaken-counts` keeps such checks, for measuring).
- Implicit constructors (D224): `@implicit pub Self init(P p)` lets a `P` convert to the struct where the target
  type is known — a declaration with a type, an assignment, an argument, a return value, a field or element
  initializer (`Celsius c = 21.5`). Never in `x := e`, for the operands of an operator or to infer type arguments,
  and never chained, except that a number, string or list literal and a collecting `for` take the parameter type
  directly (`Set[u8] s = [1, 2, 3]`, `Map[usize, [char]] m = for i in 0..10 { (i, f"{i}") }`). Several fitting
  constructors, or one competing with a built-in conversion, are an error naming them with the fix `T(x)`; a
  mismatch with a type that has implicit constructors lists the types it converts from. The constructor must be
  visible (a private one converts in its module only), take one parameter other than `Self`, have no type
  parameters of its own, no error set, no precondition and not be `unsafe`. Hovering a converted value, or the name
  or `=` of its declaration, in the language server names the conversion ("converted to `Celsius` by
  `@implicit init(f64)` of `Celsius`", linked to the constructor); the editor setting
  `oof.inlayHints.implicitConversions` (default off) also shows the call as an inlay hint around the value.
  Collection literals use the mechanism: liboof's `Map`, `Set`, `Deque` and `Heap` declare
  `@implicit init([T] elements)` (`[(K, V)]` for `Map`), so a growable array value converts as well
  (`Set[u8] s = bytes`); a fixed array value needs `Set[u8](a)`. A tuple element that is an untyped number takes the
  hinted type at once, so `(i, f"{i}")` collects into `[(usize, [char])]`.
- A local declaration that names a collection type without type arguments takes them from a collecting `for` too,
  through the element type of the type's `@implicit init([E])`: `Map m = for i in 0..10usize { (i, f"{i}") }` is a
  `Map[usize, [char]]`, `Set s = for x in xs { if x > 1 { x } }` a `Set` of the payload type. f-strings and text
  literals are taken as `[char]`, an untyped number defaults to `i32` (`Set s = for i in 0..4 { i }`); elements
  that do not have the form of `E`, a body without a value and a text literal inside an element (`(i, "x")`, which
  needs the type arguments) are errors naming the constructor. A text literal in a tuple whose hinted element type
  is `[char]` becomes owned text, so `Map[usize, [char]] m = for i in 0..3usize { (i, "x") }` checks.
- The instrumentation report lists a runtime check inside a library function at the program's own call that
  reaches it (`m.insert(n, r)` for the relocation check of `Map::insert`), with the library location as a secondary
  location; the JSON form has the fields `inside`, `called_at` and `links_from`. A relocation check labels where the
  links into the elements come from in the program (`m.get(&n)`), says when it fails (only while such a link is
  still in use: code that does not keep one is fine as written) and suggests a call that returns a copy where the
  library has one (`m.get_copy(&n)`) instead of telling to avoid links. The summary counts the checks by category and
  includes the stack checks in "N of M runtime operations eliminated statically", so the numbers add up
  (`2 checks (1 relocation, 1 stack), 0 bookkeeping operations, 0 unsafe contexts, in 1 function; 44 of 46 runtime
  operations eliminated statically`), and it is printed once: the `hbc:` line on standard error is left out when
  the text report, which ends with it, is printed.
- `f32::parse(text)` and `f64::parse(text)` (`std.num`, `impl T: float`) read a floating point number with the
  same style and errors as the integer `parse`: an optional sign, digits with an optional `.`, an optional exponent
  (`e`/`E`), and `inf`, `infinity`, `nan` in any case; no spaces, `_` or hexadecimal floats (`EMPTY` without a
  digit, `INVALID_DIGIT` otherwise). The result is correctly rounded (ties to even) for every input, subnormals and
  arbitrarily long significands included; as in Rust, numbers beyond the range give infinity and numbers below it
  zero, not an error. The conversion uses the C library's `strtod`/`strtof` through the runtime, without
  allocating (`@nowait @nopanic @noalloc`).
- Floating point numbers are formatted with as many significant digits as needed to read back as the same value
  (at least 6, as before): `{0.1 + 0.2}` prints `0.30000000000000004` and `{math::PI}` `3.141592653589793`
  instead of `0.3` and `3.14159`, and an `f32` is formatted as an `f32` (`{0.1f32}` is `0.1`). So
  `T::parse(x.to_str())` is `x` for every finite `x`. Output with an explicit precision (`{x:.2}`) is unchanged.
- `e else f` replaces `e ?? f` (D222): the payload of the optional `e`, or `f` if `e` is `none`, with the same
  precedence, evaluation and conversion rules (`a else b as T` is `(a else b) as T`). The fallback may be a block
  (`lookup(k) else { log(); 0 }`) or a jump (`else return none`). An `else` directly after the block of an `if`
  (also `if some(..) = e` and `else if`) always belongs to the `if`. `??` is no longer an operator: old code gets an
  error whose fix rewrites it to `else`. The library, the examples and the editor grammars use the new form.
  `x := e else return none` is the idiom for giving `none` back to the caller (there is no postfix `?` for it).
- Optional chaining with `e?.f`, `e?.m(..)` and `e?->f(..)` (D222): if the optional `e` is `none`, the rest of the
  postfix chain is skipped (its arguments are not evaluated) and the chain is `none`; otherwise it goes on with the
  payload. The chain covers fields, calls, indexing (`a?.items[i]`), further `?.` and the error operators
  `!`, `!!`, `catch`; a `?!` after it unwraps the whole chain (`a?.b?!`), and `f()!?.m` is `(f()!)?.m`. Results
  flatten (`?U` members give `?U`), a chain without a value is a statement (`a?.clear()`), and `a?.f = v` assigns
  only if `a` is `some`. A chain is the pattern condition it abbreviates, so it adds no runtime check: a reading
  chain on a place links it for reading only, a mutating one needs a mutable place, and `?->` moves the payload out.
  `?.` and `?->` are tokens (not before a range: `e?..b`); any other `?` after an operand is an error that suggests
  `e else return none` or `?.`. The reports name the payload as written (`b?.items`).
- An `as` that directly follows the right operand of `??` converts the whole expression (D221): `a ?? b as T` is
  `(a ?? b) as T`, also in chains (`a ?? b ?? c as T`), so `unsafe grow(p, n) ?? { oof::OUT_OF_MEMORY!! } as #mut T`
  (with `grow` returning `?#mut u8`) needs no parentheses. Converting only the fallback is written
  `a ?? (b as T)`; casts in arithmetic keep their binding (`a as f64 / b as f64`, `a ?? x as f64 / y`). After
  `catch { .. }`, `!`, `!!` and `?!` an `as` already converted the handled result. Code that wrote `a ?? b as T`
  meaning `a ?? (b as T)` now converts the result instead.
- An f-string becomes text wherever text is expected, without `.to_str()`: also where a slice or link is
  expected, `&[char]` and `&[]char` included, and where a type parameter becomes one of them, so
  `unsafe console::write_out(f"vec[{i}] = {x}\n")!!` (an overload taking `[]char` is selected over one taking
  `[]u8`), `view(f"..")` for `view(&[]char s)`, `m.get(f"k{i}")` of a `Map[[]char, V]` and `[]char s = f"x{i}"`
  work. The text is a temporary `[char]` destroyed at the end of the statement (or with the variable it
  initializes). An f-string is also the receiver of text methods and fields, `f"x{i}".len`. Printing and
  formatter writes keep their direct path without a temporary. The remaining errors say why (no type expected,
  a type that is not text, a type parameter the call does not fix), and returning the text of an f-string as a
  slice or link, which would borrow a temporary of the function, is an error that asks for the return type
  `[char]`.
- `io::readln()` returns `[char]` instead of `?[char]`: the line without its line end, and empty text at the end of
  the input (an empty line gives empty text too), so `name := io::readln()` needs no unwrapping. An I/O error still
  panics. Code that must tell an empty line from the end, such as a loop over a piped file, uses
  `while some(line) = io::try_readln()!! { .. }`; the earlier `while some(line) = io::readln()` is a type error
  whose fix calls `io::try_readln()!!`.
- `sal.heap` is typed and hands out owning raw pointers (D128, D229): `alloc[T](usize count)` returns `#own T`, a
  block for `count` values of `T` aligned for `T`, `realloc[T](&mut #own T p, usize count)` resizes the block in
  place through a link to the owning pointer (so a vector grows its `#own T` field with
  `heap::realloc(&mut this.buf, n)` without moving it out), and `dealloc[T](#own T p)` gives a block back. Failures
  are errors of the new error set `HeapErr` (`OUT_OF_MEMORY`), also when `count * sizeof(T)` does not fit into a
  `usize`; a failed `realloc` leaves `p` unchanged. This replaces the byte-level `alloc(size, align)` returning
  `?#own u8`, `realloc(p, size)` returning the block and a flag, `free` and `MAX_ALIGN` (before, `alloc` returned
  `?#mut u8` and the old block was only owned by documentation): a call of `heap::free` is an error whose fix renames
  it to `heap::dealloc`, and a call of `alloc` or `realloc` written the old way explains the new signature. A block
  that is never freed is the linear-value error, and the message and hint of that error for `#own T` name the
  freeing functions that are visible, generic ones included (`unsafe heap::dealloc(p)`, an `extern "C"` `free`),
  instead of a generic `free(p)`. A destructor may still unpack `self` when a link into its value is passed to
  `replace` (`replace(&mut this.buf, ..)` stores the new value through the link, not the link itself).
- `T x := e` is a typed declaration: the same as `T x = e`, with an empty condition, for every form of type
  (`u32 n := 4`, `#own u8 r := unsafe heap::alloc[u8](16)!!`, `mut (u32, u1) t := (1, true)`, `Pair[u32] p := ..`)
  and for global variables (`u32 LIMIT := 10`). Before, `:=` only declared variables of an inferred type, and a
  type before it was an error. `T x = e` stays valid; after a condition only `=` follows (`T x: cond := e` is an
  error that labels the condition and shows the form with `=`).
- The other operations whose failure is rare follow D218 too: the console's `Writer` (`write`, `write_line`,
  `flush`) and `Reader` (`read`, `read_line`), `env::current_dir`, `random::fill`, `random::u64_value`,
  `Rng::from_entropy` and `Child::wait` of `std.process` return plain values and panic with the error and the
  call; `try_write`, `try_write_line`, `try_flush`, `try_read`, `try_read_line`, `try_current_dir`, `try_fill`,
  `try_u64_value`, `try_from_entropy` and `try_wait` return the error. Operations that often fail (opening files,
  path and directory operations, parsing, network operations, starting programs) keep only their error set.
- `f.clone()` of a `File` (added by `std.fs`) returns a second handle to the open file and panics if the process
  has no descriptor left; `try_clone` returns that error (D218). It is an ordinary method: `File` is linear and does
  not implement the `Clone` trait, whose copies are independent.
- `PollSet::wait` of `std.net` continues a wait that a signal interrupts, with the rest of the timeout measured on
  the monotonic clock (no limit stays no limit), so it never fails with `INTERRUPTED`.
- Closing rarely fails, so `close` panics with the error and `try_close` returns it (D218): `f->close()` of a
  `File` (added by `std.fs`) and of the sockets of `std.net` (`TcpStream`, `TcpListener`, `UdpSocket`,
  `UnixStream`, `UnixListener`), and `f->try_close()!` where the error is handled. Both forms consume the handle,
  and the error-path destructors stay. The handles of `sal` (`File`, `Dir`, `DirHandle`, `Socket`) only have
  `try_close` (renamed from `close`). Applying `!`, `!!` or `catch` to a call of a function without error set
  whose sibling `try_f` has one is an error that says why and whose fix calls `try_f`, keeping the handler;
  `x->close()` on a handle that only has `try_close` names it, with the same fix.
- File contents are read and written through an open file, never through a path (D219): `Path` loses
  `read_text`, `read_bytes`, `write_text` and `write_bytes`, and `File` gains them, as `mut f := File::open(p)!`,
  `text := f.read_text()`, `f->close()`. Reading or writing an open file rarely fails, so these methods return
  plain values and panic with a message naming the error and the call; `try_read_text`, `try_read_bytes`,
  `try_write_text` and `try_write_bytes` return `FsErr` instead (D218). A method call that the receiver's type
  lacks but a type made from it has (`p.read_text()` on a `Path`) is an error that names that type, labels the
  method and hints how to make one (`mut f := File::open(x)!`) and to close it afterwards.
- A by-value `match` on a linear enum consumes it in every arm that names a variant, whatever the types of the
  payload fields: `A(id, _) =>` with a copied `id` unpacks the enum like an arm that moves a field out, and its
  copied links are released. Before, only arms moving out a field of a move type consumed it, so a linear enum
  whose payload holds only copy types was reported as "consumed on some paths only". Matching through a link, in a
  pattern condition or outside the enum's module still consumes nothing.
- Unpacking a value of a move type (`id, l := v`, `id, _ := v`, `_, .. := v`) releases the links held in its fields
  of copy types (links, optional links, copy structs and tuples of links). With full instrumentation these counts
  were never released, so destroying a target the unpacked value had linked to failed its lifetime check although
  no link to it remained; optimized instrumentation was not affected.
- Checking is faster again for programs that do not use everything the prelude offers: a module the prelude
  imports (`std.io` for `Read` and `Write`, the modules with the methods of the built-in types) is loaded only if
  the program uses one of its names or methods, together with the modules it builds on. `oofc check` of a program
  without input and output takes about 2 ms instead of 10 ms, since it no longer loads `std.io`, `sal.fs` and
  `sal.net`; the build of the compiler indexes what each of these modules provides. A rejected program is checked again with the whole prelude, so its diagnostics do not change; the
  language server always loads the whole prelude, so completion offers all of its methods.
- The hole of an f-string is ordinary code on its line: string and char literals in it are written as usual
  (`f"{u32::parse("17")!!}"`), and may contain braces and quotes; inside a hole, `\"` also stands for `"`, so the
  spelling with escaped quotes (`f"{u32::parse(\"17\")!!}"`) is accepted too. Before, the escaped spelling let the
  hole run on past the end of its line and the parser fail with "expected `}`, found end of input" at the end of
  the file. A malformed f-string (a hole without `}`, a string in a hole without its closing quote, a single `}`)
  is now reported at its hole or brace with the start of the f-string marked, and parsing continues after it on
  the same line. The editor grammars colour strings with escaped quotes in holes as strings.
- Links into enum payloads may leave the match arm (Q95), so accessors such as `?&mut Json get(&mut Json j, []char
  key)` can be written. A link that reaches storage the payload owns (through an owner or a growable array) is an
  ordinary link into that storage, judged by the usual lifetime rules. A link into the inline payload carries the
  *frozen-variant duty*: while it may be used, overwriting the enum or a value containing it, moving out of it,
  `swap`, or a call given `&mut` access to it is a compile error naming the write and the link; functions returning
  such links pass the duty on to their callers. No runtime checks are added. Overwriting a place at or below the
  target of a link (through a link an accessor returned) no longer counts as destroying that target.
- Reading standard input like in a script: `io::readln()` returns the next line without its line break (empty at
  the end of the input), `io::read()` the rest of the input; both panic if reading fails, and `io::try_readln()`
  (`none` at the end of the input) / `io::try_read()` return `IoErr` instead. They share one buffer
  over standard input (per thread, without locks or runtime checks). Program tests can feed standard input
  (`//@ stdin: ..`).
- Buffered streams (Q98): `BufWriter::finish` returns `W !IoErr`; on a failed flush the writer is given up by its
  new error-path destructor, which gives up the destination too (a file is closed), and `into_inner` is gone.
  `BufReader` is linear exactly when its source is, through the new declaration `@linear(R)` (a struct or enum that
  is linear for the instances whose argument for `R` is linear and affine for the others), so a reader of
  standard input needs no `into_inner`. `read_line` stays on `BufReader`: calling it on a plain stream is an error
  whose hint wraps the stream in a `BufReader` (a generic wrapper of the loaded modules that has the method and
  takes the value in its constructor). A generic type whose error-path destructor cannot give up a field of an
  instance (`BufWriter` of a linear type without one) is reported at that destructor, naming the field's type.
- `Read` and `Write` of `std.io` are in the prelude (Q97): `f.read_to_end(&mut out)` and `w.write_line(text)` need
  no `use`, and explicit imports stay valid. Every program now loads `std.io` (and through it `sal.console`,
  `sal.fs` and `sal.net`), which costs check time only: the generated code of a program that does not use them is
  unchanged. A type's own method still wins over a trait method of the same name, so `TcpStream::write_all` keeps
  failing with `NetErr`.
- Permissions are a type (Q99c): `Permissions` of `std.fs` (from `sal.fs`) says who (`Who::Owner`, `Group`,
  `Others`) may read, write and execute a file: `readonly()`, `readable(who)`, `set_writable(who, on)`, ... On POSIX
  the bits stay accessible through `Permissions::from_mode(0o644)` and `p.mode()`; a port for another system maps
  the type onto its own model. `OpenOptions::mode`, `File::set_permissions`, `Path::set_permissions` and
  `Metadata::permissions` use it instead of a `u32`. A bare `u32` where a struct is expected that offers a
  conversion `from_..` taking it is an error whose fix wraps the value: `Permissions::from_mode(0o644)`. Options
  that ask for no access still open the file for reading (Q99a).
- Error-path destructors (Q96): a destructor of a linear type marked `@implicit(on_error)` runs where an error
  exit (`f()!`, `oof`) gives a value up, and nowhere else; on every other path the type stays linear, so a
  function that succeeds must still close its handles (`f->close()`). Tuples and optionals are given up part by
  part, and an empty `@implicit(on_error) pub u0 drop(Self self) {}` gives up the fields (how `TcpStream` gets one
  from `net::Socket`). The destructor stays callable: `f->drop()` gives a handle up on purpose and replaces
  `f->close() catch {}`. `File`, `Dir`, `DirHandle`, the sockets of `std.net` and `sal.net` and `Lookup` have one,
  so `catch e { f->close() catch {}; oof e }` is gone from the library. The editor shows an inlay hint after
  each exit that gives something up, and `--report=json` lists them under `error_releases`. A linear value of the
  program's own type lost on an error exit gets the hint to add such a destructor.
- Preconditions may compute with integers (Q101): `+`, `-`, `*`, `/` and `%` of parameters, their fields and
  lengths, globals and literals, as in `u0 fill([]mut f64 m: n * n <= m.len, usize n)`. The arithmetic must be
  defined — a precondition holds only if every result fits into its type and no divisor is zero — so the function
  computes it without checks; arithmetic of literals that is not defined is an error. At a call the compiler knows
  such a term as a constant, as an offset of a known value (`i + 1`) or as the same value computed before (a test
  `if n * n <= m.len`, an `assume`, the caller's own precondition); otherwise the call is the usual error with the
  fixes `if` and `assume`. There is no solver. In the function, the bounds analysis bounds `m[i * n + j]` for
  `i, j < n` by the product, so neither its bounds check nor the overflow checks of `i * n` and `i * n + j` remain
  (the product rule now also removes the overflow checks of the unsigned products and sums it bounds). Conditions
  of variables still compare values only.
- Associated constants (D201): `pub T NAME = value` in an impl, named `Type::NAME` and `Self::NAME`; the value is a
  constant expression. A constant of a number type, `char` or `u1` is folded to its value like a constant global,
  so it may appear in array lengths (`[u8; u16::BITS]`) and in the initializers of constant globals.
- The standard library declares methods, associated functions and constants of the built-in types (D198, D202):
  text (`s.trim()`, `parts.join(", ")`), slices and arrays (`a.sort()`, `s.index_of(&x)`, `dst.copy_from(src)`),
  numbers (`u32::MAX`, `u32::parse("42")`, `x.checked_add(y)`, `x.count_ones()`, `x.sqrt()`, `f64::EPSILON`) and
  `char` (`c.is_digit()`). The free functions they replace are gone.
- Files are opened through their type: `File::open(p)`, `File::create(p)` and `File::append(p)` replace
  `fs::open`, `fs::create` and `fs::append`. A module of `std` may declare inherent impls of a `sal` type that it
  re-exports (`std.fs` for `File` of `sal.fs`). A call of a function that a module does not have, but one of its
  types does, names the member: `fs::open(p)` suggests `File::open(..)` (the fix), `fs::read_link(p)` the method
  `p.read_link()`.
- `std.path` moved into `std.fs` as `std.fs.path`, with the borrowed path type `Path` (`@implicit ext []char`):
  `p.exists()`, `p.parent()`, `p.join("x")`. String literals and `[char]` convert to `Path`
  (a value converts to an `@implicit` ext type through its representation).
- Text and arrays convert implicitly to growable arrays where one is expected: a string literal or another link to
  an array of copy elements `&[T; N]` and an array `[T; N]` (its elements are moved, or copied) become a new `[T]`,
  so `m.insert(0, "hansi")` works for a `Map[u32, [char]]` without `.copy()`. The conversion applies at
  arguments, declarations with a type, assignments, returns, constructor fields, list elements, `??` and `as`, never where expressions meet in a common type or to a method
  receiver. Slices `[]T` do not convert (that would hide a copy of any length); the error says so and how to copy
  explicitly. The conversion allocates: a `@noalloc` function rejects it at the converted expression, and
  `--report=allocs` lists it.
- A link to an array, in particular a string literal, converts to a link to a slice `&[]T` where one is expected,
  and `&"text"` there links to the slice: `m.get("key")` and `m.get(&"key")` of a `Map[[]char, V]` (whose `get`
  takes `&K`).
- Completion offers every method a call accepts, found with the type checker's method lookup: the methods of the
  traits a receiver implements (`"yo".to_str()`, `x.clone()`, `c.cmp(&d)`), on literals also inside unfinished
  calls, and the associated functions and constants of primitive types after `u32::` (`parse`, `MAX`).
- An f-string becomes text where `[char]`, `[]char` or an `@implicit` ext type of text (`Path`) is expected, as
  with `.to_str()`: `take(f"item {n}")`,
  `[char] label(u32 n) { f"item {n}" }`.
- Collection literals (D200): an array literal initializes a library collection where one is expected,
  `Set[u8] s = [1, 2]`, `Map[u32, [char]] m = [(0, "ju"), (1, "joseph")]`, through the collection's implicit
  constructor `@implicit init([E] elements)` (D224; liboof's `Map`, `Set`, `Deque` and `Heap` have one). A local
  variable may name a generic type without type arguments when it has an initializer, `Set s = [1, 2]`,
  `Map m = make()`; the arguments are taken from the initializer. The literal allocates (`@noalloc`,
  `--report=allocs`). New warning `duplicate_key` for a constant key given twice in a map literal.
- Arrays, slices and growable arrays of formattable elements implement `Fmt` (D203): `f"{v}"` writes `[1, 2, 3]`,
  nested sequences nest, `#` reaches the elements, and a `T: Fmt` bound accepts them. Text (`[char]`, `[]char`)
  still prints as text.
- The methods, associated functions and constants of the built-in types need no `use` any more: the prelude loads
  the modules that declare them (`std.str`, `std.string`, `std.slice`, `std.mem`, `std.num`, `std.bits`,
  `std.math`), so `"  x ".trim()` and `u32::MAX` work in every program. Only the library functions and globals a
  program reaches are type-checked in their bodies, analysed, reported and emitted, and the initializers of unused
  library globals do not run. The library modules are parsed once per process.
- A call through a module that is not imported (`io::println(..)` without `use std.io`) is reported as such, with
  the `use` item as the fix.
- Language server: go to definition, find references and hover lead into the sources of liboof (`std`, `sal`,
  `cix`). The server writes read-only copies of the embedded library into the cache directory
  (`<cache>/oof/liboof-<version>-<fingerprint>/`); an open library file gets hover, further go to definition, the
  outline and semantic tokens from the program using it, and no diagnostics.
- A name imported with a private `use` is no longer part of the module's interface, as the language reference
  specifies: `use std.fs::{ OpenFlags }` is an error ("imported by module 'std.fs' but not re-exported") with
  the hint to import it from `sal.fs`. The prelude re-exports `Eq`, `Ord`, `Ordering`, `Fmt` and `Formatter` with
  `pub use`.
- `std.net`: IPv4, IPv6 and socket addresses (parsing, formatting as RFC 5952 recommends, `Eq`, `Hash`,
  classification such as `is_loopback`), linear `TcpListener`, `TcpStream`, `UdpSocket`, `UnixStream` and
  `UnixListener` with timeouts, non-blocking mode and the common options, name resolution (`net::resolve`,
  `TcpStream::connect(host, port)`), a `PollSet` for event loops, and raw descriptors (`AsFd`, `into_fd`,
  `unsafe from_fd`) for libraries that wrap sockets. Like the rest of liboof it adds no runtime check to a program.
- `sal.net`, its interface in the SAL: one linear `Socket` handle, `poll` and `resolve`. The port `posix` handles the
  differences between Linux and macOS in a C helper (socket address layouts, `SOCK_CLOEXEC`/`accept4` or `fcntl`,
  `MSG_NOSIGNAL` or `SO_NOSIGPIPE`): a write to a closed connection fails with `BROKEN_PIPE` instead of killing the
  process with SIGPIPE.
- A slice `a[lo..hi]` passed to overloads that all take mutable slices is mutable, so `s.read(buf[n..])` selects
  between `read([]mut u8)` and `read([]mut char)` (it was rejected as an immutable slice).
- A method call on text finds no method of an `@implicit` ext type of text (`"a/b".parent()`): the error now names
  the type and shows how to convert first, `Path p = "a/b"` or `("a/b" as Path).parent()`, with the `as` form as a
  fix.
- Fixes: a float literal that rounds to the largest finite `f32` (`3.40282347e38`) is accepted; trait methods are
  found on slices (`ab.hash(&mut h)` for a `[]char`) and through them on arrays and growable arrays; completion
  after `use std.` offers `fs` once, for both `std.fs` and `std.fs.path`.
- Check subsumption: an access check (`A`) is erased where an earlier access check of the same object, which
  checked a write or which checked a read before a read, passed on every path, with no view registration, lock,
  call, write to the variables the place is reached through, or store of a link through a link in between. The
  report lists each such check as erased, with the check that subsumes it (JSON: `subsumed`). A function that
  updates several fields through a `&mut` parameter keeps two access checks instead of one per access. A bounds
  check (`B`) is erased where an earlier bounds check of the same index and length passed (`a[i] = a[i] + 1` has
  one check), until the index variable, the array's length or the array variable may have changed. The length of a
  growable array in a variable no link points into, and of a slice, is kept across calls; `push` and `pop` end only
  what is known about their own array (and arrays of the same type reached through links); `x % n` (unsigned) is
  known to be below `n`. 25 of the 155 remaining bounds checks of the benchmarks go away.
- Slices (and so arrays and growable arrays) have `get(i)` and `get_mut(i)`, which return `?&T` / `?&mut T`: `none`
  where `i` is not below the length, instead of a panic, and no bounds check.
- The advice of a remaining bounds check names what is missing where the compiler sees it: the precondition of a
  parameter index (`add the precondition \`src < verts.len\` to the parameter \`src\` of \`bfs\``, also as a quick fix
  in the editor), iterating over the length, binding a repeated index expression once, or testing an index read
  from data (or using `get`). Following these hints removes 55 of the 130 remaining bounds checks of the benchmarks.
- The compiler proves more bounds checks and preconditions: the length of a growable array is known from the
  pushes that built it (a literal, `k` pushes, `n` pushes in a loop over `0..n`); `lo + (hi - lo) / 2` lies between
  `lo` and `hi`; the facts of every part of `a && b && c` reach a loop body; and callers' precondition checks use the
  same rules for lengths as bounds checks (element writes and calls that cannot reach an array keep its length,
  `x % n < n`, `&mut v` passed as a slice has `v.len`). Conditions read through a link argument print as written
  (`ents.len`).
- A call keeps what the caller knows about an array's length where the callee cannot resize it: every function gets
  a summary of the array types it may resize or replace for its callers (through its callees too), so `v[i]` after
  `bump(&mut v)` needs no new check when `bump` only writes elements.
- `a.max(b)`, `a.min(b)` and `a.clamp(lo, hi)` are methods of every copy type with a total order (D208): numbers,
  `char`, and `@copy` structs and enums implementing `Ord`, through a blanket impl `impl T: Ord + Copy` in `std.cmp`.
  A type's own methods and trait methods come first (`f32`/`f64` keep their NaN-aware `max`). The free functions
  `cmp::max` and `cmp::min` are gone.
- `std.io` has the byte stream traits `Read` (`read`, `read_exact`, `read_to_end`, `read_text_to_end`) and `Write`
  (`write`, `write_all`, `write_text`, `write_line`, `flush`), implemented by `fs::File`, the console's `Reader` and
  `Writer`, `net::TcpStream` and `net::UnixStream`. Their provided methods fail with the new `IoErr`
  (`FsErr | NetErr | ConsoleErr | EndErr`); the types' own methods keep their precise error sets. The functions
  `fs::read_to_end` and `fs::write_all` are replaced by the trait methods.
- Sleeping is a method of `Duration`: `Duration::from_millis(20).sleep()` replaces `time::sleep(d)`.
- A method call that finds no method, where a trait that is not imported has one for the receiver's type, names
  the trait and its module and offers the import as a fix (`use std.io::{ Write }`, also a quick fix in editors).
  Completion after `.` offers such trait methods and adds the import when one is accepted.
- Buffered streams in `std.io`: `BufReader[R: Read]` (`r.read_line(&mut line)`) and `BufWriter[W: Write]`, with a
  buffer of `io::BUFFER_SIZE` (8 KiB) bytes, implementing `Read` and `Write` themselves. Both are linear, so buffered
  output is never lost unnoticed: `w->finish()` passes it on and returns the destination together with the error, if
  any (a file comes back for closing even when writing failed); `w->into_inner()!` does the same for an affine
  destination such as the console. No flush on drop: a destructor could not report the error.
- Reading a line of standard input is a method of the console reader, `io::stdin().read_line(&mut line)`, which
  fills a reused buffer and returns `false` at the end; it replaces the function `io::read_line()`.
- `v.clear()` empties a growable array of any element type, dropping the elements and keeping the buffer.
- Files and paths can do what a systems program needs. `File`: positional I/O without moving the position
  (`f.read_at(buf, offset)`, `f.write_at(bytes, offset)`), `f.position()`, `f.set_len(n)`, `f.sync_data()`,
  `f.metadata()` and `f.set_permissions(0o600)`; on macOS `f.sync()` now flushes the drive's cache too
  (`F_FULLFSYNC`). `Path`: `p.is_file()`, `p.is_dir()`, `p.is_symlink()`, `p.symlink_metadata()`,
  `p.set_permissions(mode)`, `p.canonicalize()`, `p.symlink_to(target)`, `p.read_link()`, `p.create_dir_all()`,
  `p.remove_dir_all()` (links inside are removed, not followed) and `p.copy(to)` (contents and permissions).
  `fs::OpenOptions()` builds any other way to open a file: `.read()`, `.write()`, `.append()`, `.truncate()`,
  `.create()`, `.create_new()`, `.mode(0o600)`, then `.open(p)`. `Metadata` has the permission bits
  (`m.permissions`), and `std.fs` re-exports `Seek`.
- `sal.fs`: `OpenFlags` has the permission bits of a created file (`mode`, a new last field), `Metadata` the
  permission bits of the file (`permissions`, after `kind`); new `File` methods `read_at`, `write_at`, `position`,
  `set_len`, `sync_data`, `metadata` and `set_permissions`, and functions `set_permissions`, `real_path`, `symlink`
  and `read_link`.
- `p.remove_dir_all()` is safe when another process changes the tree at the same time (the symbolic link race of
  CVE-2022-21658): it walks the tree by directory handles, opening each directory relative to its parent without
  following links and removing each entry relative to its directory, so a directory replaced by a link while the
  tree is removed is removed as a link and nothing outside the tree is reached. It holds one open descriptor per
  directory level. `sal.fs` has the handle for this, `DirHandle` (`open_dir_handle`, `h.open_subdir(name)`,
  `h.entries()`, `h.remove_file(name)`, `h.remove_dir(name)`, `h->close()`).
- Hard links and second file handles: `p.hard_link_to(target)` (a symbolic link `target` is linked itself, on
  every system) and `f.try_clone()`, a second linear handle sharing the position. `sal.fs` has `hard_link` and
  `File::try_clone`.
- `p.copy(to)` lets the system copy the data where it can (`copy_file_range` on Linux, which may share the
  blocks on Btrfs and XFS) and copies through a buffer elsewhere, also for files of `/proc`. `sal.fs` has
  `File::copy_range_to`.
- `p.read_dir()` returns the entries of the directory, `fs::DirEntry`, instead of their names: `e.name()`,
  `e.path()`, `e.kind()` (from the listing, looked up only where the file system does not report it),
  `e.metadata()` and `e.symlink_metadata()`. In `sal.fs`, `DirEntry.kind` is optional: `none` where the listing
  has no kind (`DT_UNKNOWN`) instead of `Other`.
- Bounds checks in loops whose index is not the loop counter are proven where the loop keeps the index in bounds:
  an index that only moves down from a valid one (`mut j := i`, then `j -= 1`; `mut hi := a.len`, then `hi = mid`),
  two indices that move towards each other, the parent index of a binary heap (`i = (i - 1) / 2`), and a value chosen
  by a branch from two values in bounds. Insertion sort, binary search, reverse iteration and the sift loops of a
  heap need no bounds check. Overwriting an element that holds links no longer ends what is known about the length
  of its array.
- The report names the missing precondition (D242): when a bounds check, an overflow or a division is not proven
  only because a fact about a parameter is missing, the analysis finds the weakest such fact under which it proves
  the check (`players.len > 0`, `i < a.len`, `n <= a.len`, `n * n <= grid.len`, `d != 0`, `b <= 155`), says in
  "why" which case fails without it ("`top` is smaller than `players.len` on every path except when `players` is
  empty: then `top` is 0"), and suggests it in source syntax (`[]Player players: players.len > 0`) with returning an
  optional as the alternative. The precondition comes as a quick fix in the editor and in static-mode errors, and
  as `fixes` (title, location, inserted text) in `--report=json`; `--report=panics` and `@nopanic` errors give the
  same advice for overflows, divisions and shifts. A precondition is suggested only if the analysis proves the
  check with it assumed. The other bounds hints now say in "why" what is missing (a bound not tied to the length,
  an index read from memory, a repeated index expression).
- A read of freed memory in safe code is fixed. If the owner of a shared object (`*mut sync T o`) was moved on some paths
  only, the end of its scope or an assignment to `o` ran the destructors of the object's parts before it checked for
  links to the object. Another task could be in a `lock` block on it. The check now comes first, as for every other
  shared object. The last versions rejected such programs with "internal error: `*o` is used without its lock"; they
  compile again.
- `oofc run --interpret` names the same place as a native build when a check fails after a destructor has run: the
  destruction, for example the assignment that overwrites the owner. Before, it named the last statement that the
  destructor ran.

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
