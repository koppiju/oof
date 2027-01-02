//! What hover shows on the syntax of the language that names nothing: the keywords (also the contextual ones), the
//! attributes and the sigils and operators with a meaning of their own (`#own T`, `?.`, `:=`, ...). Each entry is a
//! short explanation in the words of the language reference, an optional example and the reference section it comes
//! from (a path below `docs/`, checked by the tests to exist), so that the table follows the book. Features that the
//! book marks with a version carry it (`since 0.0.13 (preview)`).
//!
//! What an attribute does is taken from the compiler's attribute table (`datastructures::attributes`, which the type
//! checker validates against and completion offers); this module adds its example and its reference section.

/// The documentation of a keyword, sigil or operator.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SyntaxDoc {
    /// what the hover classification looks the entry up by: the keyword (`lock`), or the sigil with a suffix that
    /// tells its uses apart (`!` forwards an error, `!E` declares the error type)
    pub key: &'static str,
    /// how the construct is written, the heading of the hover: `lock x as [mut] v { .. }`
    pub form: &'static str,
    /// what it does, in one or two sentences (Markdown)
    pub text: &'static str,
    /// a short example in oof (empty: none)
    pub example: &'static str,
    /// the section of the reference, relative to `docs/`: `language-reference/src/concurrency.md#lock-blocks`
    pub book: &'static str,
    /// the version since which the feature exists, as the book marks it (empty: since the first version)
    pub since: &'static str,
}

/// The reference section and example of an attribute; what it does comes from [`AttrSpec::doc`].
///
/// [`AttrSpec::doc`]: crate::datastructures::attributes::AttrSpec::doc
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AttrDoc {
    pub name: &'static str,
    pub example: &'static str,
    pub book: &'static str,
    pub since: &'static str,
}

/// The entry of the keyword or sigil `key`.
pub fn syntax_doc(key: &str) -> Option<&'static SyntaxDoc> {
    SYNTAX.iter().find(|d| d.key == key)
}

/// The entry of the attribute `name`.
pub fn attr_doc(name: &str) -> Option<&'static AttrDoc> {
    ATTRIBUTE_DOCS.iter().find(|d| d.name == name)
}

/// The page of the reference section `section` as a reader of the books finds it: `Language reference: Capabilities`.
pub fn page_name(section: &str) -> String {
    let file = section.split('#').next().unwrap_or(section);
    let title = PAGES.iter().find(|(page, _)| *page == file).map_or(file, |(_, title)| title);
    let book = match file.split('/').next() {
        Some("compiler-reference") => "Compiler reference",
        Some("stdlib-reference") => "Standard library reference",
        _ => "Language reference",
    };
    format!("{book}: {title}")
}

/// The reference section `section` as a link for a client that shows the books: `oof-docs:`, then the page below the
/// directory of the books and the anchor (`oof-docs:language-reference/items/capabilities.html#pure-functions-pure`).
pub fn section_link(section: &str) -> String {
    let (file, anchor) = section.split_once('#').map_or((section, String::new()), |(f, a)| (f, format!("#{a}")));
    let page = file.replacen("/src/", "/", 1).replace("README.md", "index.md");
    format!("oof-docs:{}.html{anchor}", page.trim_end_matches(".md"))
}

/// The titles of the pages the entries refer to: the page's heading, without a list or keyword after a colon. The
/// tests compare them with the pages, so that a renamed page cannot leave an old title here.
const PAGES: &[(&str, &str)] = &[
    ("compiler-reference/src/warnings.md", "Warnings"),
    ("language-reference/src/concurrency.md", "Concurrency"),
    ("language-reference/src/conditions.md", "Conditions"),
    ("language-reference/src/errors.md", "Error handling"),
    ("language-reference/src/expr/blocks.md", "Blocks and declarations"),
    ("language-reference/src/expr/calls.md", "Calls and methods"),
    ("language-reference/src/expr/control-flow.md", "Control flow"),
    ("language-reference/src/expr/format.md", "Formatting"),
    ("language-reference/src/expr/lambdas.md", "Lambdas"),
    ("language-reference/src/expr/match.md", "Pattern matching"),
    ("language-reference/src/expr/operators.md", "Operators"),
    ("language-reference/src/hbc/assume.md", "Assumptions"),
    ("language-reference/src/hbc/static-mode.md", "Static mode"),
    ("language-reference/src/items/annotations.md", "Annotations in libraries"),
    ("language-reference/src/items/capabilities.md", "Capabilities"),
    ("language-reference/src/items/enums.md", "Enums"),
    ("language-reference/src/items/ext.md", "`ext`"),
    ("language-reference/src/items/extern.md", "`extern`"),
    ("language-reference/src/items/functions.md", "Functions"),
    ("language-reference/src/items/globals.md", "Global variables"),
    ("language-reference/src/items/modules.md", "Modules and `use`"),
    ("language-reference/src/items/structs.md", "Structs"),
    ("language-reference/src/items/traits.md", "Traits and implementations"),
    ("language-reference/src/items/visibility.md", "Visibility"),
    ("language-reference/src/lexical/keywords.md", "Identifiers and keywords"),
    ("language-reference/src/ownership/lifecycle.md", "Object lifecycle"),
    ("language-reference/src/stdlib/cix.md", "Compiler intrinsics"),
    ("language-reference/src/stdlib/index.md", "The library: liboof"),
    ("language-reference/src/types/arrays.md", "Arrays and slices"),
    ("language-reference/src/types/functions.md", "Function types"),
    ("language-reference/src/types/indirection.md", "Owners, links and raw pointers"),
    ("language-reference/src/types/optionals.md", "Optionals"),
    ("language-reference/src/types/primitive.md", "Primitive types"),
    ("language-reference/src/unsafe.md", "Unsafe code and FFI"),
    ("stdlib-reference/src/builtin-types.md", "Built-in types"),
    ("stdlib-reference/src/fmt.md", "std.fmt"),
    ("stdlib-reference/src/introduction.md", "Introduction"),
    ("stdlib-reference/src/io.md", "std.io"),
    ("stdlib-reference/src/prelude.md", "The prelude"),
];

/// Shorthand for the entries of [`SYNTAX`].
const fn doc(
    key: &'static str,
    form: &'static str,
    text: &'static str,
    example: &'static str,
    book: &'static str,
    since: &'static str,
) -> SyntaxDoc {
    SyntaxDoc { key, form, text, example, book, since }
}

const fn attr(name: &'static str, example: &'static str, book: &'static str, since: &'static str) -> AttrDoc {
    AttrDoc { name, example, book, since }
}

const LEX: &str = "language-reference/src/lexical/keywords.md#keywords";

/// The keywords, the contextual keywords and the sigils and operators.
pub const SYNTAX: &[SyntaxDoc] = &[
    // keywords
    doc(
        "as",
        "e as T",
        "Converts `e` to the type `T` (only the conversions the reference lists). Also names a binding: \
         `use std.time as clock`, `ext u64 as Meters`, `lock x as mut v`.",
        "u64 wide = small as u64",
        "language-reference/src/expr/operators.md#as",
        "",
    ),
    doc(
        "assume",
        "assume condition  ·  R f(params) assume c { .. }  ·  while c assume inv { .. }",
        "States a condition the compiler cannot prove: it is checked at run time (a panic if it fails) and is a fact \
         for the compiler afterwards. The only checks allowed at run time in `@strict` code. It stands wherever `ensure` \
         can: after a signature it is a postcondition checked at every return, after a loop head an invariant checked \
         before every iteration.",
        "drain(&mut workers)\nassume workers.len == 0",
        "language-reference/src/hbc/assume.md",
        "since 0.0.6",
    ),
    doc(
        "break",
        "break [value]",
        "Leaves the innermost loop; a `loop` takes the value of the `break` that ends it. oof has no loop labels.",
        "",
        "language-reference/src/expr/control-flow.md#break-and-continue",
        "",
    ),
    doc(
        "catch",
        "call catch v, call catch [e] { .. }",
        "Handles the failure of a fallible call or a stored `Result` (any `Fallible` value): if it failed, the value \
         `v` is used instead, or the block is evaluated (with the error bound to `e` if named), giving the value or \
         diverging. It binds like `else`, which it chains with: `r catch 0 else 0` handles a `Result[?u32, E]`.",
        "u32 r = div(x, y) catch 0",
        "language-reference/src/errors.md#catch",
        "",
    ),
    doc(
        "class",
        "class",
        "Reserved: it has no meaning since 0.0.5 (a class is now a `struct`) and stays a keyword so that old code \
         gets a clear error.",
        "",
        LEX,
        "",
    ),
    doc(
        "context",
        "context",
        "Reserved: `context { .. }` blocks are replaced by `thread::spawn { .. }`; the word stays a keyword so \
         that old code gets an error with the fix.",
        "",
        "language-reference/src/concurrency.md#spawning-threads",
        "",
    ),
    doc(
        "continue",
        "continue",
        "Skips the rest of the body of the innermost loop and starts its next iteration.",
        "",
        "language-reference/src/expr/control-flow.md#break-and-continue",
        "",
    ),
    doc(
        "discard",
        "discard e",
        "Evaluates `e` and destroys its value at once: the way to ignore a result that must be used. It does not \
         handle errors (`discard f()!`).",
        "discard compute(1, 2)",
        "language-reference/src/items/functions.md#discarding-results",
        "",
    ),
    doc(
        "else",
        "if c { .. } else { .. }",
        "The branch taken when the condition of the `if` is false; `if` with `else` is an expression. An `else` \
         right after the block of an `if` always belongs to the `if`; after any other expression it is the fallback \
         of an optional (`e else f`).",
        "",
        "language-reference/src/expr/control-flow.md#conditions",
        "",
    ),
    doc(
        "e else f",
        "e else f",
        "The payload of the optional `e` if it is `some`, otherwise `f`, which is evaluated only then: a value, a \
         block or a jump (`else return none`). An `as` after `f` converts the whole expression. Replaces `??`. It \
         binds like `catch`, which it chains with: `o else 0 catch 1` handles a `?Result[u32, E]`.",
        "u32 port = parse_port(s) else 8080",
        "language-reference/src/expr/operators.md#else",
        "since 0.0.9",
    ),
    doc(
        "ensure",
        "R f(params) ensure c { .. }  ·  for x in e ensure c { .. }  ·  ensure c",
        "A condition the compiler proves, never checked at run time. After a signature, the postcondition: proven \
         at every normal return, known to callers after the call (the result is named like the function). After \
         the head of a loop, a loop invariant (since 0.2.5): proven when the loop starts and on every path into the \
         next iteration, known at the head of each iteration and after the loop. As a statement (since 0.2.5), \
         proven where it stands and a fact afterwards: the static partner of `assume`.",
        "u32 max(u32 a, u32 b) ensure max >= a && max >= b { if a > b { a } else { b } }\n\
         for i in 0..n ensure seen <= i { .. }",
        "language-reference/src/conditions.md#loop-invariants-and-ensure",
        "since 0.2.4 (preview)",
    ),
    doc(
        "enum",
        "enum Name(A, B(T), C(T x, U y))",
        "Declares an enum: a C-like enumeration or a sum type whose variants carry tuple or record payloads. \
         Copied if all payloads can be copied and it has no destructor, unless declared `@affine` or `@linear`.",
        "enum Shape(Circle(f32 r), Rect(f32 w, f32 h))",
        "language-reference/src/items/enums.md",
        "",
    ),
    doc(
        "ext",
        "ext T as Name",
        "Creates a new type with the representation of an existing one: it inherits its functions and trait impls \
         and can be given more (the way to add an impl to a type declared elsewhere).",
        "@explicit ext u64 as Meters",
        "language-reference/src/items/ext.md",
        "",
    ),
    doc(
        "extern",
        "extern \"C\" { .. }",
        "Declares functions implemented outside of oof (usually in C), called with the platform's C calling \
         convention.",
        "extern \"C\" {\n    pub usize strlen(#char s)\n}",
        "language-reference/src/items/extern.md",
        "",
    ),
    doc("false", "false", "The `u1` (boolean) value false.", "", "language-reference/src/types/primitive.md", ""),
    doc(
        "fn",
        "fn R (A, B) [!E]",
        "A function type: a pointer to a function taking `A`, `B` and returning `R` (a copy type). Functions are \
         declared without a keyword; lambdas are written `(a, b) => ..`.",
        "fn u32 (u32, u32) add = (a, b) => a + b",
        "language-reference/src/types/functions.md",
        "",
    ),
    doc(
        "for",
        "for [&|&mut] x in e { .. }",
        "Runs the body once for every element of a range, array, slice or growable array, or for every value of an \
         iterator (`Iterator`, `Iterable` for `&c`, `IterableMut` for `&mut c`, `IntoIterator` for `c`); the binder \
         says whether `x` holds the element or links to it.",
        "for &p in points { total += p.x }",
        "language-reference/src/expr/control-flow.md#for",
        "",
    ),
    doc(
        "if",
        "if c { .. } [else { .. }]",
        "Evaluates the block if the condition holds; with `else` it is an expression. `if some(x) = opt { .. }` \
         binds the payload of an optional.",
        "",
        "language-reference/src/expr/control-flow.md#conditions",
        "",
    ),
    doc(
        "impl",
        "impl [Trait for] Type { .. }",
        "Declares the associated functions and methods of a type (`R .m()` reads, `R mut.m()` mutates), or \
         implements a trait for it.",
        "impl Counter {\n    u0 mut.inc() { this.n += 1 }\n}",
        "language-reference/src/items/traits.md#impl-blocks",
        "",
    ),
    doc(
        "in",
        "for x in e | x in c",
        "Separates the loop variable from the iterand in `for`. As an operator, `x in c` is whether `c` (a range, \
         an array or a type with `.contains`) holds `x`; `x !in c` is its negation.",
        "if c in 'a'..='z' { .. }",
        "language-reference/src/expr/operators.md#membership",
        "since 0.0.7 (as an operator)",
    ),
    doc(
        "lock",
        "lock x as [mut | frame] v, .. { .. }",
        "Gives the block shared (`as v`) or exclusive (`as mut v`) access to a place. On `sync` storage it takes the \
         reader-writer lock (`as v` a read lock that several readers share) and may wait; all locks of one block are taken together, and safe code never waits \
         while holding a lock, so it cannot deadlock. `as frame f` only keeps the structure of `sync` storage (the lengths \
         of arrays, which object is where): places within it are locked further (`lock f.players[i] as mut p`), nested \
         in tree order, so that tasks write different parts at the same time (hierarchical locks, preview).",
        "lock counter as mut c { c += 1 }",
        "language-reference/src/concurrency.md#lock-blocks",
        "preview since 0.0.1",
    ),
    doc(
        "loop",
        "loop { .. }",
        "Repeats its body until `break`, `return`, an error or a panic leaves it; its value is the value of the \
         `break`.",
        "",
        "language-reference/src/expr/control-flow.md#loop",
        "",
    ),
    doc(
        "match",
        "match e { pattern [if guard] => .., }",
        "Evaluates `e` once and takes the first arm whose pattern matches (and whose guard holds); the arms must \
         cover every value.",
        "match shape {\n    Circle(r) => 3.14 * r * r,\n    Rect(w, h) => w * h,\n}",
        "language-reference/src/expr/match.md#match",
        "",
    ),
    doc(
        "mut",
        "mut x := e | &mut T | *mut T | R mut.m()",
        "Makes a variable or field reassignable and mutable in place. In types it gives write access to the target \
         (`&mut T`, `*mut T`, `#mut T`, `[]mut T`); `mut.m` declares a method that mutates `this`.",
        "mut i := 0\ni += 1",
        "language-reference/src/expr/blocks.md#variable-declarations",
        "",
    ),
    doc(
        "new",
        "new e",
        "Moves the value into a new heap allocation and returns its unique owner `*mut T` (which converts to the \
         read-only `*T`); the allocation is freed with its owner. `new [T]` creates an empty growable array.",
        "p := new Point(1, 2)        // *mut Point",
        "language-reference/src/expr/operators.md#prefix-operators",
        "",
    ),
    doc(
        "none",
        "none",
        "The empty value of an optional type `?T` (the null pointer for optional owners and links).",
        "?u32 a = none",
        "language-reference/src/types/optionals.md",
        "",
    ),
    doc(
        "oof",
        "oof::V | oof::V(args) | oof e | oof::V!!",
        "Throws an error: the function fails with the variant `V` of its error type (constructed with `args` if it \
         has a payload) or with the value `e`, converted to the error type, like a `return`. `oof::V!!` panics \
         instead.",
        "if b == 0 { oof::DIV_ZERO }",
        "language-reference/src/errors.md#throwing-errors",
        "",
    ),
    doc(
        "override",
        "override R .m(..)",
        "Marks a member of a trait impl that intentionally replaces a provided function of the trait; replacing one \
         without it is an error.",
        "override u1 .larger_than(&Self other) { this.side > other.side }",
        "language-reference/src/items/traits.md#override",
        "",
    ),
    doc(
        "pub",
        "pub",
        "Makes an item, field or member public: usable by every module that can name it. Everything is private to \
         its module by default.",
        "pub struct Point(pub i32 x, pub i32 y)",
        "language-reference/src/items/visibility.md",
        "",
    ),
    doc(
        "return",
        "return [e]",
        "Leaves the function with the value `e`, destroying its live locals. The last expression of a body is its \
         value without `return`.",
        "",
        "language-reference/src/expr/control-flow.md#return",
        "",
    ),
    doc(
        "Self",
        "Self",
        "The type an `impl` block or trait is about; in a trait, the implementing type.",
        "",
        "language-reference/src/items/traits.md#impl-blocks",
        "",
    ),
    doc(
        "sizeof",
        "sizeof(T)",
        "The size of a value of type `T` in bytes (a `usize`), padding included: exactly C's `sizeof` of the type \
         the compiler emits.",
        "#own Node n = unsafe malloc(sizeof(Node)) as #own Node",
        "language-reference/src/expr/operators.md#typeof-and-sizeof",
        "",
    ),
    doc(
        "some",
        "some(v)",
        "The optional value holding `v`; as a pattern (`if some(x) = opt`) it binds the payload. A `T` converts to \
         `?T` implicitly.",
        "?u32 b = some(5)",
        "language-reference/src/types/optionals.md",
        "",
    ),
    doc(
        "static",
        "static",
        "Reserved: it has no meaning since 0.0.2 (globals need no keyword) and stays a keyword so that old code gets \
         a clear error. The attribute `@static` turns on static mode.",
        "",
        LEX,
        "",
    ),
    doc(
        "struct",
        "struct Name(T a, U b)",
        "Declares a struct: a named product type with its fields in parentheses. Copied if all fields can be \
         copied and it has no destructor, unless declared `@affine` (moved, destroyed implicitly) or `@linear` (consumed \
         explicitly).",
        "struct Buffer([u8] data)",
        "language-reference/src/items/structs.md",
        "",
    ),
    doc(
        "this",
        "this",
        "The value a method was called on: a link `&Self` in `R .m()`, `&mut Self` in `R mut.m()`.",
        "f64 .area() { this.w * this.h }",
        "language-reference/src/items/traits.md#methods",
        "",
    ),
    doc(
        "trait",
        "trait Name { .. }",
        "Declares a trait: functions a type provides by implementing it (`impl Name for T`); members with a body \
         are defaults.",
        "trait Shape {\n    f64 .area()\n}",
        "language-reference/src/items/traits.md#traits",
        "",
    ),
    doc("true", "true", "The `u1` (boolean) value true.", "", "language-reference/src/types/primitive.md", ""),
    doc(
        "typeof",
        "typeof(e)",
        "The name of the static type of `e` as a string literal (`\"u32\"`); `e` is not evaluated.",
        "[]char t = typeof(1u8 + 2)       // \"u8\"",
        "language-reference/src/expr/operators.md#typeof-and-sizeof",
        "",
    ),
    doc(
        "unreachable",
        "unreachable | unreachable(\"reason\")",
        "Claims that this point is never reached (type `never`). The compiler tries to prove it and then generates \
         nothing; otherwise it is a runtime check `N` that panics with the reason, reported like other checks. \
         `cix.hint::unreachable()` is the unchecked optimizer hint (unsafe).",
        "_ => unreachable(\"only + and - can occur here\")",
        "language-reference/src/expr/control-flow.md#unreachable",
        "since 0.0.12 (preview)",
    ),
    doc(
        "unsafe",
        "unsafe { .. } | unsafe e | unsafe R f(..)",
        "An unsafe context, where the compiler trusts the code: dereferencing raw pointers, calling unsafe and \
         foreign functions. `unsafe e` extends to the end of the expression; an `unsafe` function may only be \
         called in one.",
        "i32 v = unsafe *p",
        "language-reference/src/unsafe.md#unsafe-contexts",
        "",
    ),
    doc(
        "use",
        "use path [as name] | use path::{a, b}",
        "Imports a module (`use std.io`, then `io::println`) or items of it; `use T as Name` declares a type \
         alias.",
        "use std.time as clock",
        "language-reference/src/items/modules.md#use-declarations",
        "",
    ),
    doc(
        "while",
        "while c { .. }",
        "Repeats the body as long as the condition holds; `while some(x) = next() { .. }` binds a payload.",
        "",
        "language-reference/src/expr/control-flow.md#while",
        "",
    ),
    // contextual keywords
    doc(
        "sync",
        "sync x := e | &sync T | &mut sync T | *mut sync T",
        "Storage shared by tasks: carries a reader-writer lock and is only accessed inside a `lock` block. `&x` \
         lends it as `&sync T`, for read locks; `&mut x` as `&mut sync T`, also for write locks. Elsewhere `sync` is \
         an ordinary identifier. (Formerly `smu`.)",
        "sync i64 counter = 0\nadd(&mut counter)                    // u0 add(&mut sync i64 c)\nlock counter as c { io::println(f\"{c}\") }",
        "language-reference/src/concurrency.md#shared-variables",
        "preview since 0.0.1",
    ),
    doc(
        "spawn",
        "thread::spawn { .. } | thread::spawn f(x) | executor.spawn { .. }",
        "Runs the block or call concurrently with the code after it — on a new thread, or on the threads of an \
         executor (`thread::Serial()`, `thread::Pool(n)`) — and evaluates to a linear `Future[T]`, which must be \
         consumed by `f->join()` (wait and take the value) or `f->cancel()`. In the call form the callee and the \
         arguments are evaluated before the spawn. Elsewhere `spawn` is an ordinary identifier.",
        "use std.thread\nf := thread::spawn { total(&left) }\ni64 all = f->join() + total(&right)",
        "language-reference/src/concurrency.md#spawning-threads",
        "preview since 0.1.0",
    ),
    // sigils of types and pointer operators
    doc(
        "?",
        "?T",
        "An optional: either `none` or `some(v)`. Copy if `T` is; `?*T` and `?&T` are a single pointer.",
        "?u32 port = parse_port(s)",
        "language-reference/src/types/optionals.md",
        "",
    ),
    doc(
        "*",
        "*T | *e",
        "In a type, `*T` is an owner: the unique handle to a heap allocation (from `new`) whose target is read-only; \
         it frees the allocation when it is destroyed. As a prefix operator, `*e` dereferences an owner, link or raw \
         pointer.",
        "*Point q = new Point(1, 2)",
        "language-reference/src/types/indirection.md#owners",
        "",
    ),
    doc(
        "*mut",
        "*mut T",
        "An owner of a mutable target: the unique handle to a heap allocation whose fields can be changed through \
         it (what `new` returns); it converts to the read-only `*T`.",
        "p := new Point(1, 2)        // *mut Point\np.x = 3",
        "language-reference/src/types/indirection.md#owners",
        "since 0.0.7",
    ),
    doc(
        "&",
        "&T | &e",
        "In a type, `&T` is a link: a copyable reference with read access that never dangles (destroying its \
         target while it exists is rejected, or checked at run time and reported). As a prefix operator, `&e` \
         links to the place `e`; of shared (`sync`) storage, `&x` is a `&sync T` (read locks) and `&mut x` a \
         `&mut sync T` (write locks too).",
        "&Point r = &a",
        "language-reference/src/types/indirection.md#links",
        "",
    ),
    doc(
        "A | B",
        "A | B | A & B",
        "An enum set type: the variants of both enums (`|`) or of both sets (`&`), usually as an error type \
         (`!ParseErr | RangeErr`). A value of an enum converts to a set that contains it; `match` tells the \
         variants apart. `enum NumErr = ParseErr | RangeErr` declares a union enum, a new enum with the variants of \
         both.",
        "u32 parse([]char s) !ParseErr | RangeErr { .. }\nenum NumErr = ParseErr | RangeErr",
        "language-reference/src/items/enums.md#enum-sets",
        "since 0.0.9 (preview)",
    ),
    doc(
        "&mut",
        "&mut T | &mut e",
        "A link with read and write access; any number of `&mut` links may point to the same place. `&mut e` links \
         to a mutable place.",
        "&mut Point w = &mut a\nw.x = 10",
        "language-reference/src/types/indirection.md#links",
        "",
    ),
    doc(
        "#",
        "#T",
        "A raw pointer: an address without any guarantee, for C interop and low-level code. Created from links in \
         safe code (`&a as #Point`), dereferenced only in `unsafe`.",
        "#Point p = &a as #Point",
        "language-reference/src/types/indirection.md#raw-pointers",
        "",
    ),
    doc(
        "#mut",
        "#mut T",
        "A raw pointer through which the target may be written (in `unsafe` code).",
        "pub #mut u8 malloc(usize size)",
        "language-reference/src/types/indirection.md#raw-pointers",
        "",
    ),
    doc(
        "#own",
        "#own T",
        "An owning raw pointer: responsible for memory the compiler does not check (from `malloc`, say). It is \
         linear, so it must be consumed once: passed on, stored, freed or given up with `ignore(p)`.",
        "#own u8 buf = unsafe malloc(64) as #own u8\nfree(buf)",
        "language-reference/src/types/indirection.md#owning-raw-pointers",
        "since 0.0.7",
    ),
    doc(
        "[]",
        "[]T | []mut T",
        "A slice: a link to a sequence of elements (of an array or growable array), read-only or mutable. Made by \
         indexing with a range: `a[..]`, `v[1..]`.",
        "u32 sum([]u32 values) { .. }",
        "language-reference/src/types/arrays.md#slices",
        "",
    ),
    doc(
        "[",
        "[T] | [T; N] | [a, b]",
        "In a type, `[T]` is a growable array (owns its heap buffer) and `[T; N]` an array of `N` elements stored \
         inline. In an expression, a list literal `[a, b]` or `[e; n]` (`new [..]` makes it growable).",
        "mut v := new [u32]\n[u8; 4] magic = [0x7f, 0x45, 0x4c, 0x46]",
        "language-reference/src/types/arrays.md",
        "",
    ),
    doc(
        "[index",
        "e[i] | e[a..b] | Name[T]",
        "Indexes an array, slice or growable array (bounds-checked unless the compiler proves the index in range); \
         with a range it takes a slice. After a generic name it gives type arguments.",
        "first := a[0]\ntail := v[1..]",
        "language-reference/src/expr/operators.md#postfix-operators",
        "",
    ),
    // operators
    doc(
        "?.",
        "e?.m",
        "Optional chaining: if the optional `e` is `none`, or `e` is a call that fails, the rest of the postfix chain \
         (fields, method calls, indexing and their arguments) is skipped and the result is `none`; otherwise it goes \
         on with the payload. The reason of the error is lost (`catch e` gives it). Results flatten (a `?U` member \
         gives `?U`); a chain without a value is a statement.",
        "len := user?.address?.city.len else 0",
        "language-reference/src/expr/operators.md#optional-chaining",
        "since 0.0.9",
    ),
    doc(
        "?->",
        "e?->f(..)",
        "Optional chaining of a move call: if the optional `e` is `none`, or `e` is a call that fails, the call of \
         `f` is skipped and the result is `none`; otherwise the payload is moved out of `e`, which becomes `none`, \
         into `f`.",
        "name := entry?->into_name() else \"\".copy()",
        "language-reference/src/expr/operators.md#optional-chaining",
        "since 0.0.9",
    ),
    doc(
        "?!",
        "e?!",
        "Unwraps an optional: its payload, or a panic naming the location if it is `none`. Moving out of it leaves \
         `none` behind.",
        "u32 w = b?!",
        "language-reference/src/types/optionals.md#inspecting-optionals",
        "since 0.0.2",
    ),
    doc(
        "!!",
        "call!!",
        "Calls a fallible function (or unwraps a stored `Result`) and panics if it fails (the message names the error \
         and the location). For errors that would be bugs, and in `main`.",
        "c := load_config(\"app.conf\")!!",
        "language-reference/src/errors.md#aborting-on-errors",
        "",
    ),
    doc(
        "!",
        "call!",
        "Forwards the error of a failed call or a stored `Result`: the function fails with the same error (its own \
         error type must contain it, or convert it by an `@implicit` constructor; a function returning a \
         `FromError` type returns `R::from_error(e)` instead); on success it gives the value.",
        "[char] text = read_file(path)!",
        "language-reference/src/errors.md#forwarding-errors",
        "",
    ),
    doc(
        "!E",
        "R f(..) !E",
        "The error clause: the function is fallible and may fail with an error of type `E`, usually an enum or an \
         enum set (`!A | B`); `R f() !E` is `Result[R, E] f()`. Every call must handle the error with `catch`, `!` \
         or `!!`, or store the result.",
        "u32 div(u32 a, u32 b) !MathErr { .. }",
        "language-reference/src/items/functions.md#error-clause",
        "",
    ),
    doc(
        "!in",
        "x !in c",
        "Whether `c` does not hold `x`: `!(x in c)`.",
        "if c !in seen { .. }",
        "language-reference/src/expr/operators.md#membership",
        "since 0.0.7",
    ),
    doc(
        "->",
        "e->f(args)",
        "A move call: calls the associated function `f` of the type of `e` that takes `Self` by value, moving `e` \
         into it (`S::f(e, args)`). The form for consuming functions: `p->join()`, `f->close()`.",
        "i64 v = worker->join()",
        "language-reference/src/expr/calls.md#move-calls",
        "since 0.0.6",
    ),
    doc(
        ":=",
        "[mut|sync] x := e",
        "Declares a variable with the type of `e` (untyped literals take their default type: `n := 7` is an \
         `i32`); also unpacks: `a, b := pair`.",
        "p := Point(1, 2)\nmut i := 0usize",
        "language-reference/src/expr/blocks.md#variable-declarations",
        "",
    ),
    doc(
        "..",
        "a..b | a..=b",
        "A range of integers or chars: `a..b` excludes `b`, `a..=b` includes it. Used in `for`, as an index (a \
         slice, bounds optional) and in patterns.",
        "for i in 0..n { .. }",
        "language-reference/src/expr/operators.md#ranges",
        "",
    ),
    doc(
        "+%",
        "a +% b | a -% b | a *% b",
        "Wrapping arithmetic: the result modulo 2^width, never a panic.",
        "255u8 +% 1        // 0",
        "language-reference/src/expr/operators.md#wrapping-and-saturating-arithmetic",
        "since 0.0.8",
    ),
    doc(
        "+|",
        "a +| b | a -| b",
        "Saturating arithmetic: the result clamped to the range of the type, never a panic.",
        "127i8 +| 1        // 127",
        "language-reference/src/expr/operators.md#wrapping-and-saturating-arithmetic",
        "since 0.0.8",
    ),
    doc(
        "=>",
        "(a, b) => e | pattern => e",
        "Separates the parameters of a lambda from its body, and the pattern of a `match` arm from its expression.",
        "sort(&mut items, (a, b) => a.key < b.key)",
        "language-reference/src/expr/lambdas.md",
        "",
    ),
    // primitive types
    doc(
        "u8",
        "u8",
        "A whole number from 0 to 255: 8 bits, 1 byte.",
        "",
        "language-reference/src/types/primitive.md",
        "",
    ),
    doc(
        "u16",
        "u16",
        "A whole number from 0 to 65535: 16 bits, 2 bytes.",
        "",
        "language-reference/src/types/primitive.md",
        "",
    ),
    doc(
        "u32",
        "u32",
        "A whole number from 0 to 4294967295: 32 bits, 4 bytes.",
        "",
        "language-reference/src/types/primitive.md",
        "",
    ),
    doc(
        "u64",
        "u64",
        "A whole number from 0 to 18446744073709551615: 64 bits, 8 bytes.",
        "",
        "language-reference/src/types/primitive.md",
        "",
    ),
    doc(
        "i8",
        "i8",
        "A whole number with a sign, from -128 to 127: 8 bits, 1 byte.",
        "",
        "language-reference/src/types/primitive.md",
        "",
    ),
    doc(
        "i16",
        "i16",
        "A whole number with a sign, from -32768 to 32767: 16 bits, 2 bytes.",
        "",
        "language-reference/src/types/primitive.md",
        "",
    ),
    doc(
        "i32",
        "i32",
        "A whole number with a sign, from -2147483648 to 2147483647: 32 bits, 4 bytes. The type of an integer \
         literal where the context asks for no other.",
        "",
        "language-reference/src/types/primitive.md",
        "",
    ),
    doc(
        "i64",
        "i64",
        "A whole number with a sign, from -9223372036854775808 to 9223372036854775807: 64 bits, 8 bytes.",
        "",
        "language-reference/src/types/primitive.md",
        "",
    ),
    doc(
        "usize",
        "usize",
        "A whole number from 0, as large as an address: 8 bytes. The type of lengths and indexes.",
        "",
        "language-reference/src/types/primitive.md",
        "",
    ),
    doc(
        "isize",
        "isize",
        "A whole number with a sign, as large as an address: 8 bytes.",
        "",
        "language-reference/src/types/primitive.md",
        "",
    ),
    doc(
        "f32",
        "f32",
        "A floating point number (IEEE 754) with about 7 decimal digits: 4 bytes.",
        "",
        "language-reference/src/types/primitive.md",
        "",
    ),
    doc(
        "f64",
        "f64",
        "A floating point number (IEEE 754) with about 16 decimal digits: 8 bytes. The type of a floating point \
         literal where the context asks for no other.",
        "",
        "language-reference/src/types/primitive.md",
        "",
    ),
    doc(
        "u1",
        "u1",
        "A truth value, `true` or `false`: 1 byte. The type of comparisons and conditions. It is not a number, but \
         `ready as u8` is 0 or 1.",
        "",
        "language-reference/src/types/primitive.md",
        "",
    ),
    doc(
        "char",
        "char",
        "One byte of text: 1 byte. A character outside of ASCII takes several of them. `c as u8` and `65u8 as char` \
         convert between a byte and its number.",
        "",
        "language-reference/src/types/primitive.md",
        "",
    ),
    doc(
        "u0",
        "u0",
        "No value: the result of functions that return nothing. Variables, parameters, fields and array elements \
         cannot have this type.",
        "",
        "language-reference/src/types/primitive.md",
        "",
    ),
    doc(
        "never",
        "never",
        "The type of expressions that never end with a value: a function with this result ends the program or runs \
         forever. A call of it can stand where any value is needed.",
        "never fail(u8 code) { rt::exit(code) }",
        "language-reference/src/types/primitive.md#functions-that-never-return",
        "",
    ),
    // the roots of module paths
    doc(
        "std",
        "use std.m",
        "The standard library: input and output, files, collections, text, threads and more. Every module is \
         imported with `use`, only the prelude is always there.",
        "use std.io",
        "stdlib-reference/src/introduction.md",
        "",
    ),
    doc(
        "sal",
        "use sal.m",
        "The system abstraction layer: what the standard library needs from the operating system. Programs for other \
         systems replace it.",
        "use sal.heap",
        "language-reference/src/stdlib/index.md",
        "",
    ),
    doc(
        "rt",
        "use rt.m",
        "The parts of the language runtime that are written in oof.",
        "",
        "language-reference/src/stdlib/index.md#the-runtime-in-oof",
        "",
    ),
    doc(
        "dep",
        "use dep.name",
        "The dependencies of the program: `dep.name` is the library that `poof.toml` calls `name`.",
        "use dep.json",
        "language-reference/src/items/modules.md#dependencies",
        "",
    ),
    doc(
        "src",
        "use src.m",
        "The program itself: `src.m` is the module of the file `m.oof` in its source directory.",
        "use src.parser",
        "language-reference/src/items/modules.md#module-paths",
        "",
    ),
    doc(
        "cix",
        "use cix.m",
        "The compiler intrinsics: operations that the compiler translates directly, such as counting bits or copying \
         memory. They need no operating system.",
        "use cix.bits",
        "language-reference/src/stdlib/cix.md",
        "",
    ),
];

/// The reference sections and examples of the attributes, one for each of `datastructures::attributes::ATTRIBUTES`.
pub const ATTRIBUTE_DOCS: &[AttrDoc] = &[
    attr("copy", "@copy struct Point(i32 x, i32 y)", "language-reference/src/items/structs.md", "since 0.0.7"),
    attr(
        "affine",
        "@affine struct Ticket(u32 id)",
        "language-reference/src/ownership/copy-move.md#copy",
        "preview",
    ),
    attr(
        "linear",
        "@linear struct File(i32 fd)\n@linear(R) struct BufReader[R: Read](R inner, [u8] buf)",
        "language-reference/src/items/structs.md#linear-structs",
        "since 0.0.7; `@linear(R)` since 0.0.9",
    ),
    attr(
        "impl",
        "@impl(Clone, Fmt, Eq)\nstruct Point(i32 x, i32 y)",
        "language-reference/src/items/structs.md#impl",
        "since 0.0.7",
    ),
    attr(
        "implements",
        "@implements(Parser)\nCode derive_parser(&Struct s) { .. }",
        "language-reference/src/items/annotations.md#generators",
        "preview (0.0.18): generators run at compile time",
    ),
    attr(
        "implicit",
        "@implicit pub u0 drop(Self self) { .. }            // at every scope end\n\
         @implicit(on_error) u0 drop(Self self) { .. }      // only at error exits\n\
         @implicit(on_error) pub u0 abort(Self self) { .. } // or another consuming method\n\
         @implicit pub Self init(f64 degrees) { .. }        // Celsius c = 21.5",
        "language-reference/src/ownership/lifecycle.md#destructors",
        "since 0.0.5; `@implicit(on_error)` since 0.0.9; on constructors since 0.0.14",
    ),
    attr(
        "implicit_discardable",
        "@implicit_discardable\npub u32 resize(&mut Image img, u32 width) { .. }",
        "language-reference/src/items/functions.md#discarding-results",
        "",
    ),
    attr("explicit", "@explicit ext u64 as Meters", "language-reference/src/items/ext.md#conversions", ""),
    attr("entry_hook", "", "language-reference/src/stdlib/index.md#entry-hooks", "since 0.0.8"),
    attr(
        "export",
        "@export(\"oofrt_text_len\")\npub unsafe usize len(#mut u8 text) { .. }",
        "language-reference/src/stdlib/index.md#the-runtime-in-oof",
        "preview since 0.0.21",
    ),
    attr(
        "noescape",
        "extern \"C\" {\n    @noescape usize strlen(#char s)\n}",
        "language-reference/src/items/extern.md#noescape",
        "since 0.0.8",
    ),
    attr(
        "stack_size",
        "extern \"C\" {\n    @stack_size(256_000) i32 sqlite3_step(#mut u8 stmt)\n}",
        "language-reference/src/items/extern.md#stack_size",
        "",
    ),
    attr("readonly", "", "language-reference/src/unsafe.md#raw-pointers", ""),
    attr("tls", "@tls\nmut u64 request_count = 0", "language-reference/src/items/globals.md#tls", ""),
    attr(
        "const",
        "@const\nu64 TABLE_SIZE = next_prime(1000)",
        "language-reference/src/items/globals.md#compile-time-evaluation",
        "since 0.0.17",
    ),
    attr("intrinsic", "", "language-reference/src/stdlib/cix.md#declarations", "since 0.0.8"),
    attr(
        "static",
        "@static(memory)\nu0 sum([]u32 values, &mut u64 total) { .. }",
        "language-reference/src/hbc/static-mode.md",
        "",
    ),
    attr(
        "strict",
        "@strict(bounds)\nu32 at([]u32 xs, usize i) {\n    assume i < xs.len\n    xs[i]\n}",
        "language-reference/src/hbc/static-mode.md#strict-mode",
        "since 0.0.6",
    ),
    attr(
        "nowait",
        "@nowait @nopanic @noalloc\nu32 mix(u32 h, u32 x) { (h ^ x) *% 16777619 }",
        "language-reference/src/items/capabilities.md",
        "since 0.0.13 (preview)",
    ),
    attr(
        "nopanic",
        "@nowait @nopanic @noalloc\nu32 mix(u32 h, u32 x) { (h ^ x) *% 16777619 }",
        "language-reference/src/items/capabilities.md",
        "since 0.0.13 (preview)",
    ),
    attr(
        "noalloc",
        "@nowait @nopanic @noalloc\nu32 mix(u32 h, u32 x) { (h ^ x) *% 16777619 }",
        "language-reference/src/items/capabilities.md",
        "since 0.0.13 (preview)",
    ),
    attr(
        "pure",
        "@pure\nu1 is_sorted([]u32 xs) { .. }\nu32 smallest([]u32 xs: is_sorted(xs) && xs.len > 0) { xs[0] }",
        "language-reference/src/items/capabilities.md#pure-functions-pure",
        "since 0.2.1 (preview)",
    ),
    attr(
        "halts",
        "@halts\nu32 sum(u32 n) {\n    mut s := 0 as u32\n    for i in 0..n { s +%= i }\n    s\n}\n\n\
         @halts(input)  // halts once its inputs arrive\nusize read_header(&mut Reader r, []mut u8 buf) { r.read(buf[..8]) }",
        "language-reference/src/items/capabilities.md#termination-halts-and-diverges",
        "since 0.2.8 (preview)",
    ),
    attr(
        "diverges",
        "@diverges\nu32 collatz_steps(u64 start) { .. }",
        "language-reference/src/items/capabilities.md#termination-halts-and-diverges",
        "since 0.2.8 (preview)",
    ),
    attr(
        "test",
        "@test\nu0 parses_numbers() { .. }\n@test(sample = 1000, seed = 1)\nu0 fib_grows(usize n: n <= 92) { .. }\n\
         @test(sut = stack::Stack)\nu0 counts_pushes() { .. }",
        "language-reference/src/items/functions.md#test-functions",
        "since 0.0.12 (preview); parameters, modes and `sut` since 0.2.7 (preview)",
    ),
    attr(
        "allow",
        "@allow(unused_variable)\nu0 f() { .. }",
        "compiler-reference/src/warnings.md",
        "since 0.0.12 (preview)",
    ),
];

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::*;
    use crate::datastructures::attributes::ATTRIBUTES;
    use crate::passes::lexer::{CONTEXTUAL_KEYWORDS, KEYWORDS};

    /// Every keyword and contextual keyword of the lexer has an entry (`own` as part of `#own`), so that a new
    /// keyword cannot be forgotten.
    #[test]
    fn every_keyword_has_an_entry() {
        let missing: Vec<&str> = KEYWORDS
            .iter()
            .map(|(word, _)| *word)
            .chain(CONTEXTUAL_KEYWORDS.iter().map(|w| if *w == "own" { "#own" } else { w }))
            .filter(|word| syntax_doc(word).is_none())
            .collect();
        assert!(missing.is_empty(), "keywords without a hover entry: {missing:?}");
    }

    /// Every attribute of the compiler's table has an entry, and every entry is an attribute of the table.
    #[test]
    fn every_attribute_has_an_entry() {
        let missing: Vec<&str> = ATTRIBUTES.iter().map(|a| a.name).filter(|n| attr_doc(n).is_none()).collect();
        assert!(missing.is_empty(), "attributes without a hover entry: {missing:?}");
        let unknown: Vec<&str> =
            ATTRIBUTE_DOCS.iter().map(|d| d.name).filter(|n| ATTRIBUTES.iter().all(|a| a.name != *n)).collect();
        assert!(unknown.is_empty(), "hover entries of attributes that do not exist: {unknown:?}");
    }

    #[test]
    fn keys_are_unique() {
        for (i, d) in SYNTAX.iter().enumerate() {
            assert!(SYNTAX[..i].iter().all(|e| e.key != d.key), "`{}` twice", d.key);
        }
        for (i, d) in ATTRIBUTE_DOCS.iter().enumerate() {
            assert!(ATTRIBUTE_DOCS[..i].iter().all(|e| e.name != d.name), "`@{}` twice", d.name);
        }
    }

    /// Every reference section exists: the file below `docs/`, and the heading the anchor names (with the ids mdBook
    /// gives headings: lower case, spaces as `-`, other punctuation dropped).
    #[test]
    fn every_reference_section_exists() {
        let docs = Path::new(env!("CARGO_MANIFEST_DIR")).join("../docs");
        let books = SYNTAX.iter().map(|d| d.book).chain(ATTRIBUTE_DOCS.iter().map(|d| d.book));
        for book in books {
            let (file, anchor) = book.split_once('#').unwrap_or((book, ""));
            let text = std::fs::read_to_string(docs.join(file)).unwrap_or_else(|e| panic!("{book}: {e}"));
            if anchor.is_empty() {
                continue;
            }
            let ids: Vec<String> = text.lines().filter_map(|l| l.strip_prefix('#')).map(heading_id).collect();
            assert!(ids.iter().any(|id| id == anchor), "{book}: no such heading (ids: {ids:?})");
        }
    }

    /// The id mdBook gives the heading `text` (the rest of the line after its first `#`): the one written in the
    /// heading (`## Text {#id}`), or one made of its words.
    fn heading_id(text: &str) -> String {
        let text = text.trim_start_matches('#').trim();
        if let Some((_, id)) = text.strip_suffix('}').and_then(|t| t.rsplit_once("{#")) {
            return id.to_string();
        }
        text.chars()
            .filter_map(|c| match c {
                c if c.is_alphanumeric() || c == '_' || c == '-' => Some(c.to_ascii_lowercase()),
                c if c.is_whitespace() => Some('-'),
                _ => None,
            })
            .collect()
    }
}
