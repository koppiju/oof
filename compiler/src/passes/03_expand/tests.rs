//! Expansion of library annotations (D239): generators run at compile time, their code joins the program.

use std::path::PathBuf;

use crate::datastructures::dependencies::Dependencies;
use crate::datastructures::library::{LibraryFns, PreludeModules};
use crate::driver::{FrontEnd, front_end};
use crate::passes::resolver::Overlay;
use crate::utils::diag::{Diag, Severity};

/// A library module `describe` with the trait `Describe`, its generator, a private helper the generated code calls
/// and a helper attribute.
const LIBRARY: &str = r#"use std.meta::{ Code, Struct }
use std.io
use std.meta
pub trait Describe { [char] describe(&Self x) }
/// private: the generated code reaches it because its names resolve in this module
[char] join([]char a, []char b) { f"{a} {b}" }
@implements(Describe)
Code derive_describe(&Struct s) {
    mut Code parts = Code::empty()
    for f in &s.fields {
        a := f.attr[label] else { return meta::error(f.span, "every field needs `@label(..)`") }
        parts = code {
            $parts
            if true {
                v := x.$(f.name.copy())
                title := $(meta::text(&a.text))
                out = join(&out, f"{title}={v}")
            }
        }
    }
    code {
        impl Describe for $(s.ty.copy()) {
            [char] describe(&Self x) {
                mut [char] out = $(meta::text(&s.name))
                $parts
                out
            }
        }
    }
}
pub attr(field) for Describe label([char] text)
"#;

/// The front end of the program `main` (the module `src.main`) with the library module `describe` next to it.
fn front(main: &str, library: &str) -> FrontEnd {
    let dir = PathBuf::from("/oof-expand-tests");
    let mut sources = Overlay::default();
    sources.set(dir.join("main.oof"), main.to_string());
    sources.set(dir.join("describe.oof"), library.to_string());
    front_end(&dir.join("main.oof"), &Dependencies::default(), &sources, LibraryFns::Reached, PreludeModules::Used)
}

/// The errors of `f`.
fn errors(f: &FrontEnd) -> Vec<&Diag> {
    f.diags.iter().filter(|d| d.severity == Severity::Error).collect()
}

/// The text of the source of the module of `d` at its primary location.
fn located<'f>(f: &'f FrontEnd, d: &Diag) -> &'f str {
    &f.program.module(d.module).source[d.span.lo..d.span.hi]
}

const POINT: &str = r#"use .describe::{ Describe }
@impl(Describe)
struct Point(@label("x axis") i64 x, @label(text = "y axis") i64 y)
u8 main() {
    p := Point(3, 4)
    s := Point::describe(&p)
    0
}
"#;

#[test]
fn generated_impls_join_the_program() {
    let f = front(POINT, LIBRARY);
    assert!(errors(&f).is_empty(), "{:#?}", f.diags);
    let x = &f.program.expansions;
    assert_eq!(x.list.len(), 1);
    let e = &x.list[0];
    assert_eq!((e.trait_name.as_str(), e.type_name.as_str(), e.generator.as_str()), ("Describe", "Point", "derive_describe"));
    let main = f.program.module_named("src.main").unwrap();
    let source = &f.program.module(main).source;
    let generated = &source[e.region.lo..e.region.hi];
    assert!(generated.contains("impl Describe for Point"), "{generated}");
    assert!(generated.contains("title := \"x axis\""), "{generated}");
    // the user's type resolves in the user's module, the rest in the generator's (the private `join`)
    let point = e.region.lo + generated.find("Point").unwrap();
    assert_eq!(x.scope_at(main, crate::datastructures::span::Span::new(point, point + 5)), main);
    let join = e.region.lo + generated.find("join").unwrap();
    let library = f.program.module_named("src.describe").unwrap();
    assert_eq!(x.scope_at(main, crate::datastructures::span::Span::new(join, join + 4)), library);
}

/// A library module whose generator lists the fields of a struct or of all variants of an enum: what the description
/// says about each, in brackets.
const LISTING: &str = r#"use std.meta::{ Code, Field, Item }
use std.meta
pub trait Listing { [char] listing() }
pub attr(field) for Listing label([char] text)
[char] list(&[Field] fields) {
    mut [char] out = new [char]
    for &f in fields {
        a := f.attr[label] else label("-")
        [char] value = if some(d) = &f.default { f"={d}" } else { "".copy() }
        out.append(f"[{f.name} {f.ty}{value} {a.text}{f.doc}]")
    }
    out
}
@implements(Listing)
Code derive_listing(&Item item) {
    mut [char] all = new [char]
    ty := match item {
        Item::StructItem(s) => {
            all.append(s.doc)
            all.append(list(&s.fields))
            s.ty.copy()
        },
        Item::EnumItem(e) => {
            all.append(e.doc)
            for v in &e.variants {
                all.append(v.doc)
                all.append(list(&v.fields))
            }
            e.ty.copy()
        },
    }
    code {
        impl Listing for $ty {
            [char] listing() { $(meta::text(&all)).copy() }
        }
    }
}
"#;

/// Asserts that the generated code for `declaration`, declared `@impl(Listing)`, contains `expected`.
#[track_caller]
fn listed(declaration: &str, expected: &str) {
    listed_by(LISTING, declaration, expected);
}

/// [`listed`] with the library module `library`.
#[track_caller]
fn listed_by(library: &str, declaration: &str, expected: &str) {
    let f = front(&format!("use .describe::{{ Listing }}\n@impl(Listing)\n{declaration}\nu8 main() {{ 0 }}\n"), library);
    assert!(errors(&f).is_empty(), "{:#?}", f.diags);
    let e = &f.program.expansions.list[0];
    let generated = &f.program.module(e.module).source[e.region.lo..e.region.hi];
    assert!(generated.contains(expected), "{generated}");
}

#[test]
fn values_of_variants_are_described_with_their_attributes() {
    listed("pub enum Cmd(Add(@label(\"file\") [char] path, u1 x), Drop(@label(text = \"n\") u32))", "[path [char] file][x u1 -][_0 u32 n]");
}

#[test]
fn doc_comments_and_default_values_are_described() {
    listed("/// Two\n/// \"lines\".\npub struct P(\n    /// How many.\n    @label(\"n\") u32 n = 1 + 2,\n    u32 m,\n)", "Two\\n\\\"lines\\\".[n u32=1 + 2 nHow many.][m u32 -]");
    listed("/// Two states.\npub enum E(\n    /// On.\n    A(\n        /// Why.\n        [char]),\n    B(u1 b = true),\n)", "Two states.On.[_0 [char] -Why.][b u1=true -]");
}

#[test]
fn generators_read_the_constants_of_their_module() {
    let library = LISTING.replace(
        "@implements(Listing)",
        "struct Limits(u32 low, u32 high)\n[]char INTRO = \"fields:\"\n[]char ALIAS = INTRO\n\
         [[]char; 2] WORDS = [\"one\", \"two\"]\nLimits LIMITS = Limits(1, LAST)\nu32 LAST = 9\n@implements(Listing)",
    );
    let library = library.replace(
        "    mut [char] all = new [char]\n    ty",
        "    mut [char] all = f\"{ALIAS}{WORDS[1]}{LIMITS.high}\"\n    ty",
    );
    assert!(library.contains("WORDS[1]"));
    listed_by(&library, "pub struct P(u32 n)", "fields:two9[n u32 -]");
}

#[test]
fn programs_without_requests_are_not_expanded() {
    let f = front("use .describe::{ Describe }\nu8 main() { 0 }\n", LIBRARY);
    assert!(errors(&f).is_empty(), "{:#?}", f.diags);
    assert!(f.program.expansions.is_empty());
}

#[test]
fn generators_report_errors_at_the_users_code() {
    let main = "use .describe::{ Describe }\n@impl(Describe)\nstruct Point(@label(\"x\") i64 x, i64 y)\nu8 main() { 0 }\n";
    let f = front(main, LIBRARY);
    let e = errors(&f);
    assert_eq!(e.len(), 1, "{e:#?}");
    assert_eq!(e[0].msg, "every field needs `@label(..)`");
    assert_eq!(located(&f, e[0]), "y");
    assert_eq!(e[0].labels[0].msg, "`derive_describe` reports this for `@impl(Describe)`");
}

#[test]
fn uses_of_a_trait_that_was_not_generated_are_no_errors() {
    let main = "use .describe::{ Describe }\nuse std.io\n@impl(Describe)\nstruct Point(i64 x)\n\
                @impl(Describe)\nstruct Pair[A: Fmt, B](A a, B b)\n\
                [char] text[T: Describe](&T x) { T::describe(x) }\n\
                u8 main() {\n    io::println(Point::describe(&Point(1)))\n    io::println(text(&Point(2)))\n    \
                io::println(text(&Pair(1, 2)))\n    0\n}\n";
    let f = front(main, LIBRARY);
    let messages = |f: &FrontEnd| errors(f).iter().map(|d| d.msg.clone()).collect::<Vec<_>>();
    assert_eq!(messages(&f), ["every field needs `@label(..)`"; 2]);
    // an error in the library, found while the generator is compiled
    let f = front(main, &LIBRARY.replace("mut Code parts = Code::empty()", "mut Code parts = nothing"));
    let found = messages(&f);
    assert_eq!(found.len(), 1, "{:#?}", f.diags);
    assert!(found[0].contains("nothing"), "{found:?}");
    // the error of the user in the rest of the program stays
    let f = front(&main.replace("    0\n", "    \"text\"\n"), LIBRARY);
    assert_eq!(errors(&f).len(), 3, "{:#?}", f.diags);
}

#[test]
fn errors_in_generated_code_are_shown_at_the_request() {
    let library = LIBRARY.replace("out = join(&out, f\"{title}={v}\")", "out = join(&out, v)");
    let f = front(POINT, &library);
    let e = errors(&f);
    assert!(!e.is_empty());
    assert_eq!(located(&f, e[0]), "Describe");
    assert!(e[0].notes[0].starts_with("in the code `derive_describe` generated for `@impl(Describe)` on `Point`:"));
    assert!(e[0].notes[0].contains("out = join(&out, v)"), "{:?}", e[0].notes);
}

/// The first error of the program `POINT` with the generator's body replaced by `body`.
fn failure(body: &str) -> Diag {
    let start = LIBRARY.find("    mut Code parts").unwrap();
    let end = LIBRARY.find("pub attr").unwrap();
    let library = format!("{}{body}\n}}\n{}", &LIBRARY[..start], &LIBRARY[end..]);
    let f = front(POINT, &library);
    let e = errors(&f)[0].clone();
    assert_eq!(located(&f, &e), "Describe");
    assert_eq!(e.msg, "the generator `derive_describe` of `Describe` failed for `Point`");
    e
}

#[test]
fn generators_that_fail_are_reported_with_why() {
    let panicked = failure("    n := s.fields[7].index\n    meta::int(n as i64)");
    assert!(panicked.notes.iter().any(|n| n.starts_with("the generator panicked:")), "{:?}", panicked.notes);
    let endless = failure("    mut u64 n = 0\n    while true { n += 1 }\n    Code::empty()");
    assert!(endless.notes.iter().any(|n| n.contains("steps")), "{:?}", endless.notes);
    let printing = failure("    io::println(\"hello\")\n    Code::empty()").notes.join("\n");
    assert!(printing.contains("generators have no input and output"), "{printing}");
}

/// A library module whose generator splices the text of the attribute `@via(..)` into `HOLE`, next to private items.
const SPLICING: &str = r#"use std.meta::{ Code, Struct }
use std.meta
@copy pub struct Cents(i64 value, pub i64 shown)
impl Cents {
    pub Self zero() { Self(0, 0) }
    Self raw(i64 value) { Self(value, 0) }
    pub i64 .get() { this.value }
    i64 .hidden() { this.value }
    @implicit Self init(u32 n) { Self(n as i64, 9) }
    pub Self .same() { *this }
    i64 SECRET = 77
}
pub i64 taken(Cents c) { c.value }
@copy struct Secret(pub i64 value)
pub i64 open() { 1 }
i64 closed() { 2 }
i64 HIDDEN = 78
pub trait Help { i64 help() }
pub attr(struct) for Help via([char] text)
@implements(Help)
Code derive_help(&Struct s) {
    a := s.attr[via] else { return meta::error(s.span, "write `@via(..)`") }
    code { impl Help for $(s.ty.copy()) { i64 help() {
        mut c := Cents::raw(4)
        c.value += c.hidden() + Secret(closed()).value
        HOLE
    } } }
}
"#;

/// The front end of a program with a type that is described with `@via("text")`, for a generator with `hole`.
fn spliced(hole: &str, text: &str) -> FrontEnd {
    let main = format!(
        "use .describe::{{ Help, Cents }}\nuse .describe\n@impl(Help)\n@via(\"{text}\")\nstruct Own(i64 own)\n\
         impl Own {{ Self make() {{ Self(1) }} }}\ni64 local() {{ 3 }}\nu8 main() {{ 0 }}\n"
    );
    front(&main, &SPLICING.replace("HOLE", hole))
}

const SOURCE: &str = "$(meta::source(&a.text))";

#[test]
fn spliced_code_sees_what_the_user_sees() {
    for text in ["Cents::zero().get()", "Cents::zero().shown", "describe::open() + local()", "Own(1).own", "Own::make().own"] {
        let f = spliced(SOURCE, text);
        assert!(errors(&f).is_empty(), "{text}: {:#?}", f.diags);
    }
    for (text, message) in [
        ("Cents(-1, 0).get()", "the field-wise constructor of `Cents` is private to its module"),
        ("Cents::raw(-1).get()", "function `Cents::raw` is private"),
        ("Cents::zero().value", "field `value` of `Cents` is private"),
        ("Cents::zero().hidden()", "function `hidden` is private"),
        ("{ mut d := Cents::zero(); d.value = -1; d.get() }", "field `value` of `Cents` is private"),
        ("{ value, .. := Cents::zero(); value }", "`Cents` cannot be unpacked here: its field `value` is private"),
        ("describe::closed()", "cannot find"),
        ("closed()", "cannot find"),
        ("describe::Secret(1).value", "cannot find"),
        // the end of the marked part cannot be written in the text
        ("0 \\x02 + closed()", "cannot find"),
        ("describe::Cents::SECRET", "constant `describe::Cents::SECRET` is private"),
    ] {
        let f = spliced(SOURCE, text);
        assert!(errors(&f).first().is_some_and(|d| d.msg.contains(message)), "{text}: {:#?}", f.diags);
    }
}

#[test]
fn names_see_what_their_author_sees_in_code_from_both() {
    // the user names a type or function, the template adds the rest
    let accepted = spliced("$(meta::source(&a.text))::raw(1).get()", "Cents");
    assert!(errors(&accepted).is_empty(), "{:#?}", accepted.diags);
    for (hole, text, message) in [
        ("$(meta::source(&a.text))(1, 2).get()", "Cents", "the field-wise constructor of `Cents` is private"),
        ("$(meta::source(&a.text))(1).value", "Secret", "cannot find"),
        ("Cents::$(meta::source(&a.text))(1).get()", "raw", "function `Cents::raw` is private"),
        ("c.$(meta::source(&a.text))", "value", "field `value` of `Cents` is private"),
        ("c.$(meta::source(&a.text))()", "hidden", "function `hidden` is private"),
    ] {
        let f = spliced(hole, text);
        assert!(errors(&f).first().is_some_and(|d| d.msg.contains(message)), "{hole}: {:#?}", f.diags);
    }
}

#[test]
fn constant_patterns_see_what_their_author_sees() {
    // private constants of the generator's module are patterns in its template only
    let own = "match c.value { HIDDEN | Cents::SECRET => 1, _ => 2 }";
    let f = spliced(own, "x");
    assert!(errors(&f).is_empty(), "{:#?}", f.diags);
    for (pattern, message) in [
        ("describe::Cents::SECRET", "constant `describe::Cents::SECRET` is private"),
        ("Cents::SECRET", "constant `Cents::SECRET` is private"),
        ("0..Cents::SECRET", "constant `Cents::SECRET` is private"),
        ("describe::HIDDEN", "'HIDDEN' is private to module"),
    ] {
        let f = spliced(SOURCE, &format!("match 77i64 {{ {pattern} => 1, _ => 2 }}"));
        assert!(errors(&f).first().is_some_and(|d| d.msg.contains(message)), "{pattern}: {:#?}", f.diags);
    }
    // the name alone is a new variable of the user
    let f = spliced(SOURCE, "match 77i64 { HIDDEN => HIDDEN }");
    assert!(errors(&f).is_empty(), "{:#?}", f.diags);
}

#[test]
fn generated_names_are_only_names() {
    // a name that the generator makes is looked up like its template
    let f = spliced("$(meta::ident(\"closed\"))()", "x");
    assert!(errors(&f).is_empty(), "{:#?}", f.diags);
    let f = spliced("Cents($(meta::ident(\"c, c.value\"))).get()", "x");
    assert_eq!(errors(&f).len(), 1, "{:#?}", f.diags);
    for text in ["Cents(-1, 0)", "a b", "1a", "Cents::raw"] {
        let f = spliced("$(meta::ident(&a.text))", text);
        let e = errors(&f)[0];
        assert!(e.notes.iter().any(|n| n.contains(&format!("`{text}` is not a name"))), "{text}: {e:#?}");
    }
}

#[test]
fn expressions_with_a_part_of_the_user_have_no_privileges() {
    // a private implicit constructor, private fields to unpack
    for (hole, text) in [("taken(7u32)", "x"), ("Cents d = 7u32\nd.get()", "x"), ("value, _ := c.same()\nvalue", "x")] {
        let f = spliced(hole, text);
        assert!(errors(&f).is_empty(), "{hole}: {:#?}", f.diags);
    }
    let private = "its field `value` is private";
    for (hole, text, message) in [
        ("taken($(meta::source(&a.text)))", "7u32", "mismatched types"),
        ("taken($(meta::source(&a.text)) + 0)", "7u32", "mismatched types"),
        ("Cents d = { $(meta::source(&a.text)) }\nd.get()", "7u32", "mismatched types"),
        ("$(meta::source(&a.text)) + 0", "describe::taken(4u32)", "mismatched types"),
        ("value, _ := $(meta::source(&a.text)).same()\nvalue", "Cents::zero()", private),
        ("mut i64 n = 0\nfor (value, _) in [$(meta::source(&a.text))] { n += value }\nn", "Cents::zero()", private),
    ] {
        let f = spliced(hole, text);
        assert!(errors(&f).first().is_some_and(|d| d.msg.contains(message)), "{hole}: {:#?}", f.diags);
    }
}

#[test]
fn incomplete_code_of_the_user_is_an_error_at_its_text() {
    for (text, at, why) in [
        ("f(1, \\\"", "\\", "unterminated string literal"),
        ("1 /* a", "/", "unterminated block comment"),
        ("1; Cents u = -4", ";", "the expression ends before `;`"),
        ("1), closed(", ")", "the expression ends before `)`"),
    ] {
        let f = spliced(SOURCE, text);
        let e = errors(&f);
        assert_eq!(e.len(), 1, "{text}: {e:#?}");
        assert!(e[0].msg.ends_with(why) && e[0].msg.contains("is not one complete expression or type"), "{:#?}", e[0]);
        assert_eq!(located(&f, e[0]), at);
        assert!(e[0].notes.iter().any(|n| n.contains("`{ a; b }`")), "{:#?}", e[0]);
    }
    // the generator joins the text with a name of its own
    let f = spliced("opt_$(meta::source(&a.text))", "x");
    assert!(errors(&f)[0].notes.iter().any(|n| n.contains("`x` from your code runs into the code next to it")), "{:#?}", f.diags);
    // several statements in braces, and a comment without a line end
    for text in ["{ mut n := 1; n += 1; n }", "1 // one"] {
        let f = spliced(SOURCE, text);
        assert!(errors(&f).is_empty(), "{text}: {:#?}", f.diags);
    }
}

/// Asserts that the program `main` with [`LISTING`] is accepted.
#[track_caller]
fn accepted(main: &str) {
    let f = front(main, LISTING);
    assert!(errors(&f).is_empty(), "{:#?}", f.diags);
}

#[test]
fn pure_functions_read_globals_set_at_program_start() {
    let main = |modifier: &str, read: &str| {
        format!(
            "use .describe::{{ Listing }}\nuse std.random\n{modifier}u64 FACTOR = random::try_next() catch 7\n\
             struct Key(u64 k)\nu64 factor() {{ FACTOR }}\n\
             impl Eq for Key {{ u1 .eq(&Self other) {{ this.k * {read} == other.k }} }}\n\
             @impl(Listing)\nstruct P(u32 n)\nu8 main() {{ (Key(1) == Key(2)) as u8 }}\n"
        )
    };
    accepted(&main("", "FACTOR"));
    accepted(&main("", "factor()"));
    // a global that changes stays impure, also through a call
    for read in ["FACTOR", "factor()"] {
        let f = front(&main("@tls mut ", read), LISTING);
        assert!(errors(&f).iter().any(|d| d.msg.contains("`@pure`")), "{:#?}", f.diags);
    }
}

/// A library module `sums` whose template has the locals `out` and `total`, and calls the trait's own functions.
const SUMS: &str = r#"use std.meta::{ Code, Struct }
pub trait Twice { u32 .twice() }
impl Twice for u32 { u32 .twice() { *this * 2 } }
pub trait Sum { u32 start(); u32 .sum(u32 out) }
@implements(Sum)
Code derive_sum(&Struct s) {
    mut parts := Code::empty()
    for f in &s.fields {
        value := if some(d) = &f.default { d.copy() } else { f.name.copy() }
        parts = code {
            $parts
            total += $value
        }
    }
    code {
        impl Sum for $(s.ty.copy()) {
            u32 start() { 5 }
            u32 .sum(u32 out) {
                mut total := out + Self::start().twice()
                $parts
                total
            }
        }
    }
}
"#;

#[test]
fn names_of_templates_and_users_are_different_names() {
    // the parameter `out` and the variable `total` of the template neither clash with the items of the user nor
    // capture the names in the default values
    let main = "use .describe\nu32 total = 7\nu32 out() { 10 }\n@impl(describe::Sum)\n\
                struct P(u32 y = out(), u32 z = total)\nu8 main() { 0 }\nstruct Q(u32 x)\n\
                impl describe::Sum for Q {\n    u32 start() { 1 }\n    u32 .sum(u32 by) { Self::start() + by }\n}\n";
    let f = front(main, SUMS);
    assert!(errors(&f).is_empty(), "{:#?}", f.diags);
    // a name of the user does not find a variable of the template
    let f = front("use .describe\n@impl(describe::Sum)\nstruct P(u32 total)\nu8 main() { 0 }\n", SUMS);
    assert_eq!(errors(&f)[0].msg, "cannot find value `total` in this scope", "{:#?}", f.diags);
}

/// Attributes of the same name in two libraries are ambiguous only if both traits are requested.
#[test]
fn equal_attributes_of_requested_traits_are_ambiguous() {
    let library = "use std.meta::{ Code, Struct }\npub trait Other { u32 other() }\n@implements(Other)\n\
                   Code derive_other(&Struct s) { code { impl Other for $(s.ty.copy()) { u32 other() => 1 } } }\n\
                   pub attr(field) for Other key(u1 b = true)\n";
    let main = |traits: &str| {
        format!(
            "use std.meta::{{ Code, Struct }}\nuse .describe::{{ Other }}\ntrait Mine {{ u32 mine() }}\n\
             @implements(Mine)\nCode derive_mine(&Struct s) {{ code {{ impl Mine for $(s.ty.copy()) {{ u32 mine() => 1 }} }} }}\n\
             attr(field) for Mine key()\n@impl({traits})\nstruct S(@key u1 v)\nu8 main() {{ 0 }}\n"
        )
    };
    for traits in ["Mine", "Other"] {
        let f = front(&main(traits), library);
        assert!(errors(&f).is_empty(), "{traits}: {:#?}", f.diags);
    }
    let f = front(&main("Mine, Other"), library);
    let found: Vec<&str> = errors(&f).iter().map(|d| d.msg.as_str()).collect();
    assert_eq!(found, ["`@key` is ambiguous"]);
}

#[test]
fn settings_are_passed_to_the_generator() {
    let library = LISTING.replace("(&Item item)", "(&Item item, u1 loud = false, ?[char] mark = none, [u8] sizes = [1])");
    assert!(library.contains("loud"));
    let library = library.replace("    mut [char] all = new [char]\n", "    mut [char] all = f\"{loud} {mark == none} {sizes.len}:\"\n");
    let main = |settings: &str| {
        format!("use .describe::{{ Listing }}\n@impl(Listing{settings})\npub struct P(u32 n)\nu8 main() {{ 0 }}\n")
    };
    let generated = |settings: &str| {
        let f = front(&main(settings), &library);
        let e = &f.program.expansions.list[0];
        (f.program.module(e.module).source[e.region.lo..e.region.hi].to_string(), errors(&f).len())
    };
    for (settings, expected) in [
        ("", "false true 1:"),
        ("(loud)", "true true 1:"),
        ("(sizes = [2, 3], mark = \"x\")", "false false 2:"),
        // a setting that does not fit is one error, and no code is generated
        ("(loud = 3)", "oof::NotGenerated"),
    ] {
        let (code, found) = generated(settings);
        assert!(code.contains(expected), "{settings}: {code}");
        assert_eq!(found, (settings == "(loud = 3)") as usize);
    }
}

#[test]
fn conditions_of_fields_are_described_and_can_be_tested() {
    // the reader declares a variable per field, tests the conditions and builds the value with the constructor
    let library = r#"use std.meta::{ Code, Struct }
pub trait Read { ?Self read(&[u32] from) }
@implements(Read)
Code derive_read(&Struct s) {
    mut reads := Code::empty()
    mut args := Code::empty()
    for f in &s.fields {
        test := if some(c) = &f.cond { c.copy() } else { code { true } }
        reads = code {
            $reads
            if $(meta::int(f.index as i64)) >= from.len { return none }
            $(f.name.copy()) := from[$(meta::int(f.index as i64))]
            if !($test) { return none }
        }
        args = code {
            $args
            $(f.name.copy()),
        }
    }
    code {
        impl Read for $(s.ty.copy()) {
            ?Self read(&[u32] from) {
                $reads
                some(Self(
                    $args
                ))
            }
        }
    }
}
"#;
    let library = library.replacen('\n', "\nuse std.meta\n", 1);
    let main = "use .describe::{ Read }\n@impl(Read)\nstruct Range(u32 from: from > 0, u32 to: from <= to)\nu8 main() { 0 }\n";
    let f = front(main, &library);
    assert!(errors(&f).is_empty(), "{:#?}", f.diags);
    let e = &f.program.expansions.list[0];
    let generated = &f.program.module(e.module).source[e.region.lo..e.region.hi];
    assert!(generated.contains("if !((from <= to)) { return none }"), "{generated}");
    // the variables may have the names of items, which the default values still see
    let library = library.replace("$(f.name.copy()) := from[$(meta::int(f.index as i64))]", "$(f.name.copy()) := $(if some(d) = &f.default { d.copy() } else { code { from[0] } })");
    let main = "use .describe::{ Read }\nu32 low() { 1 }\nu32 high = 9\n@impl(Read)\n\
                struct Range(u32 low, u32 high: low <= high = low() + high)\nu8 main() { 0 }\n";
    let f = front(main, &library);
    assert!(errors(&f).is_empty(), "{:#?}", f.diags);
}

/// The front end of a program that asks for `SPLICING`'s generator with `settings` (its setting `extra` is a text) for a
/// type with the field `field`; `hole` is code of the generator, with `extra` and the field `f`.
fn with_setting(hole: &str, settings: &str, field: &str) -> FrontEnd {
    let library = SPLICING
        .replace("(&Struct s) {", "(&Struct s, [char] extra = \"0\") {\n    f := &s.fields[0]")
        .replace("    a := s.attr[via] else { return meta::error(s.span, \"write `@via(..)`\") }\n", "")
        .replace("HOLE", hole)
        + "trait Quiet { i64 .quiet() }\nimpl Quiet for Cents { i64 .quiet() { this.value } }\n";
    let main = format!("use .describe::{{ Help, Cents }}\nuse .describe\n@impl(Help{settings})\nstruct Own({field})\nu8 main() {{ 0 }}\n");
    front(&main, &library)
}

/// Code that needs the rights of the library, with the error for it.
const PRIVATE: [(&str, &str); 6] = [
    ("closed()", "cannot find"),
    ("Cents::raw(1).get()", "function `Cents::raw` is private"),
    ("Cents(1, 0).get()", "the field-wise constructor of `Cents` is private"),
    ("Cents::zero().value", "field `value` of `Cents` is private"),
    ("describe::Cents::SECRET", "constant `describe::Cents::SECRET` is private"),
    // the trait is in scope for the template only
    ("Cents::zero().quiet()", "no method `quiet` on type `Cents`"),
];

#[test]
fn settings_have_the_rights_of_the_user() {
    let first = |f: &FrontEnd| errors(f).first().map(|d| d.msg.clone()).unwrap_or_default();
    let accepted = with_setting("$(meta::source(&extra)) + c.quiet() + closed()", "(\"describe::open()\")", "i64 own");
    assert!(errors(&accepted).is_empty(), "{:#?}", accepted.diags);
    for (text, message) in PRIVATE {
        for settings in [format!("(\"{text}\")"), format!("(extra = \"{text}\")"), format!("(\"0 \\x02 + {text}\")")] {
            let found = first(&with_setting("$(meta::source(&extra))", &settings, "i64 own"));
            assert!(found.contains(message), "{settings}: {found}");
        }
        // a text is only a text, and a name only a name
        let quoted = with_setting("($(meta::text(&extra)).len as i64)", &format!("(\"{text}\\x02\")"), "i64 own");
        assert!(errors(&quoted).is_empty(), "{:#?}", quoted.diags);
        let named = first(&with_setting("$(meta::ident(&extra))", &format!("(\"{text}\")"), "i64 own"));
        assert!(named.contains("the generator `derive_help` of `Help` failed"), "{named}");
        // a setting is a literal: code cannot get into the call of the generator
        let code = first(&with_setting("0", &format!("({text})"), "i64 own"));
        assert!(code.contains("`extra` takes a `[char]` constant"), "{text}: {code}");
    }
}

#[test]
fn default_values_and_conditions_have_the_rights_of_the_user() {
    let first = |f: &FrontEnd| errors(f).first().map(|d| d.msg.clone()).unwrap_or_default();
    let default = "$(if some(d) = &f.default { d.copy() } else { code { 0 } })";
    let cond = "$(f.name.copy()) := 5i64\n        if $(if some(c) = &f.cond { c.copy() } else { code { true } }) { 1 } else { 2 }";
    let accepted = with_setting(default, "", "i64 own = describe::open() + 1");
    assert!(errors(&accepted).is_empty(), "{:#?}", accepted.diags);
    let accepted = with_setting(cond, "", "i64 own: own > 3");
    assert!(errors(&accepted).is_empty(), "{:#?}", accepted.diags);
    for (text, message) in PRIVATE {
        let found = with_setting(default, "", &format!("i64 own = {text}"));
        // (the declaration of the field is wrong too)
        assert!(!errors(&found).is_empty() && errors(&found).iter().all(|d| d.msg.contains(message)), "{text}: {:#?}", found.diags);
    }
    // the end of the marked part in a string of the user ends nothing
    let found = first(&with_setting(default, "", "i64 own = \"\u{2}\".len as i64 + closed()"));
    assert!(found.contains("cannot find"), "{found}");
    // a variable of the template is no variable of the user's code
    for field in ["i64 own = c.get()", "i64 own: c.get() > own"] {
        let f = with_setting(if field.contains(':') { cond } else { default }, "", field);
        assert!(first(&f).starts_with("cannot find") && first(&f).contains("`c`"), "{field}: {:#?}", f.diags);
    }
}

/// A library module whose generator, declared `@implements(TRAIT)`, uses the text of the attribute `@via(..)` as `t` and the
/// default value of the first field as `d` in `HOLE`; `ITEMS` are further items of the module.
fn library(implements: &str, items: &str, hole: &str) -> String {
    format!(
        "use std.meta::{{ Code, Struct }}\nuse std.meta\n{items}\npub trait Help {{ i64 help() }}\n\
         pub attr(struct) for Help via([char] text = \"0\")\n@implements({implements})\nCode derive_help(&Struct s) {{\n\
         a := s.attr[via] else via(\"0\")\n    t := meta::source(&a.text)\n\
         d := if some(x) = &s.fields[0].default {{ x.copy() }} else {{ code {{ 0 }} }}\n\
         code {{ impl Help for $(s.ty.copy()) {{ i64 help() {{\n        {hole}\n    }} }} }}\n}}\n"
    )
}

/// The front end of a program that names the items `Help` and `describe` of `library` and asks for its generator with `item`,
/// a declaration with its attributes.
fn helped(library: &str, item: &str) -> FrontEnd {
    front(&format!("use .describe::{{ Help }}\nuse .describe\n@impl(Help)\n{item}\nu8 main() {{ 0 }}\n"), library)
}

#[track_caller]
fn no_errors(f: &FrontEnd) {
    assert!(errors(f).is_empty(), "{:#?}", f.diags);
}

#[test]
fn unsafe_code_of_a_template_does_not_hold_for_the_user() {
    let items = "pub unsafe i64 peek(i64 at) { at }\npub i64 WORD = 3";
    let safe = library("unsafe Help", items, "unsafe { $t + peek(1) }");
    no_errors(&helped(&safe, "@via(\"describe::WORD\")\nstruct Own(i64 own)"));
    no_errors(&helped(&safe, "@via(\"unsafe { describe::peek(2) }\")\nstruct Own(i64 own)"));
    for (text, message) in [
        ("describe::peek(2)", "call to unsafe function `describe::peek` requires an unsafe context"),
        ("*((1 as usize) as #i64)", "dereferencing a raw pointer requires an unsafe context"),
        ("unsafe { 1 } + describe::peek(2)", "call to unsafe function"),
        ("{ f := describe::peek; f(1) }", "a call through an `unsafe fn` pointer requires an unsafe context"),
    ] {
        let f = helped(&safe, &format!("@via(\"{text}\")\nstruct Own(i64 own)"));
        let d = errors(&f)[0];
        assert!(d.msg.starts_with(message), "{text}: {:#?}", f.diags);
        // at the text of the user, with the reason
        assert_eq!(located(&f, d), format!("\"{text}\""));
        assert!(d.notes.iter().any(|n| n.contains("does not hold for code that you wrote")), "{d:#?}");
    }
    // the user names the function that the template calls; a default value is code of the user as well
    let called = library("unsafe Help", items, "unsafe { $t(1) }");
    assert_eq!(errors(&helped(&called, "@via(\"describe::peek\")\nstruct Own(i64 own)")).len(), 1);
    let default = library("unsafe Help", items, "unsafe { $d + peek(1) }");
    let f = helped(&default, "struct Own(i64 own = describe::peek(2))");
    assert!(!errors(&f).is_empty() && errors(&f).iter().all(|d| d.msg.starts_with("call to unsafe function")), "{:#?}", f.diags);
}

#[test]
fn a_generator_declares_that_its_code_is_unsafe() {
    let items = "unsafe i64 peek(i64 at) { at }";
    let two = "struct Own(i64 own)\n@impl(Help)\nstruct Other(i64 own)";
    no_errors(&helped(&library("unsafe Help", items, "unsafe { peek(1) }"), two));
    let f = helped(&library("Help", items, "unsafe { peek(1) }"), two);
    let [d] = errors(&f)[..] else { panic!("{:#?}", f.diags) };
    assert_eq!(d.msg, "the generator `derive_help` produces `unsafe` code, but is not declared so");
    assert_eq!(located(&f, d), "@implements(Help)");
    let hidden = library("Help", "pub unsafe i64 peek(i64 at) { at }", "$(meta::source(\"unsafe { describe::peek(1) }\"))");
    assert!(errors(&helped(&hidden, two))[0].msg.contains("produces `unsafe` code"));
    // nor does it help that the user wrote the same text as data
    let f = helped(&hidden, "@via(\"unsafe { describe::peek(1) }\")\nstruct Own(i64 own)");
    let d = errors(&f)[0];
    assert!(d.msg.contains("produces `unsafe` code") && d.labels.iter().any(|l| l.msg == "the generator makes this text code"), "{d:#?}");
    // in f-strings, nested ones, and lambdas in them
    for hole in [
        "discard f\"{unsafe peek(1)}\"; 1", "discard f\"{f\"{unsafe { peek(1) }}\"}\"; 1", "discard f\"{((i64 v) => unsafe peek(v))(1)}\"; 1",
        "discard $t; discard f\"{$d}\"; discard f\"{unsafe peek(1):>8}\"; 1",
    ] {
        let f = helped(&library("Help", items, &hole.replace("f\"{$d}\"", "$d")), "struct Own(i64 own = 1)");
        assert!(errors(&f)[0].msg.contains("produces `unsafe` code"), "{hole}: {:#?}", f.diags);
    }
    // `unsafe` in code of the user is no matter of the generator
    let public = library("Help", "pub unsafe i64 peek(i64 at) { at }", "discard $t; $d");
    no_errors(&helped(&public, "struct Own(i64 own = unsafe { describe::peek(1) })"));
    no_errors(&helped(&public, "struct Own(i64 own = f\"{unsafe describe::peek(1)}\".to_str().len as i64)"));
}

#[test]
fn parameters_of_the_type_are_names_of_the_user() {
    // the names in the template are those of the library, although the parameters are called alike
    let items = "usize LIM = 5\n@copy struct Cents(i64 value)\ni64 first[T: Copy](T x) { discard x; 1 }";
    let hole = "[u8; LIM] five = [0; LIM]\nCents c = Cents(five.len as i64 - 5)\nc.value + (LIM - 5) as i64 + first(2) + $t";
    for item in ["Own[usize LIM](pub [u8; LIM] own)", "Own[Cents](Cents own)", "Own[T](T own)", "Own(i64 own)"] {
        no_errors(&helped(&library("Help", items, hole), &format!("struct {item}")));
    }
    // the user's names are the parameters
    let f = helped(&library("Help", items, hole), "@via(\"LIM as i64\")\nstruct Own[usize LIM](pub [u8; LIM] own)");
    no_errors(&f);
    let f = helped(&library("Help", "", "$t + (LIM as i64)"), "struct Own[usize LIM](pub [u8; LIM] own)");
    assert_eq!(errors(&f)[0].msg, "cannot find value `LIM` in this scope", "{:#?}", f.diags);
}

#[test]
fn methods_of_traits_are_those_in_scope_where_the_code_was_written() {
    let trait_ = |name: &str, by: u32| {
        format!("trait {name} {{ i64 .twice() }}\nimpl {name} for i64 {{ i64 .twice() {{ *this * {by} }} }}\n")
    };
    // of the library's private trait and that of the user with the same method
    let library = library("Help", &trait_("Hidden", 2), "5i64.twice() + $t");
    let mine = |item: &str| helped(&library, &format!("{item}\n{}", trait_("Mine", 9)));
    no_errors(&mine("struct Own(i64 own)"));
    no_errors(&mine("@via(\"3i64.twice()\")\nstruct Own(i64 own)"));
    let f = helped(&library, "@via(\"3i64.twice()\")\nstruct Own(i64 own)");
    assert_eq!(errors(&f)[0].msg, "no method `twice` on type `i64`", "{:#?}", f.diags);
    assert!(!format!("{:?}", errors(&f)[0]).contains("Hidden"), "{:#?}", f.diags);
}

#[test]
fn a_part_of_the_user_is_one_operand() {
    let items = "@copy pub struct P(pub i64 n)\npub P GP = P(4)";
    let own = |hole: &str, text: &str| helped(&library("Help", items, hole), &format!("@via(\"{text}\")\nstruct Own(i64 own = {{ k := 3; k }})"));
    no_errors(&own("i64 v = $t.n\nv", "&describe::GP"));
    no_errors(&own("$t + 1", "{ mut n := 2; n += 1; n }"));
    no_errors(&own("$t - 1", "if true { 2 } else { 3 }"));
    no_errors(&own("$d + $t", "1"));
    // a type in parentheses is the same type
    no_errors(&own("n := 3i64\n$t p = &n\n*p", "&i64"));
    no_errors(&own("n := 3i64\n[$t; 1] p = [&n]\n*p[0]", "&i64"));
}

#[test]
fn default_values_name_the_types_declared_inside_the_struct() {
    let library = library("Help", "enum Kind(Library)", "discard $d; discard Kind::Library; 1");
    no_errors(&helped(&library, "struct Err(enum Kind(BAD, EOF) kind = Kind::EOF)"));
    no_errors(&helped(&library, "struct Tree[T](struct Node(i64 n, ?T x) node = Node(1, none))"));
}

#[test]
fn empty_and_long_code_of_the_user() {
    for text in ["", "  ", "/* later */"] {
        let f = spliced(SOURCE, text);
        assert_eq!(errors(&f).iter().map(|d| &d.msg[..]).collect::<Vec<_>>(), ["this text contains no code"], "{text}");
    }
    let f = spliced(SOURCE, &format!("{}a b", "a + ".repeat(100)));
    let msg = &errors(&f)[0].msg;
    assert!(msg.starts_with("`a + a") && msg.contains(" ..` is not one complete expression") && msg.len() < 180, "{msg}");
}

#[test]
fn constants_may_be_negative_and_of_a_type_with_another_name() {
    let library = |types: &str| {
        library("Help", "use u64 as Big\nuse f64 as Ratio", "$(meta::int(sum as i64))")
            .replace("(&Struct s)", &format!("(&Struct s, {types})"))
            .replace("    t := meta", "    sum := if ratio < 0.0 { -1.0 } else { 1.0 }\n    t := meta")
    };
    for settings in ["ratio = -1.5", "ratio = -2", "big = 7, ratio = 3", "ratio = -(1.5)"] {
        let lib = library("Ratio ratio = -0.5, Big big = 7");
        no_errors(&front(&format!("use .describe::{{ Help }}\n@impl(Help({settings}))\nstruct Own(i64 own)\nu8 main() {{ 0 }}\n"), &lib));
    }
    for (settings, message) in [("big = \"x\"", "`big` takes a `u64` constant"), ("ratio = true", "`ratio` takes a `f64` constant")] {
        let lib = library("Ratio ratio = -0.5, Big big = 7");
        let f = front(&format!("use .describe::{{ Help }}\n@impl(Help({settings}))\nstruct Own(i64 own)\nu8 main() {{ 0 }}\n"), &lib);
        let [d] = errors(&f)[..] else { panic!("{settings}: {:#?}", f.diags) };
        assert_eq!(d.msg, message);
    }
}

/// Collecting code in a loop takes time for the code, not for all of it in every step.
#[test]
fn types_may_have_many_fields() {
    let fields: Vec<String> = (0..300).map(|i| format!("@label(\"the field {i}\") i64 field{i}")).collect();
    let main = POINT.replace("@label(\"x axis\") i64 x, @label(text = \"y axis\") i64 y", &fields.join(", "));
    let main = main.replace("p := Point(3, 4)\n    s := Point::describe(&p)\n", "");
    let f = front(&main, LIBRARY);
    assert!(errors(&f).is_empty(), "{:#?}", errors(&f)[0]);
}

#[test]
fn generators_do_not_run_for_generated_types() {
    let library = library("Help", "", "$t").replace("code { impl Help", "code { @impl(Help)\n struct Made(i64 n)\n impl Help");
    let f = helped(&library, "struct Own(i64 own)");
    assert!(errors(&f)[0].msg.starts_with("the generator of `Help` does not run for `Made`"), "{:#?}", f.diags);
}

#[test]
fn numbers_out_of_range_are_explained_with_the_range() {
    let lib = library("Help", "", "$t").replace("(&Struct s)", "(&Struct s, u8 lim = 1)");
    let f = front("use .describe::{ Help }\n@impl(Help(lim = 300))\nstruct Own(i64 own)\nu8 main() { 0 }\n", &lib);
    let [d] = errors(&f)[..] else { panic!("{:#?}", f.diags) };
    assert!(d.notes.iter().any(|n| n.ends_with("a `u8` is a number from 0 to 255")), "{d:#?}");
}

#[test]
fn a_sign_next_to_code_of_the_user_needs_parentheses() {
    let hole = "?$t x = none\ndiscard x\n1";
    let f = helped(&library("Help", "", hole), "@via(\"?i64\")\nstruct Own(i64 own)");
    assert!(errors(&f)[0].notes.iter().any(|n| n.ends_with("put the hole in parentheses: `?($t)`")), "{:#?}", f.diags);
}
