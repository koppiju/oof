//! Generators (D239): `@implements(Trait)` declarations and the `@impl(Trait)` requests for them.

use super::*;
use crate::datastructures::types::annotations::{Annotations, Generator, GeneratorInput};
use crate::passes::resolver::Program;

/// A trait with a generator that takes structs.
const PARSER: &str = "use std.meta::{Code, Struct, Enum, Item}\n\
                      trait Parser { u32 count(); }\n\
                      @implements(Parser) Code derive_parser(&Struct s) { Code::empty() }\n";

/// The annotations of `src`, which must check without errors, with the program for the names of definitions.
#[track_caller]
fn annotations(src: &str) -> (Program, Annotations) {
    let mut diags = Diags::default();
    let program = load_source(src, &mut diags);
    let typed = check_program(&program, &mut diags);
    let errors: Vec<&String> = diags.errors().map(|d| &d.msg).collect();
    assert!(errors.is_empty(), "unexpected errors: {errors:#?}\nin:\n{src}");
    (program, typed.annotations)
}

#[track_caller]
fn generator_of(src: &str, trait_name: &str) -> Generator {
    let (program, a) = annotations(src);
    let found = a.generators.into_iter().find(|(tr, _)| program.def(*tr).name == trait_name);
    found.expect("a generator").1
}

#[test]
fn generators_are_recorded_with_their_input() {
    let g = generator_of(&format!("{PARSER}u8 main() {{ 0 }}"), "Parser");
    assert_eq!(g.input, Some(GeneratorInput::Struct));
    assert!(!g.allows_unsafe);
    let src = "use std.meta::{Code, Item}\ntrait Raw { u32 size(); }\n\
               @implements(unsafe Raw) Code derive_raw(&Item i) { Code::empty() }\nu8 main() { 0 }";
    let g = generator_of(src, "Raw");
    assert_eq!(g.input, Some(GeneratorInput::Item));
    assert!(g.allows_unsafe);
}

#[test]
fn requests_are_recorded() {
    let src = format!("{PARSER}@impl(Parser) struct Opts(u1 verbose)\nu8 main() {{ 0 }}");
    let (program, a) = annotations(&src);
    assert_eq!(a.requests.len(), 1);
    let ((ty, _), request) = a.requests.iter().next().unwrap();
    assert_eq!(program.def(*ty).name, "Opts");
    assert!(request.is_struct);
}

#[test]
fn requests_must_match_the_generator_input() {
    err_labeled(
        &format!("{PARSER}@impl(Parser) enum Mode(Fast, Slow)\nu8 main() {{ 0 }}"),
        "the generator of `Parser` cannot implement it for an enum",
        &["the generator is declared here", "`Mode` is an enum"],
    );
}

#[test]
fn traits_without_generator_still_cannot_be_requested() {
    err(
        "trait Shape { u32 n(); }\n@impl(Shape) struct Sq(u32 s)\nu8 main() { 0 }",
        "the compiler cannot implement `Shape` for `Sq`",
    );
}

#[test]
fn generator_signatures_are_checked() {
    let meta = "use std.meta::{Code, Struct}\ntrait P { u32 n(); }\n";
    err(&format!("{meta}@implements(P) u32 g(&Struct s) {{ 0 }}\nu8 main() {{ 0 }}"), "a generator returns `Code`, not `u32`");
    err(
        &format!("{meta}@implements(P) Code g(Struct s) {{ Code::empty() }}\nu8 main() {{ 0 }}"),
        "a generator takes `&Struct`, `&Enum` or `&Item`",
    );
    err(&format!("{meta}@implements(P) Code g() {{ Code::empty() }}\nu8 main() {{ 0 }}"), "a generator takes the description of a type");
    err(
        &format!("{meta}@implements(P) Code g(&Struct s, u32 n) {{ Code::empty() }}\nu8 main() {{ 0 }}"),
        "the setting `n` needs a default value",
    );
    err(
        &format!("{meta}@implements(P) Code g(&Struct s, u32 n = f()) {{ Code::empty() }}\nu32 f() {{ 3 }}\nu8 main() {{ 0 }}"),
        "the default value of `n` must be a `u32` constant",
    );
    err(
        &format!("{meta}struct S(u32 a)\nimpl S {{ @implements(P) Code g(&Struct s) {{ Code::empty() }} }}\nu8 main() {{ 0 }}"),
        "only a free function can be a generator",
    );
}

#[test]
fn generator_declarations_are_checked() {
    let meta = "use std.meta::{Code, Struct}\n";
    err(&format!("{meta}@implements(Nope) Code g(&Struct s) {{ Code::empty() }}\nu8 main() {{ 0 }}"), "Nope");
    err(
        &format!("{meta}@implements(Clone) Code g(&Struct s) {{ Code::empty() }}\nu8 main() {{ 0 }}"),
        "the compiler implements `Clone` itself",
    );
    err_labeled(
        &format!(
            "{meta}trait P {{ u32 n(); }}\n@implements(P) Code g(&Struct s) {{ Code::empty() }}\n\
             @implements(P) Code h(&Struct s) {{ Code::empty() }}\nu8 main() {{ 0 }}"
        ),
        "the trait `P` has two generators",
        &["the first generator is declared here"],
    );
    err(
        &format!("{meta}trait P {{ u32 n(); }}\ntrait Q {{ u32 m(); }}\n@implements(P, Q) Code g(&Struct s) {{ Code::empty() }}\nu8 main() {{ 0 }}"),
        "`@implements` names one trait",
    );
    err("struct S(u32 a)\n@implements(S) u8 main() { 0 }", "S");
}

#[test]
fn settings_are_checked_against_the_generator() {
    let lib = "use std.meta::{Code, Struct}\ntrait P { u32 n(); }\n\
               @implements(P) Code g(&Struct s, u1 strict = false, u8 depth = 4) { Code::empty() }\n\
               trait Q { u32 q(); }\n@implements(Q) Code h(&Struct s) { Code::empty() }\n";
    let program = |traits: &str| format!("{lib}@impl({traits}) struct S(u32 a)\nu8 main() {{ 0 }}");
    for traits in ["P", "P()", "P(strict)", "P(strict = true, depth = 9), Clone", "P(true, 9)", "P(depth = 1), Q()"] {
        annotations(&program(traits));
    }
    err_labeled(&program("P(strikt)"), "`P` has no setting `strikt`", &["the generator of `P` is declared here"]);
    err(&program("P(strikt)"), "did you mean `strict`?");
    err(&program("P(strict, strict = false)"), "the setting `strict` is given twice");
    err(&program("P(depth = \"x\")"), "`depth` takes a `u8` constant [a setting in `@impl(..)` is a literal");
    err(&program("P(depth = 256)"), "`depth` takes a `u8` constant");
    err(&program("P(depth)"), "write `depth = ..` with a `u8` literal");
    err(&program("P(depth: 3)"), "expected `name = value` with the name of a setting");
    err(&program("P(true, 1, 2)"), "`P` takes 2 arguments");
    err(&program("Q(strict)"), "`Q` takes no settings");
    err(&program("Clone(strict)"), "`Clone` takes no settings");
    err(&program("P[u8]"), "the arguments of `@impl` must be trait names");
}
