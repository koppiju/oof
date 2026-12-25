//! The counterexamples of the errors, and that every one of them is real: the function is compiled with the condition
//! written as `assume` and called with the shown inputs, where the check must fail.

use std::path::PathBuf;

use crate::datastructures::dependencies::Dependencies;
use crate::driver::{Options, check, check_source};
use crate::interpreter::{Captured, Config, Stop, run};
use crate::passes::resolver::Overlay;
use crate::utils::diag::Diag;

/// The errors of the program with the function `f`, each with its counterexample (without the word).
fn errors(f: &str) -> Vec<(Diag, Option<String>)> {
    let of = |d: &Diag| d.notes.iter().find_map(|n| Some(n.strip_prefix(Diag::COUNTEREXAMPLE)?.to_string()));
    check_source(&format!("{f}\nu8 main() {{ 0 }}\n")).into_iter().map(|d| (d.clone(), of(&d))).collect()
}

/// The values of the counterexample `words` in the order of the parameters: `for `a = 1`, `b = [2]` ..` is `1, [2]`.
fn arguments(words: &str) -> String {
    let inputs = words.strip_prefix("for ").map_or("", |w| w.split_once("` the ").map_or("", |(inputs, _)| inputs));
    let values = inputs.split("`, `").filter_map(|i| Some(i.trim_matches('`').split_once(" = ")?.1));
    values.map(|v| if v.starts_with('[') { format!("&{v}") } else { v.to_string() }).collect::<Vec<_>>().join(", ")
}

/// Whether a run of the function `f`, named `name`, with the inputs of `words` breaks a condition: the same program
/// with `assume` in place of `ensure`, compiled as usual, panics there.
fn is_real(f: &str, name: &str, words: &str) -> bool {
    let call = format!("{name}({})", arguments(words));
    let src = format!("{}\nu8 main() {{\n    x := {call}\n    if x == x {{ return 0 }}\n    1\n}}\n", f.replace("ensure", "assume"));
    let path = PathBuf::from("main.oof");
    let mut sources = Overlay::default();
    sources.set(path.clone(), src.clone());
    let checked = match check(&path, &Dependencies::default(), &sources, Options::default()) {
        Ok(checked) => checked,
        Err(rejected) => panic!("{src}{:#?}", rejected.diags),
    };
    match run(&checked, &Config::default(), &mut Captured::default()).result {
        Err(Stop::Panic(text)) => text.contains("the assumed condition"),
        other => panic!("{src}{other:?}"),
    }
}

/// The counterexample of every kind of function: inputs that reach the return, in a branch or a loop, through calls,
/// of slices and floats, and conditions without inputs.
#[test]
fn postconditions_show_inputs_and_the_result() {
    for (f, expected) in [
        ("pub u32 half(u32 n) ensure half < n { n / 2 }", &["for `n = 0` the result is 0, and `0 < 0` is false"][..]),
        (
            "pub u32 total(u32 price: price <= 500, u32 count: count <= 10) ensure total <= 4000 { price * count }",
            &["for `price = 401`, `count = 10` the result is 4010, and `4010 <= 4000` is false"],
        ),
        ("pub u32 small() ensure small < 3 { 3 }", &["`small` returns 3, and `3 < 3` is false"]),
        ("pub u32 group(u32 n) ensure group <= 7 { n.min(8) }", &["for `n = 8` the result is 8, and `8 <= 7` is false"]),
        (
            "pub u32 larger(u32 a, u32 b) ensure larger > a { if a > b { a } else { b } }",
            &["for `a = 1`, `b = 0` the result is 1, and `1 > 1` is false", "for `a = 0`, `b = 0` the result is 0, and `0 > 0` is false"],
        ),
        (
            "pub u32 count(u32 n) ensure count == n + 1 {\n    mut i := 0u32\n    while i < n { i += 1 }\n    i\n}",
            &["for `n = 0` the result is 0, and `0 == 0 + 1` is false"],
        ),
        ("pub u32 first([]u32 a: a.len > 0) ensure first > 0 { a[0] }", &["for `a = [0]` the result is 0, and `0 > 0` is false"]),
        ("pub u32 odd(u32 x: x < 100000) ensure odd != 77777 { x }", &["for `x = 77777` the result is 77777, and `77777 != 77777` is false"]),
    ] {
        let errors = errors(f);
        let found: Vec<&str> = errors.iter().filter_map(|(_, e)| e.as_deref()).collect();
        assert_eq!(found, expected, "{f}: {errors:#?}");
        let name = f.split_once('(').unwrap().0.rsplit(' ').next().unwrap();
        for words in found {
            assert!(is_real(f, name, words), "{f}: {words}");
        }
        for (d, _) in &errors {
            assert!(!d.msg.contains("is not known to hold"), "{d:#?}");
            assert!(d.notes.iter().all(|n| !n.contains("contradict")), "{d:#?}");
        }
    }
}

/// The other conditions of a function show the inputs too, with the values the condition had.
#[test]
fn statements_and_invariants_show_their_values() {
    for (f, expected) in [
        ("pub u32 f(u32 x) {\n    y := x / 2\n    ensure y > 0\n    y\n}", "for `x = 0` the condition `y > 0` is `0 > 0`, which is false"),
        (
            "pub u32 f(u32 n: n < 9) {\n    mut d := 3u32\n    for i in 0..n ensure d > 0 { d = 2 - i.min(2) }\n    d\n}",
            "for `n = 3` the condition `d > 0` is `0 > 0`, which is false",
        ),
    ] {
        let errors = errors(f);
        assert_eq!(errors[0].1.as_deref(), Some(expected), "{f}: {errors:#?}");
        assert!(is_real(f, "f", expected), "{f}");
    }
}

/// Nothing is shown where no run breaks the condition: a true condition that is not proven, a return that is never
/// reached, an operation that panics before, a function that does not end or has side effects.
#[test]
fn nothing_is_shown_without_a_run_that_breaks_the_condition() {
    for f in [
        "u32 three(u32 n) { n % 3 }\npub u32 f(u32 n) ensure f < 3 { three(n) }",
        "pub u32 f(u32 x) ensure f > 0 {\n    if x % 2 == 3 { return 0 }\n    1\n}",
        "pub u32 f(u32 x) ensure f < 9 {\n    y := x / 2 - x\n    if x == 0 { return 1 }\n    y + 9\n}",
        "pub u32 f(u32 x) ensure f > 0 {\n    mut i := 1u32\n    while i > 0 { i = i % 7 + 1 }\n    x % 2\n}",
        "use std.io\nu32 log(u32 x) { io::println(\"x\")\n x }\npub u32 f(u32 x) ensure f > 0 { log(x) }",
    ] {
        for (d, words) in errors(f) {
            assert_eq!(words, None, "{f}: {d:#?}");
        }
    }
}

/// Every counterexample of generated functions is real, whatever the body, the types and the condition, and the
/// search finds one for most of the false conditions.
#[test]
fn every_counterexample_of_generated_functions_is_real() {
    let bodies = [
        "a + b", "a * b", "a - b", "a / (b + 1)", "a % (b + 3)", "a.max(b)", "a.min(b)", "a.clamp(2, 5)",
        "if a > b { a } else { b }",
        "mut s := a\n    for i in 0..b { s += i }\n    s",
        "if a == 6 { return b }\n    a + 1",
        "g(a, b)",
    ];
    let conditions = ["f > a", "f <= 9", "f != 7", "f >= a && f >= b", "f == a + b", "f * 2 < 30 || a > b"];
    let types = [("u8", "a < 12", "b < 12"), ("i32", "a > -9 && a < 9", "b >= 0 && b < 9"), ("u64", "a >= b", "b != 3")];
    let (mut shown, mut errored) = (0, 0);
    for (ty, pa, pb) in types {
        // (one program for each condition and type: its functions have the same condition)
        for condition in conditions {
            for body in bodies {
                // (`a >= b` in the first parameter names the second one, which is allowed)
                let f = format!(
                    "{ty} g({ty} x, {ty} y) {{ if x < y {{ y }} else {{ x }} }}\n\
                     pub {ty} f({ty} a: {pa}, {ty} b: {pb}) ensure {condition} {{\n    {body}\n}}"
                );
                for (_, words) in errors(&f) {
                    errored += 1;
                    let Some(words) = words else { continue };
                    shown += 1;
                    assert!(is_real(&f, "f", &words), "{f}: {words}");
                }
            }
        }
    }
    assert!(shown > 100 && shown * 10 > errored * 8, "{shown} of {errored} errors");
}
