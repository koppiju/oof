//! Default values of parameters and fields (`defaults.rs`, `expr/default_args.rs`).

use crate::datastructures::ir::hir;
use crate::datastructures::types::sigs::Typed;
use crate::passes::resolver::{Program, load_source};
use crate::passes::type_checker::check_program;
use crate::utils::diag::Diags;

/// The checked program `src`, or the messages of its errors.
fn check(src: &str) -> Result<(Program, Typed), Vec<String>> {
    let mut diags = Diags::default();
    let program = load_source(src, &mut diags);
    let typed = check_program(&program, &mut diags);
    let errors: Vec<String> = diags.errors().map(|d| d.msg.clone()).collect();
    if errors.is_empty() { Ok((program, typed)) } else { Err(errors) }
}

#[track_caller]
fn accepted(src: &str) -> (Program, Typed) {
    check(src).unwrap_or_else(|e| panic!("unexpected errors: {e:#?}\nin:\n{src}"))
}

/// The number of arguments of every call in the function `name`.
fn call_sizes(src: &str, name: &str) -> Vec<usize> {
    let (program, typed) = accepted(src);
    let body = typed.bodies.iter().find(|(d, _)| program.def(**d).name == name).expect("the function has a body").1;
    let calls = body.exprs.iter().filter_map(|e| match &e.kind {
        hir::ExprKind::Call { args, .. } => Some(args.len()),
        _ => None,
    });
    calls.collect()
}

#[test]
fn a_call_gets_the_arguments_it_leaves_out() {
    let f = "u32 f(u32 a, u32 b = 1, u32 c = 2) { a + b + c }\n";
    assert_eq!(call_sizes(&format!("{f}u32 g() {{ f(1) }}\nu8 main() {{ 0 }}"), "g"), [3]);
    assert_eq!(call_sizes(&format!("{f}u32 g() {{ f(1, c: 3) }}\nu8 main() {{ 0 }}"), "g"), [3]);
}

#[test]
fn a_default_value_is_checked_once_without_calls() {
    assert_eq!(check("u32 f(u32 x = 'c') { x }\nu8 main() { 0 }").unwrap_err().len(), 1);
    let used = "u32 f(u32 x = 'c') { x }\nu8 main() { (f() + f()) as u8 }";
    assert_eq!(check(used).unwrap_err().len(), 1, "the calls do not repeat the error");
}

/// The checks of a whole body cover a default value as well: the error is at the declaration, also without a call.
#[test]
fn a_block_as_a_default_value_is_checked_like_a_body() {
    let f = "u32 f(u32 x = { mut u32 v: v < 4 = 1\n p := &mut v\n *p = 9\n v }) { x }\n";
    for main in ["u8 main() { 0 }", "u8 main() { (f() + f()) as u8 }"] {
        let errors = check(&format!("{f}{main}")).unwrap_err();
        assert!(matches!(errors.as_slice(), [e] if e.contains("mutable link")), "{errors:#?}");
    }
}

#[test]
fn a_default_value_converts_like_an_argument() {
    accepted("u0 f(?u32 _a = 3, ?u32 _b = none, []char _c = \"x\", []u8 _d = [1, 2], f64 _e = 1) {}\nu8 main() { f()\n0 }");
}

#[test]
fn default_values_may_use_each_other_but_not_themselves() {
    accepted("u32 f(u32 x = g()) { x }\nu32 g(u32 y = 2) { y }\nu8 main() { f() as u8 }");
    let cycle = "u32 f(u32 x = g()) { x }\nu32 g(u32 y = f()) { y }\nu8 main() { 0 }";
    assert!(check(cycle).unwrap_err()[0].contains("contains itself"));
    accepted("u32 f(u32 x = f(1)) { x }\nu8 main() { f() as u8 }");
}

#[test]
fn two_overloads_that_both_need_default_values_are_ambiguous() {
    let src = "u32 f(u32 a, u32 b = 1) { a + b }\nu32 f(u32 a, u8 c = 1) { a + c }\nu8 main() { f(1u32) as u8 }";
    assert_eq!(check(src).unwrap_err().len(), 1);
}

#[test]
fn a_condition_over_other_parameters_is_left_to_the_calls() {
    accepted("u32 f(u32 lo, u32 hi: lo <= hi = 5) { hi - lo }\nu8 main() { f(9) as u8 }");
    let text = "u32 f([]char s: s.len > 0 = \"\") { s.len as u32 }\nu8 main() { 0 }";
    assert_eq!(check(text).unwrap_err(), ["the default value of `s` does not satisfy its condition"]);
}
