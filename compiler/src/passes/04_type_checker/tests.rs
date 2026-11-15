//! Tests of the type checker: small programs that must check, and programs with the expected diagnostics.
//! The shared helpers are here, the tests are in `tests/`, by topic.

mod calls;
mod enums;
mod items;

use super::check_program;
use crate::datastructures::types::sigs::Typed;
use crate::passes::resolver::load_source;
use crate::utils::diag::Diags;

fn check(src: &str) -> (Typed, Diags) {
    let mut diags = Diags::default();
    let program = load_source(src, &mut diags);
    let typed = check_program(&program, &mut diags);
    (typed, diags)
}

#[track_caller]
fn ok(src: &str) -> Typed {
    let (typed, diags) = check(src);
    let errors: Vec<&String> = diags.errors().map(|d| &d.msg).collect();
    assert!(errors.is_empty(), "unexpected errors: {:#?}\nin:\n{}", errors, src);
    typed
}

#[track_caller]
fn err(src: &str, needle: &str) {
    let (_, diags) = check(src);
    // the message and the notes of each error
    let errors: Vec<String> = diags.errors().map(|d| format!("{} [{}]", d.msg, d.notes.join("; "))).collect();
    assert!(
        errors.iter().any(|m| m.contains(needle)),
        "expected an error containing {:?}, got {:#?}\nin:\n{}",
        needle,
        errors,
        src
    );
}

#[track_caller]
fn err_main(stmts: &str, needle: &str) {
    err(&format!("u8 main() {{\n{}\n0\n}}\n", stmts), needle)
}
