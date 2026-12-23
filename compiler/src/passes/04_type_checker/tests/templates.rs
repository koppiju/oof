//! Templates `code { .. $(e) .. }` of generators (D239).

use super::*;

/// Wraps `body` into a generator-like function returning a `Code`.
fn generator(body: &str) -> String {
    format!("use std.meta::{{Code, Struct}}\nCode g(&Struct s) {{\n{body}\n}}\nu8 main() {{ 0 }}")
}

/// The text of the one `Code::Template` the source builds. The text is written like the text of an f-string, so the
/// HIR holds it as a format string, with braces doubled.
#[track_caller]
fn template_text(src: &str) -> String {
    let t = ok(src);
    let found = t.bodies.values().flat_map(|b| &b.exprs).find_map(|e| match &e.kind {
        ExprKind::Str(bytes) if bytes.contains(&b'$') || bytes.starts_with(b"\n") => {
            Some(String::from_utf8_lossy(bytes).replace("{{", "{").replace("}}", "}"))
        }
        _ => None,
    });
    found.expect("the text of a template")
}

#[test]
fn templates_are_code_values_with_numbered_holes() {
    let text = template_text(&generator("n := Code::Int(2)\ncode {\n    impl Count for $(Code::Name(s.name.copy())) { u32 count() => $n }\n}"));
    assert_eq!(text, "\n    impl Count for $0 { u32 count() => $1 }\n");
    // members and statements are code too; a hole on its own line stands for any of them
    ok(&generator("f := Code::Empty\ncode {\n    $f\n    u32 extra() => 1\n}"));
    ok(&generator("v := Code::Name(\"x\".copy())\nw := Code::Name(\"y\".copy())\ncode {\n    $v := 1\n    $w += 2\n}"));
    ok(&generator("Code c = code { u32 f() => 1 }\nc"));
}

#[test]
fn template_syntax_is_checked_with_the_holes_in_place() {
    err_labeled(&generator("code { impl X for { } }"), "expected", &["in this template"]);
    err(&generator("code { u32 f( => 1 }"), "a template holds items, members of an impl or statements");
}

#[test]
fn holes_are_code() {
    err(&generator("code { u32 f() => $(1) }"), "expected `Code`");
    err(&generator("code { u32 f() => $nope }"), "nope");
}

#[test]
fn templates_need_std_meta() {
    err("u0 f() { c := code { u32 g() => 1 } }\nu8 main() { 0 }", "a template needs `std.meta`");
}

#[test]
fn code_is_still_a_name() {
    // `code {` in the head of a `match`, `if` or loop is the name `code` before the body
    ok_main("code := 3u32\nmatch code { 3 => {}, _ => {} }\nif code == 3 { }\nwhile code > 5 { }");
}
