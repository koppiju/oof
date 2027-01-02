//! Templates `code { .. $(e) .. }` of generators (D239).

use super::*;

/// Wraps `body` into a generator-like function returning a `Code`.
fn generator(body: &str) -> String {
    format!("use std.meta::{{Code, Struct}}\nuse std.meta\nCode g(&Struct s) {{\n{body}\n}}\nu8 main() {{ 0 }}")
}

/// The string literals of the checked bodies of the source, among them the parts of its templates, in order. A part is written
/// like the text of an f-string, so the HIR holds it as a format string, with braces doubled.
#[track_caller]
fn template_parts(src: &str) -> Vec<String> {
    let t = ok(src);
    let texts = t.bodies.values().flat_map(|b| &b.exprs).filter_map(|e| match &e.kind {
        ExprKind::Str(bytes) => Some(String::from_utf8_lossy(bytes).replace("{{", "{").replace("}}", "}")),
        _ => None,
    });
    texts.collect()
}

#[test]
fn templates_are_code_spliced_from_parts_and_holes() {
    let parts = template_parts(&generator("n := meta::int(2)\ncode {\n    impl Count for $(s.ty.copy()) { u32 count() => $n }\n}"));
    let expected = ["\n    impl Count for ", " { u32 count() => ", " }\n"];
    assert!(parts.windows(3).any(|w| w == expected), "{parts:?}");
    // members and statements are code too; a hole on its own line stands for any of them
    ok(&generator("f := Code::empty()\ncode {\n    $f\n    u32 extra() => 1\n}"));
    ok(&generator("v := meta::ident(\"x\")\nw := meta::ident(\"y\")\ncode {\n    $v := 1\n    $w += 2\n}"));
    ok(&generator("Code c = code { u32 f() => 1 }\nc"));
}

#[test]
fn template_syntax_is_checked_with_the_holes_in_place() {
    err_labeled(&generator("code { impl X for { } }"), "expected", &["in this template"]);
    err(&generator("code { u32 f( => 1 }"), "a template holds items, members of an impl, statements, or elements of a list");
}

#[test]
fn templates_hold_elements_of_lists() {
    // the arms of a `match`, one by one
    ok(&generator(
        "mut arms := Code::empty()\nfor f in &s.fields {\n    arms = code {\n        $arms\n        \
         $(meta::text(\"x\")) => $(meta::int(1)),\n        Kind::B(n) if n > 0 => { }\n    }\n}\n\
         code {\n    u32 f(u32 n) {\n        match n {\n            $arms\n            _ => 0,\n        }\n    }\n}",
    ));
    // fields, parameters and arguments
    ok(&generator("more := code { u32 a: a > 0, pub [char] b = \"x\", }\ncode {\n    struct S(\n        $more\n        u8 c,\n    )\n}"));
    ok(&generator("more := code { mut u32 a, &mut u32 b, }\ncode {\n    u0 f(\n        $more\n    ) {}\n}"));
    ok(&generator("more := code { 1, f(2), }\ncode {\n    u32 x = g(\n        $more\n        3,\n    )\n}"));
    err(&generator("code { 1 => 2 3 => 4 }"), "elements of a list (arms of a `match`");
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
