//! Tests of the optional rules.

use super::super::{Config, format};
use super::*;

/// `src` formatted with only the rule `name` and the options `options` (checked to be idempotent).
fn fmt_rule(src: &str, name: &str, options: &[(&'static str, OptionValue)]) -> String {
    let rule = RuleConfig { name: rule(name).expect("a rule").name, options: options.to_vec() };
    let config = Config { line_length: 40, rules: vec![rule], ..Config::default() };
    let out = format(src, &config).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(format(&out, &config).unwrap(), out, "not idempotent");
    out
}

#[test]
fn every_rule_has_a_unique_name_and_valid_defaults() {
    for (i, r) in RULES.iter().enumerate() {
        assert!(RULES[..i].iter().all(|other| other.name != r.name), "{} twice", r.name);
        for o in r.options {
            let fits = match (o.kind, o.default) {
                (OptionKind::Bool, OptionValue::Bool(_)) => true,
                (OptionKind::Int { min, max }, OptionValue::Int(v)) => (min..=max).contains(&v),
                _ => false,
            };
            assert!(fits, "the default of `{}` of `{}`", o.name, r.name);
        }
    }
    let not_default = ["sort-uses", "blank-lines"];
    let defaults = RULES.iter().filter(|r| !not_default.contains(&r.name)).map(RuleConfig::new);
    assert_eq!(default_rules(), defaults.collect::<Vec<_>>());
}

#[test]
fn trailing_comma_in_multi_line_lists_only() {
    let src = "u8 f() {\n    g(\n        1,\n        2 // two\n    )\n    h(1, 2)\n    k(\n        3\n    )\n    0\n}\n";
    let expected = "u8 f() {\n    g(\n        1,\n        2, // two\n    )\n    h(1, 2)\n    k(\n        3\n    )\n    0\n}\n";
    assert_eq!(fmt_rule(src, "trailing-comma", &[]), expected);
}

#[test]
fn trailing_comma_after_breaking_long_lists() {
    let src = "u8 function(u32 first, u32 second, u32 third) { 0 }\n";
    let expected = "u8 function(\n    u32 first,\n    u32 second,\n    u32 third,\n) { 0 }\n";
    assert_eq!(fmt_rule(src, "trailing-comma", &[]), expected);
}

#[test]
fn sort_uses_sorts_blocks_and_keeps_comments_in_place() {
    let src = "// imports\nuse std.io\nuse dep.ui\nuse std.fs // files\npub use .model\n\nuse .b\nuse .a\n\nu8 main() { 0 }\n";
    let expected = "// imports\npub use .model\nuse dep.ui\nuse std.fs // files\nuse std.io\n\nuse .a\nuse .b\n\nu8 main() { 0 }\n";
    assert_eq!(fmt_rule(src, "sort-uses", &[]), expected);
}

#[test]
fn sort_uses_with_groups() {
    let src = "use .model\nuse dep.ui\nuse std.io\nuse cix.num::{int}\n";
    let expected = "use cix.num::{int}\nuse std.io\n\nuse dep.ui\n\nuse .model\n";
    assert_eq!(fmt_rule(src, "sort-uses", &[("groups", OptionValue::Bool(true))]), expected);
}

#[test]
fn blank_lines_between_multi_line_items() {
    let src = "use std.io\nuse std.fs\n@copy\nstruct P(u32 x)\nu8 f() {\n    0\n}\n// g\nu8 g() { 0 }\n\n\nu8 h() { 0 }\n";
    let one = "use std.io\nuse std.fs\n\n@copy\nstruct P(u32 x)\n\nu8 f() {\n    0\n}\n\n// g\nu8 g() { 0 }\n\nu8 h() { 0 }\n";
    assert_eq!(fmt_rule(src, "blank-lines", &[]), one);
    let two = "use std.io\nuse std.fs\n\n\n@copy\nstruct P(u32 x)\n\n\nu8 f() {\n    0\n}\n\n\n// g\nu8 g() { 0 }\n\nu8 h() { 0 }\n";
    assert_eq!(fmt_rule(src, "blank-lines", &[("count", OptionValue::Int(2))]), two);
}

/// The owner's example (2026-12-23): two assignments whose `catch` blocks span several lines.
#[test]
fn block_spacing_after_multi_line_blocks() {
    let src = "u8 f() {\n    x := g() catch {\n        return 1\n    }\n    y := g() catch {\n        return 1\n    }\n    // both\n    h(x, y)\n    if x > y {\n        h(y, x)\n    }\n    while x < y {\n        h(x, x)\n    };\n    0\n}\n";
    let expected = "u8 f() {\n    x := g() catch {\n        return 1\n    }\n\n    y := g() catch {\n        return 1\n    }\n\n    // both\n    h(x, y)\n    if x > y {\n        h(y, x)\n    }\n\n    while x < y {\n        h(x, x)\n    };\n\n    0\n}\n";
    assert_eq!(fmt_rule(src, "block-spacing", &[]), expected);
}

/// Single-line blocks, the end of a block, `else` branches, match arms and lists stay together.
#[test]
fn block_spacing_leaves_everything_else() {
    let src = "u8 f(E e) {\n    if a { b() }\n    c()\n    if a {\n        b()\n    }\n    else {\n        c()\n    }\n\n    match e {\n        E::A => {\n            b()\n        },\n        E::B => c(),\n    }\n}\n";
    assert_eq!(fmt_rule(src, "block-spacing", &[]), src);
}

/// Without spaces or with one, whichever way the f-string was written; also in blocks and f-strings inside of braces.
/// `{ {n} }` keeps a space, because `{{` is a plain brace.
#[test]
fn f_string_spacing_is_uniform() {
    let src = r#"u8 f() {
    p(f"'{ys}' {  a + b} {{x}} {{{ x}}}")
    p(f"{if a { "{" } else { f"<{ n}>" }}|{ g("}")}")
    p(f"{ {n} }")
    0
}
"#;
    let without = r#"u8 f() {
    p(f"'{ys}' {a + b} {{x}} {{{x}}}")
    p(f"{if a { "{" } else { f"<{n}>" }}|{g("}")}")
    p(f"{ {n}}")
    0
}
"#;
    let with = r#"u8 f() {
    p(f"'{ ys }' { a + b } {{x}} {{{ x }}}")
    p(f"{ if a { "{" } else { f"<{ n }>" } }|{ g("}") }")
    p(f"{ {n} }")
    0
}
"#;
    for (spaces, expected) in [(false, without), (true, with)] {
        let rule = RuleConfig { name: "f-string-spacing", options: vec![("spaces", OptionValue::Bool(spaces))] };
        // wide enough to keep the lines
        let config = Config { rules: vec![rule], ..Config::default() };
        for text in [src, without, with] {
            assert_eq!(format(text, &config).unwrap(), expected);
        }
    }
}

/// Nothing may follow a format, so `spaces` keeps braces with a format; f-strings inside them are changed.
#[test]
fn f_string_spacing_of_formats() {
    let src = "u8 f() {\n    p(f\"{n:>6}{ n :x}{f\"{n}\":>6}\")\n    0\n}\n";
    assert_eq!(fmt_rule(src, "f-string-spacing", &[]), src.replace("{ n :x}", "{n:x}"));
    let spaced = fmt_rule(src, "f-string-spacing", &[("spaces", OptionValue::Bool(true))]);
    assert_eq!(spaced, src.replace("{n}", "{ n }"));
}

/// An item starts with its attributes, also with those of several lines.
#[test]
fn blank_lines_before_attributes() {
    let src = "u8 f() {\n    0\n}\n@impl(\n    A,\n    B\n)\n@b\nstruct S(u32 x)\n";
    let expected = "u8 f() {\n    0\n}\n\n@impl(\n    A,\n    B\n)\n@b\nstruct S(u32 x)\n";
    assert_eq!(fmt_rule(src, "blank-lines", &[]), expected);
}

/// The owner's example (2026-12-23), and attributes on several lines.
#[test]
fn attribute_lines_puts_attributes_above_the_item() {
    let cases = [
        ("@readonly @nopanic pub usize f(#char t);\n", "@readonly @nopanic\npub usize f(#char t);\n"),
        ("@copy\n@impl(Eq)\n\nstruct P(u32 x)\n", "@copy @impl(Eq)\nstruct P(u32 x)\n"),
        ("impl P {\n    @pure u32 .x() { 1 }\n}\n", "impl P {\n    @pure\n    u32 .x() { 1 }\n}\n"),
        ("@tls mut u32 count = 0\n", "@tls\nmut u32 count = 0\n"),
        ("impl P { @pure u0 .x() {} }\n", "impl P {\n    @pure\n    u0 .x() {}\n}\n"),
        // parameters, fields and variants keep theirs
        ("@a\nstruct P(@b u32 x, @c u32 y)\n", "@a\nstruct P(@b u32 x, @c u32 y)\n"),
        ("enum E(@b A, @c B)\n", "enum E(@b A, @c B)\n"),
        // `use` takes none
        ("@pure use std.io\n", "@pure use std.io\n"),
    ];
    for (src, expected) in cases {
        assert_eq!(fmt_rule(src, "attribute-lines", &[]), expected);
    }
}

/// Lines of attributes end at the line length (40 here), and an attribute of several lines stands alone.
#[test]
fn attribute_lines_continues_long_lines() {
    let src = "@readonly @nowait @nopanic @noalloc @noescape @pure u32 f() { 1 }\n";
    let expected = "@readonly @nowait @nopanic @noalloc\n@noescape @pure\nu32 f() { 1 }\n";
    assert_eq!(fmt_rule(src, "attribute-lines", &[]), expected);
    let src = "@pure @impl(\n    Eq,\n    Hash\n) @copy struct P(u32 x)\n";
    let expected = "@pure\n@impl(\n    Eq,\n    Hash\n)\n@copy\nstruct P(u32 x)\n";
    assert_eq!(fmt_rule(src, "attribute-lines", &[]), expected);
}

#[test]
fn attribute_lines_keeps_comments_in_place() {
    let src = "/// Docs.\n@pure // why\n@nopanic /* and this */ @noalloc /* f */ u32 f() { 1 }\n// late\n@pure\n// g\nu32 g() { 1 }\n";
    let expected = "/// Docs.\n@pure // why\n@nopanic /* and this */ @noalloc\n/* f */ u32 f() { 1 }\n// late\n@pure\n// g\nu32 g() { 1 }\n";
    assert_eq!(fmt_rule(src, "attribute-lines", &[]), expected);
}

/// One field per line; structs with one field, variants, calls and patterns stay.
#[test]
fn struct_fields_on_lines_of_their_own() {
    let src = "struct A(u8 x)\npub struct Spec[T](@help(\"a, b\") u8 fill, /* z */ [u8; 2] zero, i32 prec: prec > 0) // spec\nenum E(R(u8 a, u8 b))\n";
    let expected = "struct A(u8 x)\n// spec\npub struct Spec[T](\n    @help(\"a, b\") u8 fill,\n    /* z */ [u8; 2] zero,\n    i32 prec: prec > 0\n)\nenum E(R(u8 a, u8 b))\n";
    assert_eq!(fmt_rule(src, "struct-fields", &[]), expected);
    // the parameters of a helper attribute are fields of a struct that is not written
    let attribute = "attr(field) for P a(char c, [char] d)\n";
    assert_eq!(fmt_rule(attribute, "struct-fields", &[]), attribute);
    // a comment moves above the struct, if nothing else belongs there
    let src = "struct P(u8 x, u8 y) // p\n\n@copy\nstruct Q(u8 x, u8 y) // q\n";
    let expected = "// p\nstruct P(\n    u8 x,\n    u8 y\n)\n\n@copy\nstruct Q(\n    u8 x,\n    u8 y\n) // q\n";
    assert_eq!(fmt_rule(src, "struct-fields", &[]), expected);
}

/// Statements get lines of their own.
#[test]
fn block_lines_of_statements() {
    let src = "u32 f(u32 n) {\n    if n <= 1 { return 1 } // small\n    if a { b() } else if c { } else { d() }\n    for x in xs { s += x }\n    while a { b() }\n    loop { break }\n    lock m as v { v = 1 }\n    if a { b() } else return 2\n    n\n}\n";
    let expected = "u32 f(u32 n) {\n    // small\n    if n <= 1 {\n        return 1\n    }\n    if a {\n        b()\n    } else if c { } else {\n        d()\n    }\n    for x in xs {\n        s += x\n    }\n    while a {\n        b()\n    }\n    loop {\n        break\n    }\n    lock m as v {\n        v = 1\n    }\n    if a {\n        b()\n    } else return 2\n    n\n}\n";
    assert_eq!(fmt_rule(src, "block-lines", &[]), expected);
}

/// A comment after a statement on one line moves above it, unless the comment continues on the next line.
#[test]
fn block_lines_keep_comments_with_the_statement() {
    let src = "u0 f() {\n    a()\n\n    // one\n    if a { b() } else { c() } // two\n    for x in y { lock x as v { d() } }   // three\n}\n";
    let expected = "u0 f() {\n    a()\n\n    // one\n    // two\n    if a {\n        b()\n    } else {\n        c()\n    }\n    // three\n    for x in y {\n        lock x as v {\n            d()\n        }\n    }\n}\n";
    assert_eq!(fmt_rule(src, "block-lines", &[]), expected);
    let src = "u0 f() {\n    if a { b() } // one\n                 // two\n    if a {} // empty\n}\n";
    let expected = "u0 f() {\n    if a {\n        b()\n    } // one\n    // two\n    if a {} // empty\n}\n";
    assert_eq!(fmt_rule(src, "block-lines", &[]), expected);
}

/// What follows a statement on its line starts a line.
#[test]
fn block_lines_end_the_statement() {
    let src = "u0 f() {\n    if a { b() } c()\n}\n";
    let expected = "u0 f() {\n    if a {\n        b()\n    }\n    c()\n}\n";
    assert_eq!(fmt_rule(src, "block-lines", &[]), expected);
}

/// The last statement of a block is a statement too if nobody uses the value of the block.
#[test]
fn block_lines_at_the_end_of_blocks() {
    let src = "u0 f() {\n    for x in xs { if x > 0 { g(x) } }\n    match e {\n        A => { if a { b() } },\n        B => if a { b() },\n    }\n    if a { b() }\n}\n";
    let expected = "u0 f() {\n    for x in xs {\n        if x > 0 {\n            g(x)\n        }\n    }\n    match e {\n        A => {\n            if a {\n                b()\n            }\n        },\n        B => if a { b() },\n    }\n    if a {\n        b()\n    }\n}\n";
    assert_eq!(fmt_rule(src, "block-lines", &[]), expected);
}

/// At the end of a function with a result, a `loop` and an `if` without `else` that returns have no value.
#[test]
fn block_lines_at_the_end_of_a_function() {
    let src = "u32 f() { loop { if a { return 1 } } }\nu32 g() {\n    if a { return 1 }\n}\n";
    let expected = "u32 f() {\n    loop {\n        if a {\n            return 1\n        }\n    }\n}\nu32 g() {\n    if a {\n        return 1\n    }\n}\n";
    assert_eq!(fmt_rule(src, "block-lines", &[]), expected);
    let optional = "?u32 f() {\n    if a { 1 }\n}\n";
    assert_eq!(fmt_rule(optional, "block-lines", &[]), optional);
}

/// Values, and the blocks of `catch`, `unsafe`, `match` arms and lambdas, stay on their line.
#[test]
fn block_lines_leaves_values() {
    let src = "u32 f(u32 a, u32 b) {\n    x := if a > b { a } else { b }\n    y := for i in 0..3 { i * i }\n    z := g() catch { return 1 }\n    h(if a > b { 1 } else { 2 })\n    unsafe { free(p) }\n    match a { 1 => { b() }, _ => {} }\n    k((v) => { if v { 1 } else { 2 } })\n    if x > y { x } else { z }\n}\n";
    assert_eq!(fmt_rule(src, "block-lines", &[]), src);
}
