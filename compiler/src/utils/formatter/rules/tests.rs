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
                (OptionKind::Choice(names), OptionValue::Choice(name)) => names.contains(&name),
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
    let src = "u8 f(E e) {\n    if a { b() }\n    c()\n    if a {\n        b()\n    } else {\n        c()\n    }\n\n    match e {\n        E::A => {\n            b()\n        },\n        E::B => c(),\n    }\n}\n";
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

/// `src` with the rule `block-spacing`; formatting again changes nothing.
#[track_caller]
fn spaced(src: &str) -> String {
    let out = fmt_rule(src, "block-spacing", &[]);
    assert_eq!(fmt_rule(&out, "block-spacing", &[]), out);
    out
}

/// Items of several lines have a blank line on both sides, whichever comes first; items on one line stay together.
#[test]
fn block_spacing_between_items() {
    let long = [
        "u32 f(u1 b) {\n    1\n}\n",
        "struct P(\n    u32 x,\n    u32 y,\n)\n",
        "enum E(\n    A,\n    B,\n)\n",
        "u32 X = f(\n    1,\n    2,\n)\n",
        "u32 g(\n    u32 x,\n) => x\n",
        "// c\n@pure\n// d\nu32 h() {\n    1\n}\n",
    ];
    for item in long {
        for short in ["u32 a() => 1\n", "ext u64 as Meters\n", "// c\nu32 A = 1\n", "@pure\nu32 a() => 1\n"] {
            assert_eq!(spaced(&format!("{short}{item}")), format!("{short}\n{item}"));
            assert_eq!(spaced(&format!("{item}{short}")), format!("{item}\n{short}"));
            assert_eq!(spaced(&format!("{short}{short}")), format!("{short}{short}"));
        }
        assert_eq!(spaced(&format!("{item}{item}")), format!("{item}\n{item}"));
        assert_eq!(spaced(&format!("use std.io\n{item}use std.fs\n")), format!("use std.io\n\n{item}\nuse std.fs\n"));
    }
}

/// An item starts with its attributes, also with those of several lines.
#[test]
fn blank_lines_before_attributes() {
    let src = "u8 f() {\n    0\n}\n@impl(\n    A,\n    B\n)\n@b\nstruct S(u32 x)\n";
    let expected = "u8 f() {\n    0\n}\n\n@impl(\n    A,\n    B\n)\n@b\nstruct S(u32 x)\n";
    assert_eq!(fmt_rule(src, "blank-lines", &[]), expected);
}

/// The same inside of an `impl`, without blank lines at its edges.
#[test]
fn block_spacing_between_methods() {
    let src = "impl P {\n    u32 .a() => 1\n    // b\n    u32 .b() {\n        1\n    }\n    u32 .c() => 2\n    u32 .d() => 3\n    u32 .e() {\n        1\n    }\n}\nu32 X = 1\n";
    let expected = "impl P {\n    u32 .a() => 1\n\n    // b\n    u32 .b() {\n        1\n    }\n\n    u32 .c() => 2\n    u32 .d() => 3\n\n    u32 .e() {\n        1\n    }\n}\n\nu32 X = 1\n";
    assert_eq!(spaced(src), expected);
}

/// An item that only the line length (40 here) breaks counts as one of several lines, too.
#[test]
fn block_spacing_around_broken_lines() {
    let src = "u32 A = 1\nu32 function(u32 first, u32 second, u32 third) => 1\nu32 B = 1\n";
    let expected = "u32 A = 1\n\nu32 function(\n    u32 first,\n    u32 second,\n    u32 third\n) => 1\n\nu32 B = 1\n";
    assert_eq!(spaced(src), expected);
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

const ARROW: &[(&str, OptionValue)] = &[("style", OptionValue::Choice("arrow"))];

/// `src` with the rule `short-functions` in the style `arrow`; formatting again changes nothing.
#[track_caller]
fn with_arrows(src: &str) -> String {
    let out = fmt_rule(src, "short-functions", ARROW);
    assert_eq!(fmt_rule(&out, "short-functions", ARROW), out);
    out
}

/// By default, bodies get lines of their own; empty ones, lambdas and functions written with `=>` stay.
#[test]
fn short_functions_as_blocks() {
    let src = "S f() { S(32, g(), -1) } // f\nu0 g() { }\nu32 h() => 1\nu0 i() { a(); b() }\nimpl P { u32 .x() ensure x > 0 { this.x } }\nu32 k() {\n    f := (u32 v) => { v }\n    f(1)\n}\n";
    let expected = "// f\nS f() {\n    S(32, g(), -1)\n}\nu0 g() { }\nu32 h() => 1\nu0 i() {\n    a();\n    b()\n}\nimpl P {\n    u32 .x() ensure x > 0 {\n        this.x\n    }\n}\nu32 k() {\n    f := (u32 v) => { v }\n    f(1)\n}\n";
    assert_eq!(fmt_rule(src, "short-functions", &[]), expected);
    assert_eq!(fmt_rule(expected, "short-functions", &[]), expected);
}

#[test]
fn short_functions_with_arrows() {
    for (src, expected) in [
        ("S f() { S(32, g(), -1) } // f\n", "S f() => S(32, g(), -1) // f\n"),
        ("u32 f()\n{\n    1\n}\n", "u32 f() => 1\n"),
        ("u32 f() {\n    1\n}\n*u32 g() { new 2 }\n", "u32 f() => 1\n*u32 g() => new 2\n"),
        ("impl P { u32 .x() { this.x } }\n", "impl P { u32 .x() => this.x }\n"),
        ("u32 f() { some_function(12) } // a comment\n", "// a comment\nu32 f() => some_function(12)\n"),
        // too long with `=>`: the function gets a line of its own
        ("impl Shape for Point { u32 .x() { this.x } }\n", "impl Shape for Point {\n    u32 .x() => this.x\n}\n"),
        ("trait T {\n    // d\n    u32 .x() { 1 }\n    u0 .y()\n}\n", "trait T {\n    // d\n    u32 .x() => 1\n    u0 .y()\n}\n"),
        ("u32 f() !E { if c { g()! } else { 2 } }\n", "u32 f() !E => if c { g()! } else { 2 }\n"),
        ("u32 f(u32 x) ensure f > x { x + 1 }\n", "u32 f(u32 x) ensure f > x => x + 1\n"),
        ("u32 f(u32 n) decreases n { n }\n", "u32 f(u32 n) decreases n => n\n"),
        ("@pure\nu32 f() { g(x) }\n", "@pure\nu32 f() => g(x)\n"),
        ("never f() { rt::exit(1) }\n", "never f() => rt::exit(1)\n"),
        ("i32 f(i32 x) { unsafe abs(x) }\n", "i32 f(i32 x) => unsafe abs(x)\n"),
        ("fn u32 (u32) f() { x => x }\n", "fn u32 (u32) f() => x => x\n"),
        // the next item starts a line, or it would belong to the expression
        ("u32 f() { 1 }\n&u32 g(&u32 x) { x }\n", "u32 f() => 1\n&u32 g(&u32 x) => x\n"),
        ("u32 f() { a }\n[u32] g() { b }\n(u32, u32) h() { c }\n", "u32 f() => a\n[u32] g() => b\n(u32, u32) h() => c\n"),
    ] {
        assert_eq!(with_arrows(src), expected);
    }
}

/// With `arrow`, bodies that are statements or several, that have comments or that do not fit stay blocks.
#[test]
fn short_functions_that_stay_blocks() {
    for (head, body) in [
        ("u32 f()", "return 1"),
        ("u32 f()", "g(); 1"),
        ("u32 f()", "{ 1 }"),
        ("u32 f()", "unsafe { g() }"),
        ("u32 f() !E", "oof::E"),
        ("u0 f()", "g(x)"),
        ("u0 f() !E", "g(x)!"),
        ("u0 f()", "x = 1"),
        ("u0 f()", "discard g()"),
        ("u0 f()", "if a { b() }"),
        ("u0 f()", "for x in xs { g(x) }"),
        ("u0 f()", "match a { 1 => b(), _ => c() }"),
        ("u32 f()", "1 /* one */"),
        ("u32 function(u32 number)", "number + 1234"),
    ] {
        let lines = body.replace("; ", ";\n    ");
        let expected = format!("{head} {{\n    {lines}\n}}\n");
        assert_eq!(with_arrows(&format!("{head} {{ {body} }}\n")), expected);
    }
    assert_eq!(with_arrows("u32 f(\n    u32 x\n) { x }\n"), "u32 f(\n    u32 x\n) {\n    x\n}\n");
    assert_eq!(with_arrows("u0 f() { }\nu32 g() {\n    // why\n    1\n}\n"), "u0 f() { }\nu32 g() {\n    // why\n    1\n}\n");
}

/// A function without a value cannot have an arrow (D-2026-12-25w): `arrow` gives it braces, `block` leaves it alone.
#[test]
fn short_functions_without_a_value() {
    for (src, expected) in [
        ("u0 f() => g(x) // f\nu32 h() => 1\n", "// f\nu0 f() {\n    g(x)\n}\nu32 h() => 1\n"),
        ("u0 f() => g();\nu0 h() => k()\n", "u0 f() {\n    g();\n}\nu0 h() {\n    k()\n}\n"),
        ("u0 f()\n    => g(x)\n", "u0 f() {\n    g(x)\n}\n"),
        ("u0 f() !E => g()!\n", "u0 f() !E {\n    g()!\n}\n"),
        (
            "impl P { u0 mut.add(u32 n) => this.x += n }\n",
            "impl P {\n    u0 mut.add(u32 n) {\n        this.x += n\n    }\n}\n",
        ),
        ("trait T {\n    // d\n    u0 .x() => y()\n}\n", "trait T {\n    // d\n    u0 .x() {\n        y()\n    }\n}\n"),
    ] {
        assert_eq!(with_arrows(src), expected);
    }
    assert_eq!(fmt_rule("u0 f() => g(x)\n", "short-functions", &[]), "u0 f() => g(x)\n");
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

/// What follows a statement or a function on its line starts a line.
#[test]
fn block_lines_end_the_statement() {
    let src = "u0 f() {\n    if a { b() } c()\n}\n";
    let expected = "u0 f() {\n    if a {\n        b()\n    }\n    c()\n}\n";
    assert_eq!(fmt_rule(src, "block-lines", &[]), expected);
    let src = "impl P { u32 .f() { 1 } u32 .g() => 2 }\n";
    let expected = "impl P {\n    u32 .f() {\n        1\n    }\n    u32 .g() => 2\n}\n";
    assert_eq!(fmt_rule(src, "short-functions", &[]), expected);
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

/// All rules together on the owner's examples.
#[test]
fn default_rules_together() {
    let src = "@pure Layout layout(usize width, usize len, Spec spec) {\n    if width <= len { return Layout(0, 0, 0, spec.fill) }\n    pad := width - len\n    Layout(pad, 0, 0, spec.fill)\n}\nstruct Spec(u8 fill, u8 align)\nSpec default_spec() { Spec(32, 0) }\n";
    let expected = "@pure\nLayout layout(usize width, usize len, Spec spec) {\n    if width <= len {\n        return Layout(0, 0, 0, spec.fill)\n    }\n\n    pad := width - len\n    Layout(pad, 0, 0, spec.fill)\n}\n\nstruct Spec(\n    u8 fill,\n    u8 align,\n)\n\nSpec default_spec() {\n    Spec(32, 0)\n}\n";
    let out = format(src, &Config::default()).unwrap();
    assert_eq!(out, expected);
    assert_eq!(format(&out, &Config::default()).unwrap(), out);
}
