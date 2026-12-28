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
    assert_eq!(default_rules(), vec![RuleConfig::new(rule("trailing-comma").unwrap())]);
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
