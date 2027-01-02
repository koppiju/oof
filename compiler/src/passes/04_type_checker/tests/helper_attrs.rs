//! Helper attributes of generators (D239): `attr(targets) for Trait name(params)` and their uses.

use super::*;
use crate::datastructures::types::annotations::{AttrValue, HelperSite, HelperTarget};

/// A generator of `Parser` with helper attributes for fields, the struct and parameters.
const LIB: &str = "use std.meta::{Code, Struct}\n\
                   trait Parser { u32 count(); }\n\
                   @implements(Parser) Code derive_parser(&Struct s) { Code::empty() }\n\
                   attr(field) for Parser arg(?char short, [char] help, u32 level)\n\
                   attr(struct) for Parser about([char] text)\n\
                   attr(param, fn) for Parser hidden()\n";

/// `src` after `LIB`, with `main`; the uses must check without errors.
#[track_caller]
fn uses(src: &str) -> Vec<crate::datastructures::types::annotations::HelperUse> {
    let src = format!("{LIB}{src}\nu8 main() {{ 0 }}");
    let mut diags = Diags::default();
    let program = load_source(&src, &mut diags);
    let typed = check_program(&program, &mut diags);
    let errors: Vec<&String> = diags.errors().map(|d| &d.msg).collect();
    assert!(errors.is_empty(), "unexpected errors: {errors:#?}\nin:\n{src}");
    typed.annotations.helper_uses
}

#[track_caller]
fn lib_err(src: &str, needle: &str) {
    err(&format!("{LIB}{src}\nu8 main() {{ 0 }}"), needle);
}

#[test]
fn uses_are_checked_and_recorded_with_their_values() {
    let found = uses(
        "@impl(Parser) @about(\"a tool\")\n\
         struct Opts(@arg('v', \"talk more\", 2) u1 verbose, @arg(help = \"output\", level = 1) [char] out)\n\
         impl Opts { @hidden u0 .f(@hidden u32 x) {} }",
    );
    assert_eq!(found.len(), 5, "{found:#?}");
    let args: Vec<&Vec<AttrValue>> = found.iter().map(|u| &u.args).collect();
    assert!(args.contains(&&vec![AttrValue::Text("a tool".into())]));
    let verbose = vec![
        AttrValue::Some(Box::new(AttrValue::Char(b'v'))),
        AttrValue::Text("talk more".into()),
        AttrValue::Int(2),
    ];
    assert!(args.contains(&&verbose), "{args:#?}");
    let out = vec![AttrValue::None, AttrValue::Text("output".into()), AttrValue::Int(1)];
    assert!(args.contains(&&out), "{args:#?}");
    assert!(found.iter().any(|u| matches!(u.site, HelperSite::Param(_, 0))));
}

/// The values of variants take the attributes of fields.
#[test]
fn uses_on_the_values_of_variants_are_checked_and_recorded() {
    let lib = "use std.meta::{Enum}\ntrait Command { u32 count(); }\n\
               @implements(Command) Code derive_command(&Enum e) { Code::empty() }\n\
               attr(field) for Command opt([char] help)\nattr(variant) for Command name([char] text)\n";
    let found = uses(&format!(
        "{lib}@impl(Command) enum Cmd(@name(\"a\") Add(@opt(help = \"file\") [char] file, u1 x), Copy(u1, @opt(\"to\") [char]))"
    ));
    let on_values: Vec<(usize, &AttrValue)> = found
        .iter()
        .filter_map(|u| match u.site {
            HelperSite::Payload(_, i) => Some((i, &u.args[0])),
            _ => None,
        })
        .collect();
    assert_eq!(on_values, [(0, &AttrValue::Text("file".into())), (1, &AttrValue::Text("to".into()))]);
    assert_eq!(found.len(), 3, "{found:#?}");
    let command = |variant: &str| format!("{lib}@impl(Command) enum Cmd({variant})");
    lib_err(&command("Add(@name(\"a\") [char] file)"), "`@name` cannot be written on fields");
    lib_err(&command("Add(@optt(\"a\") [char])"), "unknown attribute `@optt` [hint: did you mean `@opt`?");
    lib_err(&command("Add(@nopanic [char] file)"), "`@nopanic` cannot be written on fields");
    lib_err("enum Cmd(Add(@arg(\"a\") [char] file))", "`@arg` needs `@impl(Parser)`");
}

#[test]
fn declarations_are_checked() {
    lib_err("attr(feld) for Parser x()", "unknown target `feld` [a helper attribute may be written on");
    lib_err("attr(field, field) for Parser x()", "the target `field` is listed twice");
    lib_err("attr() for Parser x()", "`@x` can be written nowhere");
    lib_err("trait Q { u32 n(); }\nattr(field) for Q x()", "the trait `Q` has no generator");
    lib_err("attr(field) for Parser copy()", "`@copy` is an attribute of the language");
    lib_err("attr(field) for Parser arg()", "`@arg` is declared twice for `Parser`");
    lib_err("attr(field) for Parser x(u32 a, u32 a)", "the parameter `a` is declared twice");
    lib_err("attr(field) for Parser x(&u32 a)", "a helper attribute cannot take a `&u32`");
    lib_err("attr(field) for Nope x()", "cannot find trait `Nope`");
    assert!(HelperTarget::from_keyword("variant") == Some(HelperTarget::Variant));
}

#[test]
fn an_attribute_for_several_traits_works_with_each_of_them() {
    let lib = "trait Writer { u32 size(); }\n@implements(Writer) Code derive_writer(&Struct s) { Code::empty() }\n\
               attr(field) for Parser, Writer key([char] name)\n";
    for traits in ["Parser", "Writer", "Parser, Writer"] {
        assert_eq!(uses(&format!("{lib}@impl({traits}) struct S(@key(\"x\") u1 v)")).len(), 1);
    }
    lib_err(&format!("{lib}struct S(@key(\"x\") u1 v)"), "`@key` needs `@impl(Parser)` or `@impl(Writer)`");
    lib_err(&format!("{lib}attr(field) for Writer key()"), "`@key` is declared twice for `Writer`");
    lib_err("attr(field) for Parser, Parser key()", "the trait `Parser` is listed twice");
}

#[test]
fn arguments_left_out_have_the_default_value() {
    let lib = "attr(field) for Parser key(u1 skip = false, [char] name = \"-\", ?u1 sure, u32 n = 3)\n";
    let args = |args: &str| uses(&format!("{lib}@impl(Parser) struct S(@key{args} u1 v)")).remove(0).args;
    let (yes, no) = (AttrValue::Bool(true), AttrValue::Bool(false));
    let dash = AttrValue::Text("-".into());
    assert_eq!(args(""), [no.clone(), dash.clone(), AttrValue::None, AttrValue::Int(3)]);
    // a name alone is `true`
    assert_eq!(args("(skip, n = 4)"), [yes.clone(), dash.clone(), AttrValue::None, AttrValue::Int(4)]);
    assert_eq!(args("(false, sure)"), [no, dash, AttrValue::Some(Box::new(yes)), AttrValue::Int(3)]);
    let wrong = |args: &str, needle: &str| lib_err(&format!("{lib}@impl(Parser) struct S(@key{args} u1 v)"), needle);
    wrong("(name)", "`name` takes a `[char]` constant [a name without a value is short for `name = true`");
    wrong("(skp)", "`@key` has no parameter `skp`");
    wrong("(skip, skip = true)", "the parameter `skip` is given twice");
    wrong("(skip, \"x\")", "a positional argument after a named one");
    lib_err("attr(field) for Parser key(u32 n = \"x\")", "the default value of `n` must be a `u32` constant");
}

#[test]
fn uses_need_the_request_of_the_trait() {
    err_labeled(
        &format!("{LIB}struct Opts(@arg(help = \"h\", level = 1) u1 v)\nu8 main() {{ 0 }}"),
        "`@arg` needs `@impl(Parser)`",
        &["`@arg` is data for the generator of `Parser`", "`Opts` does not request `Parser`"],
    );
    lib_err("@hidden u0 free() {}", "`@hidden` needs `@impl(Parser)`");
}

#[test]
fn uses_are_checked_against_the_declaration() {
    lib_err("@impl(Parser) @arg(help = \"h\", level = 1) struct S(u1 v)", "`@arg` cannot be written on structs");
    lib_err("@impl(Parser) struct S(@argh u1 v)", "unknown attribute `@argh` [hint: did you mean `@arg`?");
    lib_err("@impl(Parser) struct S(@copy u1 v)", "`@copy` cannot be written on fields");
    lib_err("@impl(Parser) struct S(@arg(level = 1) u1 v)", "`@arg` needs `help`");
    lib_err("@impl(Parser) struct S(@arg(help = 3, level = 1) u1 v)", "`help` takes a `[char]` constant");
    lib_err("@impl(Parser) struct S(@arg(help = \"h\", level = -1) u1 v)", "`level` takes a `u32` constant");
    lib_err("@impl(Parser) struct S(@arg(help = \"h\", levl = 1) u1 v)", "`@arg` has no parameter `levl`");
    lib_err("@impl(Parser) struct S(@arg(help = \"h\", 1) u1 v)", "a positional argument after a named one");
    lib_err("@impl(Parser) struct S(@arg(none, \"h\", 1, 2) u1 v)", "`@arg` takes 3 arguments");
    lib_err("@impl(Parser) struct S(@arg(none, \"h\", 1, level = 2) u1 v)", "the parameter `level` is given twice");
    lib_err("@impl(Parser) struct S(@hidden @hidden u1 v)", "`@hidden` cannot be written on fields");
    lib_err("@impl(Parser) struct S(u1 v)\nimpl S { @hidden @hidden u0 .f() {} }", "`@hidden` is written twice here");
}

#[test]
fn variants_and_free_items_take_no_language_attributes() {
    err("enum E(@copy A, B)\nu8 main() { 0 }", "`@copy` cannot be written on enum variants");
    err("u0 f(@tls u32 x) {}\nu8 main() { 0 }", "`@tls` cannot be written on parameters");
    err("struct S(@nope u32 x)\nu8 main() { 0 }", "unknown attribute `@nope`");
}
