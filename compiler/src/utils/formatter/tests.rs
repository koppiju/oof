//! Tests of the formatter: layout, comments in odd places, idempotence and token preservation on the liboof
//! sources.

use super::*;

/// `src` formatted with the default configuration (panics on errors).
fn fmt(src: &str) -> String {
    fmt_with(src, &Config::default())
}

fn fmt_with(src: &str, config: &Config) -> String {
    let out = format(src, config).unwrap_or_else(|e| panic!("{e:?} in\n{src}"));
    let again = format(&out, config).unwrap_or_else(|e| panic!("{e:?} in the formatted\n{out}"));
    assert_eq!(again, out, "formatting is not idempotent");
    out
}

#[test]
fn indents_blocks_and_normalizes_spacing() {
    let src = "u8 main(){\nx:=1+2*3\n  if x==7 {return  0}\n      y := [1,2 , 3]\nfoo( x,y )\n0\n}\n";
    let expected = "u8 main() {\n    x := 1 + 2 * 3\n    if x == 7 { return 0 }\n    y := [1, 2, 3]\n    foo(x, y)\n    0\n}\n";
    assert_eq!(fmt(src), expected);
}

#[test]
fn texts_over_several_lines_stay_as_they_are() {
    let src = "u8 main() {\nx := \"\"\"\n  a  \n\n    b(\n  \"\"\"\n   f( r#\"\"\"\n {\n \"\"\"#,1 )\n0\n}\n";
    let expected =
        "u8 main() {\n    x := \"\"\"\n  a  \n\n    b(\n  \"\"\"\n    f(r#\"\"\"\n {\n \"\"\"#, 1)\n    0\n}\n";
    assert_eq!(fmt(src), expected);
    // a block with such a text has several lines
    assert_eq!(fmt("u8 f() { g(\"\"\"\n    a\n    \"\"\") }\n"), "u8 f() {\n    g(\"\"\"\n    a\n    \"\"\")\n}\n");
    // long lines of the text do not break the call, long lines of code do; the holes keep their rule
    let config = Config { line_length: 30, ..Config::default() };
    let long = format!("u8 f() {{\n    g(1, f\"\"\"\n        {} {{x}}\n        \"\"\", 2)\n}}\n", "a".repeat(40));
    assert_eq!(fmt_with(&long.replace("{x}", "{ x }"), &config), long);
    let after = "u8 f() {\n    g(\"\"\"\n        \"\"\", h(aaaaaaaaaaaa, bbbbbbbbbb))\n}\n";
    let broken = "u8 f() {\n    g(\"\"\"\n        \"\"\", h(\n        aaaaaaaaaaaa,\n        bbbbbbbbbb,\n    ))\n}\n";
    assert_eq!(fmt_with(after, &config), broken);
}

#[test]
fn prefix_operators_keep_no_space() {
    let src = "u8 f(&Self other, i32 a) {\n    x := -a * -1\n    y := !this.eq(*other) && &mut z != none\n    0\n}\n";
    assert_eq!(fmt(src), src);
    assert_eq!(fmt("u8 f() {\n    x := - 1\n    0\n}\n"), "u8 f() {\n    x := -1\n    0\n}\n");
    let types = "sync *mut Config config = make()\n\nu0 f(&sync usize a, Box[sync &u8] b) {\n    sync *u8 c = a\n}\n";
    assert_eq!(fmt(types), types);
}

#[test]
fn declarations_are_broken_without_a_body() {
    let config = Config { line_length: 40, ..Config::default() };
    assert_eq!(break_declaration("u32 f(u32 x: x > 10)", &config), "u32 f(u32 x: x > 10)");
    let long = "u32 f(u32 first: first > 10, u32 second = 1) !E ensure f > 0";
    let expected = "u32 f(\n    u32 first: first > 10,\n    u32 second = 1,\n) !E ensure f > 0";
    assert_eq!(break_declaration(long, &config), expected);
}

#[test]
fn default_values_have_spaces_around_the_equals_sign() {
    let src = "u32 f(u32 a=1,?u32 b: b!=0=none , []char s=\",\") { a }\nstruct P(pub u32 x=0, u32 y : y>0 =1)\nenum E(R(u32 w=2), D)\n";
    let expected = "u32 f(u32 a = 1, ?u32 b: b != 0 = none, []char s = \",\") { a }\nstruct P(pub u32 x = 0, u32 y: y > 0 = 1)\nenum E(R(u32 w = 2), D)\n";
    assert_eq!(fmt(src), expected);
    assert_eq!(fmt(expected), expected);
}

#[test]
fn keeps_method_declarations_and_postfix_operators() {
    let src = "trait Eq {\n    u1 .eq(&Self other)\n    u1 .ne(&Self other) { !this.eq(other) }\n}\n\nu8 g() !E {\n    x := f()!\n    0\n}\n";
    assert_eq!(fmt(src), src);
}

/// D-2026-12-13c: chained `catch`es stay on their line.
#[test]
fn keeps_chained_catches_on_one_line() {
    let src = "u32 f(&mut Ts ts) !E {\n    parse_call(ts)  catch parse_id(ts) catch   parse_number(ts)!\n}\n";
    let expected = "u32 f(&mut Ts ts) !E {\n    parse_call(ts) catch parse_id(ts) catch parse_number(ts)!\n}\n";
    assert_eq!(fmt(src), expected);
    let src = "u8 f() {\n    x := a() catch e { b(e) } catch 0\n    x\n}\n";
    assert_eq!(fmt(src), src);
}

/// Optional chains stay as written, also after calls that can fail and over several lines.
#[test]
fn keeps_optional_chains() {
    let src = "u8 f(&Req r) {\n    data := r.json()?.get(\"data\")?.to_str() else { return 1 }\n    name := r.user(1)\n        \
               ?.profile()\n        ?->into_name() else \"\".copy()\n    0\n}\n";
    assert_eq!(fmt(src), src);
    assert_eq!(fmt("u8 f() {\n    x := g()?.h()  else  0\n    x\n}\n"), "u8 f() {\n    x := g()?.h() else 0\n    x\n}\n");
}

/// D-2026-12-13d: an `else` branch without braces is kept as written, also after a multi-line block.
#[test]
fn keeps_else_without_braces() {
    let src = "u32 f(u1 c) !E {\n    if c { } else oof::Missing\n    x := if c { 1 } else 2\n    if c {\n        g()\n    } else return x\n    x\n}\n";
    assert_eq!(fmt(src), src);
    let src = "u32 f(u1 c) {\n    if c {g()}   else   return 1\n    0\n}\n";
    assert_eq!(fmt(src), "u32 f(u1 c) {\n    if c { g() } else return 1\n    0\n}\n");
}

#[test]
fn one_statement_per_line() {
    let src = "u8 main() { a := 1; b := 2; 0 }\n";
    assert_eq!(fmt(src), "u8 main() {\n    a := 1;\n    b := 2;\n    0\n}\n");
}

#[test]
fn collapses_blank_lines_and_trims_them_inside_brackets() {
    let src = "\n\nu8 main() {\n\n    a := 1\n\n\n\n    0\n\n}\n\n\n\nu8 f() { 0 }\n\n";
    assert_eq!(fmt(src), "u8 main() {\n    a := 1\n\n    0\n}\n\nu8 f() { 0 }\n");
}

#[test]
fn comments_in_odd_places() {
    let src = "// header\n\n/* block */ u8 main( /* none */ ) { // after the brace\n    a := 1 /* inline */ + 2   // aligned\n        // own line\n    f(a, // first\n      b)\n    /* before the end */\n    0\n    // last\n}\n// end\n";
    let expected = "// header\n\n/* block */ u8 main( /* none */ ) { // after the brace\n    a := 1 /* inline */ + 2   // aligned\n    // own line\n    f(a, // first\n        b)\n    /* before the end */\n    0\n    // last\n}\n// end\n";
    assert_eq!(fmt(src), expected);
}

#[test]
fn multi_line_block_comments_are_kept_verbatim() {
    let src = "u8 main() {\n    /* one\n  two */\n    0\n}\n";
    assert_eq!(fmt(src), src);
}

#[test]
fn breaks_long_argument_and_parameter_lists() {
    let config = Config { line_length: 30, indent: 4, rules: vec![] };
    let src = "u8 function(u32 first, u32 second) {\n    call(first, second, first + second)\n}\n";
    let expected = "u8 function(\n    u32 first,\n    u32 second\n) {\n    call(\n        first,\n        second,\n        first + second\n    )\n}\n";
    assert_eq!(fmt_with(src, &config), expected);
}

#[test]
fn breaks_long_conditions_at_operators() {
    let config = Config { line_length: 30, indent: 2, rules: vec![] };
    let src = "u8 f() {\n  if (alpha && beta || gamma && delta) { 0 } else { 1 }\n}\n";
    let expected = "u8 f() {\n  if (\n    alpha && beta\n    || gamma && delta\n  ) { 0 } else { 1 }\n}\n";
    assert_eq!(fmt_with(src, &config), expected);
}

#[test]
fn nested_brackets_indent_once_per_line() {
    let src = "u8 main() {\n    f(g(\n        1,\n        2,\n    ))\n    0\n}\n";
    assert_eq!(fmt(src), src);
}

#[test]
fn field_lists_keep_their_layout() {
    let src = "@copy\npub enum HeapErr(\n    /// No memory is left.\n    OutOfMemory,\n)\n\nstruct Point(u32 x, u32 y)\n";
    assert_eq!(fmt(src), src);
}

#[test]
fn refuses_syntax_errors() {
    assert!(matches!(format("u8 main() {", &Config::default()), Err(FormatError::Syntax { .. })));
    assert!(matches!(format("u8 main() { \"open }\n", &Config::default()), Err(FormatError::Syntax { .. })));
}

/// Files without any code, as an editor saves them right after they are created.
#[test]
fn modules_without_code() {
    let every_rule = Config { rules: rules::RULES.iter().map(RuleConfig::new).collect(), ..Config::default() };
    for (src, expected) in [("", ""), ("\n \n", ""), ("// later\n\n\n", "// later\n"), ("//! a\n\n// b", "//! a\n\n// b\n")] {
        assert_eq!(fmt_with(src, &every_rule), expected, "{src:?}");
    }
}

/// The `.oof` files below `dir`, recursively.
fn oof_files(dir: &std::path::Path) -> Vec<std::path::PathBuf> {
    let mut files = Vec::new();
    for entry in std::fs::read_dir(dir).unwrap().flatten() {
        let path = entry.path();
        if path.is_dir() {
            files.extend(oof_files(&path));
        } else if path.extension().is_some_and(|e| e == "oof") {
            files.push(path);
        }
    }
    files.sort();
    files
}

/// Every module of liboof formats with every rule (the self-check compares the tokens) and is a fixpoint after one
/// round.
#[test]
fn liboof_keeps_its_tokens_and_formats_idempotently() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../liboof");
    let files = oof_files(&root);
    assert!(files.len() > 20, "liboof not found at {}", root.display());
    let every_rule = Config { rules: rules::RULES.iter().map(RuleConfig::new).collect(), ..Config::default() };
    for path in files {
        let src = std::fs::read_to_string(&path).unwrap();
        let out = format(&src, &every_rule).unwrap_or_else(|e| panic!("{}: {e:?}", path.display()));
        let again = format(&out, &every_rule).unwrap();
        assert_eq!(again, out, "{} is not formatted idempotently", path.display());
    }
}

/// The `oof` code blocks of the markdown files below `dir`, whatever other words follow `oof` in the info string, with
/// the lines that the page hides (`# `).
fn book_examples(dir: &std::path::Path) -> Vec<(std::path::PathBuf, String)> {
    let mut examples = Vec::new();
    for entry in std::fs::read_dir(dir).unwrap().flatten() {
        let path = entry.path();
        if path.is_dir() {
            examples.extend(book_examples(&path));
        } else if path.extension().is_some_and(|e| e == "md") {
            let text = std::fs::read_to_string(&path).unwrap();
            for block in text.split("```oof").skip(1) {
                let (words, block) = block.split_once('\n').unwrap_or_default();
                assert!(words.is_empty() || words.starts_with(','), "an info string in {}: oof{words}", path.display());
                let code = block.split("```").next().unwrap_or_default();
                let shown = |line: &str| line.trim_start().strip_prefix("# ").unwrap_or(line).to_string() + "\n";
                examples.push((path.clone(), code.lines().map(shown).collect()));
            }
        }
    }
    examples
}

/// Every example of the language reference that parses formats with its tokens kept, idempotently.
#[test]
fn book_examples_keep_their_tokens() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../docs/language-reference/src");
    let examples = book_examples(&root);
    assert!(examples.len() > 300, "too few examples below {}", root.display());
    let mut formatted = 0;
    for (path, code) in examples {
        match format(&code, &Config::default()) {
            Ok(out) => {
                assert_eq!(format(&out, &Config::default()).unwrap(), out, "an example in {}", path.display());
                formatted += 1;
            }
            Err(FormatError::Syntax { .. }) => {}
            Err(e) => panic!("an example in {}: {e:?}\n{code}", path.display()),
        }
    }
    assert!(formatted > 150, "only {formatted} examples parse");
}

/// D-2026-12-22c: bodies `=> e` stay on their line, with spaces around the arrow.
#[test]
fn keeps_arrow_bodies() {
    let src = "f32 div(f32 a, f32 b) => a / b\n\nu8 main() {\n    mut i := 0u32\n    while i < 3 => i += 1\n    \
               x := if i > 2 => 1 else => 2\n    0\n}\n";
    assert_eq!(fmt(src), src);
    assert_eq!(fmt("u32 f(u32 x)=>x+1\n"), "u32 f(u32 x) => x + 1\n");
}
