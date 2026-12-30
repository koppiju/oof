//! Tests of the formatter: layout, comments in odd places, and idempotence and preservation of the meaning on the
//! sources of the repository.

use super::*;

/// `src` formatted with the rules that keep one-line blocks as they are (panics on errors); the tests in
/// `rules/tests.rs` cover the others.
fn fmt(src: &str) -> String {
    let rules = ["trailing-comma", "block-spacing", "f-string-spacing"].map(|name| RuleConfig::new(rules::rule(name).unwrap()));
    fmt_with(src, &Config { rules: rules.to_vec(), ..Config::default() })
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
    let config = Config { line_length: 30, indent: 4, rules: vec![], ..Config::default() };
    let src = "u8 function(u32 first, u32 second) {\n    call(first, second, first + second)\n}\n";
    let expected = "u8 function(\n    u32 first,\n    u32 second\n) {\n    call(\n        first,\n        second,\n        first + second\n    )\n}\n";
    assert_eq!(fmt_with(src, &config), expected);
}

#[test]
fn breaks_long_conditions_at_operators() {
    let config = Config { line_length: 30, indent: 2, rules: vec![], ..Config::default() };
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
    let [_, every_rule, ..] = configurations();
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

/// The configurations that the sources of the repository are formatted with: the default rules, every rule (with
/// `=>` for short functions), none, the default rules with each `{` on a line of its own, and these with `=>` in a narrow
/// layout.
fn configurations() -> [Config; 5] {
    let mut every_rule: Vec<RuleConfig> = rules::RULES.iter().map(RuleConfig::new).collect();
    let short_functions = every_rule.iter_mut().find(|r| r.name == "short-functions").unwrap();
    short_functions.options = vec![("style", rules::OptionValue::Choice("arrow"))];
    let next_line = Config { brace_style: BraceStyle::NextLine, ..Config::default() };
    let unsorted = every_rule.iter().filter(|r| r.name != "sort-uses").cloned().collect();
    let narrow = Config { line_length: 50, indent: 2, rules: unsorted, ..next_line.clone() };
    [
        Config::default(),
        Config { rules: every_rule, ..Config::default() },
        Config { rules: vec![], ..Config::default() },
        next_line,
        narrow,
    ]
}

/// The parsed module `src` as text, without what formatting changes: positions, and whether a body is written with `=>`.
fn program(src: &str) -> String {
    let text = format!("{:?}", parse_module(src).0).replace("arrow: true", "arrow: false");
    let mut parts = text.split("Span { ");
    let first = parts.next().unwrap_or_default().to_string();
    parts.fold(first, |program, part| program + part.split_once('}').expect("the end of a position").1)
}

/// Formats `src` with every configuration (the self-check compares the tokens and the comments) and checks that
/// it is the same program (up to the order of the `use` statements) and that formatting again changes nothing. Returns
/// whether `src` has no syntax errors.
fn check_configurations(src: &str, origin: &std::path::Path) -> bool {
    for config in configurations() {
        let out = match format(src, &config) {
            Ok(out) => out,
            Err(FormatError::Syntax { .. }) => return false,
            Err(e) => panic!("{}: {e:?}\n{src}", origin.display()),
        };
        let again = format(&out, &config).unwrap_or_else(|e| panic!("{}: {e:?} in\n{out}", origin.display()));
        assert_eq!(again, out, "{} is not formatted idempotently", origin.display());
        let sorted = config.rules.iter().any(|r| r.name == "sort-uses");
        assert!(sorted || program(&out) == program(src), "formatting changes the program {}", origin.display());
    }
    true
}

/// Every source file of the repository (the library, the test programs, the findings of the fuzzer) keeps its meaning and its
/// comments and is a fixpoint after one round, except the few that test syntax errors.
#[test]
fn sources_keep_their_meaning_and_format_idempotently() {
    let repository = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let files: Vec<_> = ["liboof", "compiler", "docs", "tools"].iter().flat_map(|dir| oof_files(&repository.join(dir))).collect();
    let workers = std::thread::available_parallelism().map_or(4, |n| n.get().min(8));
    let formatted: usize = std::thread::scope(|scope| {
        let threads: Vec<_> = (0..workers)
            .map(|k| {
                let files = files.iter().skip(k).step_by(workers);
                let checked = |path: &&std::path::PathBuf| {
                    std::fs::read_to_string(path).is_ok_and(|src| check_configurations(&src, path))
                };
                scope.spawn(move || files.filter(checked).count())
            })
            .collect();
        threads.into_iter().map(|t| t.join().unwrap()).sum()
    });
    assert!(formatted > 1000 && formatted * 100 > files.len() * 95, "only {formatted} of {} files parse", files.len());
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

/// Every example of the books that parses keeps its meaning and its comments and formats idempotently.
#[test]
fn book_examples_keep_their_meaning() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../docs");
    let examples = book_examples(&root);
    assert!(examples.len() > 300, "too few examples below {}", root.display());
    let formatted = examples.iter().filter(|(path, code)| check_configurations(code, path)).count();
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

/// The two brace styles turn into each other; blocks on one line, lambdas and free blocks stay as they are.
#[test]
fn brace_styles() {
    let same = "impl T for A {\n    u32 .t() {\n        this.x\n    }\n}\n\nu32 f(u32 n) ensure f > 0 { // why\n    if n > 2 {\n        g()\n    } else if n > 1 { h() } else {\n        k()\n    }\n    {\n        free()\n    }\n    p := (v) => {\n        v\n    }\n    match n {\n        1 => 2,\n        _ => if n > 3 { 1 } else { 2 },\n    }\n}\n\nu0 e() { }\n";
    let next = "impl T for A\n{\n    u32 .t()\n    {\n        this.x\n    }\n}\n\nu32 f(u32 n) ensure f > 0\n{ // why\n    if n > 2\n    {\n        g()\n    }\n    else if n > 1 { h() } else\n    {\n        k()\n    }\n    {\n        free()\n    }\n    p := (v) => {\n        v\n    }\n    match n\n    {\n        1 => 2,\n        _ => if n > 3 { 1 } else { 2 },\n    }\n}\n\nu0 e() { }\n";
    let style = |brace_style| Config { brace_style, rules: vec![], ..Config::default() };
    for src in [same, next] {
        assert_eq!(fmt_with(src, &style(BraceStyle::SameLine)), same);
        assert_eq!(fmt_with(src, &style(BraceStyle::NextLine)), next);
    }
}

/// A comment between the head and the `{` keeps the line break; blank lines there go.
#[test]
fn brace_styles_with_comments() {
    let src = "u32 f() // why\n\n{\n    1\n}\n";
    assert_eq!(fmt(src), "u32 f() // why\n{\n    1\n}\n");
}

/// A `{` or an `else` at the start of a line outside of all brackets is not an item for `blank-lines`.
#[test]
fn brace_styles_with_blank_lines() {
    let src = "u32 f() => if a {\n    1\n} else {\n    2\n}\nu32 g() { 1 }\n";
    let expected = "u32 f() => if a\n{\n    1\n}\nelse\n{\n    2\n}\n\nu32 g() { 1 }\n";
    let rules = vec![RuleConfig::new(rules::rule("blank-lines").unwrap())];
    let config = Config { brace_style: BraceStyle::NextLine, rules, ..Config::default() };
    assert_eq!(fmt_with(src, &config), expected);
}

#[test]
fn types_declared_inside_a_struct_break_like_top_level_ones() {
    let short = "struct Err(@copy pub enum Kind(BAD, EOF) kind, pub usize at)\n";
    assert_eq!(fmt(short), short);
    // attributes on lines of their own before the nested declaration stay there
    let src = "pub struct Err(\n  @copy\n  @impl(Eq)\n    pub enum Kind(\n BAD,\n    EOF\n    ) kind,\n  pub usize at\n)\n";
    let expected = "pub struct Err(\n    @copy\n    @impl(Eq)\n    pub enum Kind(\n        BAD,\n        EOF,\n    ) kind,\n    \
                    pub usize at,\n)\n";
    assert_eq!(fmt(src), expected);
    let long = "struct Order(@copy struct Customer(u32 id, struct Address(u32 zip, u32 street_number, u32 city) address) customer, u32 total)\n";
    let expected = "struct Order(\n    @copy struct Customer(u32 id, struct Address(u32 zip, u32 street_number, u32 city) address) customer,\n    \
                    u32 total,\n)\n";
    assert_eq!(fmt(long), expected);
    let generic = "impl Tree[T]::Node { &T .get() { &this.value } }\n";
    assert_eq!(fmt(generic), generic);
}

#[test]
fn tuples_with_names() {
    let src = "( u32 q,u32 r ) divide(u32 a) {\n(q:a,r : 2)\n}\n\nu0 f() {\n( u32 x,u32 y ) p=( x:1,y:2 )\n}\n";
    let expected = "(u32 q, u32 r) divide(u32 a) {\n    (q: a, r: 2)\n}\n\nu0 f() {\n    (u32 x, u32 y) p = (x: 1, y: 2)\n}\n";
    assert_eq!(fmt(src), expected);
}

/// The names of tuple elements stay with their types and values, also in a function that is written over several lines.
#[test]
fn tuples_with_names_in_a_short_function() {
    let src = "(u32 low,u32 high) f(u32 a) { (low:a,high:a+1) }\n";
    let expected = "(u32 low, u32 high) f(u32 a) {\n    (low: a, high: a + 1)\n}\n";
    let config = Config { rules: vec![RuleConfig::new(rules::rule("short-functions").unwrap())], ..Config::default() };
    assert_eq!(fmt_with(src, &config), expected);
}
