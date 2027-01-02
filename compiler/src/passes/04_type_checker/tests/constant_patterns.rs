//! Constants as patterns (`docs/language-reference/src/expr/match.md#constants`): what can be one, what it matches, and
//! what is reported about arms with constants.

use super::*;

/// A function `f` that matches a value of type `ty` with the arms `arms` (numbers), after the items `items`.
fn matching(items: &str, ty: &str, arms: &str) -> String {
    format!("{items}\nu32 f({ty} n) {{ match n {{ {arms} }} }}\nu8 main() {{ 0 }}")
}

/// The kinds of the patterns of the program `src`, without its library.
fn pattern_kinds(src: &str) -> Vec<String> {
    let (t, own) = ok_own(src);
    let bodies = t.bodies.iter().filter(|(d, _)| own.contains(d));
    bodies.flat_map(|(_, b)| &b.pats).map(|p| format!("{:?}", p.kind)).collect()
}

/// The unreachable arms of the program `src`, by the patterns they are reported at.
fn unreachable_arms(src: &str) -> Vec<String> {
    let (_, diags) = check(src);
    assert!(!diags.has_errors(), "unexpected errors in:\n{src}\n{:#?}", diags.errors().collect::<Vec<_>>());
    let found = diags.list.iter().filter(|d| d.msg.contains("unreachable match arm"));
    let source = with_thread_import(src);
    found.map(|d| source[d.span.lo..d.span.hi].to_string()).collect()
}

/// A constant becomes the literal pattern of its value, so all later passes treat both alike.
#[test]
fn constants_are_the_literals_of_their_values() {
    let items = "i64 LOW = 2\ni64 HIGH = LOW * 4 + 1\ni64 NEGATIVE = -7";
    let constants = matching(items, "i64", "LOW | NEGATIVE => 1, LOW..=HIGH => 2, i64::MIN..0 => 3, _ => 4");
    let literals = matching(items, "i64", "2 | -7 => 1, 2..=9 => 2, -9223372036854775808..0 => 3, _ => 4");
    assert_eq!(pattern_kinds(&constants), pattern_kinds(&literals));
    let constants = matching("char SEP = ':'\nu1 ON = 3 > 2\nu1 OFF = !ON", "(char, u1)", "(SEP, ON) => 1, (_, OFF) => 2, _ => 3");
    let literals = matching("", "(char, u1)", "(':', true) => 1, (_, false) => 2, _ => 3");
    assert_eq!(pattern_kinds(&constants), pattern_kinds(&literals));
}

#[test]
fn constants_of_types_and_enums() {
    let port = "@copy struct Port(u16 n)\nimpl Port {\n pub u16 HTTP = 80\n u32 of(u16 n) { match n { Self::HTTP => 1, _ => 2 } }\n}";
    ok(&matching(port, "u16", "0..Port::HTTP => 1, u16::MAX => 2, _ => 3"));
    let color = "@copy enum Color(Red, Green, Blue)\nColor FIRST = Color::Red\nColor SAME = FIRST\nColor LAST = Blue";
    ok(&matching(color, "Color", "SAME => 1, Green => 2, LAST => 3"));
    // through a link, as the variants themselves
    ok(&matching(color, "&Color", "FIRST => 1, _ => 2"));
    err(&matching(color, "Color", "FIRST => 1, Green => 2"), "non-exhaustive match: `Color::Blue` not covered");
    // a variant of an error set
    let sets = "@copy enum A(X, Y)\n@copy enum B(Z)\nA OURS = A::X\nu32 g() !A | B { oof::X }";
    ok(&format!("{sets}\nu32 f() {{ g() catch e {{ match e {{ OURS => 1, A::Y => 2, Z => 3 }} }} }}\nu8 main() {{ 0 }}"));
    // a constant of a generic type, if its value is the same for all of them
    ok("struct Ring[T](T x)\nimpl Ring[T] {\n usize CAP = 8\n u32 f(usize n) { match n { Self::CAP => 1, _ => 2 } }\n}\nu8 main() { 0 }");
}

#[test]
fn constant_texts() {
    let items = "[]char GET = \"GET\"\n[]char ALIAS = GET";
    ok(&matching(items, "[]char", "ALIAS | \"HEAD\" => 1, _ => 2"));
    err(&matching(items, "[]char", "GET => 1"), "non-exhaustive match");
    err(
        &format!("{items}\nu32 f([]char s) {{ if GET = s {{ 1 }} else {{ 2 }} }}\nu8 main() {{ 0 }}"),
        "string patterns are only allowed in the arms of `match`",
    );
}

#[test]
fn constants_of_ext_types() {
    let items = "ext i64 as Code\nCode BAD = 5\ni64 RAW = 6";
    ok(&matching(items, "Code", "BAD => 1, 6 => 2, _ => 3"));
    err(&matching(items, "Code", "RAW => 1, _ => 2"), "expected `Code`, found the constant `RAW` of type `i64`");
    err(&matching(items, "i64", "BAD => 1, _ => 2"), "expected `i64`, found the constant `BAD` of type `Code`");
}

/// Every constant that cannot be a pattern is an error with the reason, at the name, and the guard to write instead.
#[test]
fn constants_without_a_value_are_errors() {
    let guard = |name: &str| format!("bind the value and compare it in a guard: `x if x == {name} => ..`");
    let cases = [
        ("@tls mut u32 LEVEL = 0", "u32", "LEVEL", "it is a variable, not a constant"),
        ("[u64] PRIMES = [2, 3]\nusize COUNT = PRIMES.len", "usize", "COUNT", "its value is not known at compile time"),
        ("f64 PI = 3.14", "f64", "PI", "only integers, `char`, `u1`, texts of type `[]char` and variants"),
        ("@copy struct P(u32 x)\nP ZERO = P(0)", "P", "ZERO", "only integers"),
        ("@copy enum S(C(u32 r), E)\nS UNIT = S::C(1)", "S", "UNIT", "not written as a variant without payload"),
    ];
    for (items, ty, name, why) in cases {
        let d = error_with(&matching(items, ty, &format!("{name} => 1, _ => 2")), &format!("`{name}` cannot be used as a pattern"));
        assert!(d.msg.contains(why), "{}", d.msg);
        assert_eq!(d.fixes[0].title, guard(name));
        assert!(!d.labels.is_empty(), "{name}");
    }
    let generic = "use cix.num::{int}\nu32 f[T: int](T n) { match n { T::MAX => 1, _ => 2 } }\nu8 main() { 0 }";
    err(generic, "`T::MAX` cannot be used as a pattern: its value depends on a type parameter");
    let length = "u32 f[usize N](usize n) { match n { N => 1, _ => 2 } }\nu8 main() { 0 }";
    err(length, "`N` cannot be used as a pattern: its value differs between the instances of this code");
}

/// A constant whose computation fails is not "unknown": the error is the one of the computation, reported once, also by
/// way of other constants and at several patterns.
#[test]
fn constants_that_fail_report_the_failure() {
    let least = "i32 LEAST = -2147483648\n";
    let most = "i32 MOST = 2147483647\n";
    let overflow = "this arithmetic always overflows";
    for (items, ty, arms, error) in [
        (format!("{least}i32 C = -LEAST"), "i32", "C => 1, _ => 2", overflow),
        (format!("{least}i32 C = -LEAST\ni32 D = C - 1"), "i32", "D => 1, C => 2, _ => 3", overflow),
        (format!("{least}u1 B = (-LEAST) < 3"), "u1", "B => 1, _ => 2", overflow),
        (format!("{most}struct S()\nimpl S {{\n    pub i32 C = MOST + 1\n    pub u1 T = S::C < 3\n}}"), "u1", "S::T => 1, _ => 2", overflow),
        (format!("{least}i32 C = 10 / (LEAST - LEAST)"), "i32", "C => 1, _ => 2", "division by zero"),
        ("i32 C = missing\ni32 D = C + 1".to_string(), "i32", "D => 1, _ => 2", "cannot find value `missing`"),
    ] {
        let (_, diags) = check(&matching(&items, ty, arms));
        let found: Vec<&String> = diags.errors().map(|d| &d.msg).collect();
        assert!(found.len() == 1 && found[0].contains(error), "{items}: {found:?}");
    }
}

/// Constants of types that are copied by inference, declared `@affine`, or nested in a struct; those of a nested type
/// may be named without the struct, like its variants.
#[test]
fn constants_of_inferred_affine_nested_and_named_types() {
    ok(&matching("enum Side(Left, Right)\nSide HOME = Side::Left", "Side", "HOME => 1, Right => 2"));
    ok(&matching("@affine\nenum Side(Left, Right)\nSide HOME = Side::Left", "&Side", "HOME => 1, Right => 2"));
    let tree = "struct Tree(enum Kind(Leaf, Inner) kind)\nimpl Tree::Kind {\n Self FIRST = Tree::Kind::Leaf\n u8 COUNT = 2\n}";
    ok(&matching(tree, "Tree::Kind", "Tree::Kind::FIRST => 1, Inner => 2"));
    ok(&matching(tree, "Tree::Kind", "Kind::FIRST => 1, Kind::Inner => 2"));
    ok(&matching(tree, "&Tree::Kind", "Kind::FIRST => 1, Kind::Inner => 2"));
    err(&matching(tree, "Tree::Kind", "Kind::FIRST => 1"), "non-exhaustive match");
    // elements of tuples with names
    let items = "u8 STOP = 3\nchar SEP = ':'";
    ok(&matching(items, "?(u8 code, char sep)", "some((STOP, SEP)) => 1, some((0..STOP, _)) => 2, _ => 3"));
}

/// Floats are no patterns, whatever their value is, but a `u1` computed from them has one.
#[test]
fn float_constants_are_no_patterns() {
    for value in ["-0.0", "0.0 / 0.0", "1.0"] {
        let src = matching(&format!("f64 X = {value}"), "f64", "X => 1, _ => 2");
        err(&src, "`X` cannot be used as a pattern: only integers, `char`, `u1`, texts of type `[]char` and variants");
    }
}

/// The guard is offered as a fix where the pattern is all that the arm has, with a name that is free.
#[test]
fn guards_are_offered_as_fixes() {
    let fixes = |items: &str, arm: &str| -> Vec<String> {
        let items = format!("@tls mut u8 level = 2\n{items}");
        let (_, diags) = check(&matching(&items, "u8", &format!("{arm} => 1, _ => 2")));
        diags.list.iter().flat_map(|d| &d.fixes).map(|f| f.edits[0].text.clone()).collect()
    };
    assert_eq!(fixes("", "level"), ["x if x == level"]);
    assert_eq!(fixes("u8 x = 1", "level"), ["value if value == level"]);
    assert!(fixes("", "level | 3").is_empty() && fixes("", "level if n > 1").is_empty());
}

/// Behind links and owners, the guard compares what they lead to: every guard that is offered compiles.
#[test]
fn guards_look_through_links() {
    let items = "@tls mut i64 level = 2\n@copy struct P(i64 v)\n@impl(Eq)\n@copy enum S(C(u32 r), E)\nS UNIT = S::C(1)";
    let cases = [
        ("i64", "level", "x if x == level"),
        ("&i64", "level", "x if *x == level"),
        ("&mut i64", "level", "x if *x == level"),
        ("*i64", "level", "x if *x == level"),
        ("&&i64", "level", "x if **x == level"),
        ("S", "UNIT", "x if x == UNIT"),
        ("&S", "UNIT", "x if *x == UNIT"),
    ];
    for (ty, name, guard) in cases {
        let (_, diags) = check(&matching(items, ty, &format!("{name} => 1, _ => 2")));
        let fixes: Vec<&str> = diags.list.iter().flat_map(|d| &d.fixes).map(|f| f.edits[0].text.as_str()).collect();
        assert_eq!(fixes, [guard], "{ty}");
        ok(&matching(items, ty, &format!("{guard} => 1, _ => 2")));
    }
}

/// A constant of another type than the matched part: the guard is only advised if `==` compares the two.
#[test]
fn guards_for_other_types() {
    let message = |ty: &str| {
        let items = "i64 LIMIT = 3\next i64 as Code";
        format!("{:?}", error_with(&matching(items, ty, "LIMIT => 1, _ => 2"), "found the constant `LIMIT` of type `i64`"))
    };
    assert!(message("&i64").contains("`x if *x == LIMIT => ..`"));
    assert!(message("i32").contains("`x if x == LIMIT => ..`"));
    assert!(!message("u64").contains("guard") && !message("Code").contains("guard"));
    ok(&matching("i64 LIMIT = 3", "i32", "x if x == LIMIT => 1, _ => 2"));
}

/// The type checker does not guess what a comparison gives that the program can define: without the interpreter, the
/// constant has no value.
#[test]
fn orders_of_the_program_are_not_guessed() {
    let items = "@impl(Ord)\n@copy enum Level(Low = 5, High = 1)\nLevel LOW = Level::Low\next i64 as Code\nCode ONE = 1\nCode TWO = 2";
    for value in ["Level::Low < Level::High", "Level::Low == Level::High", "LOW == Level::Low", "ONE < TWO"] {
        let src = matching(&format!("{items}\nu1 ORDER = {value}"), "u1", "ORDER => 1, _ => 2");
        err(&src, "`ORDER` cannot be used as a pattern: its value is not known at compile time");
    }
}

/// The values of an arm with an error are unknown: nothing is said about them, nor about missing values, but the other
/// arms are still compared with each other.
#[test]
fn arms_with_errors_cover_nothing() {
    let messages = |arms: &str| -> Vec<String> {
        let (_, diags) = check(&matching("@tls mut u8 level = 2", "u8", arms));
        diags.list.iter().map(|d| d.msg.clone()).collect()
    };
    let error = "`level` cannot be used as a pattern: it is a variable, not a constant";
    assert_eq!(messages("level => 1, 3 => 2, _ => 3"), [error]);
    assert_eq!(messages("level => 1, 3 => 2"), [error]);
    assert_eq!(messages("level => 1, 3 => 2, 3 => 4").len(), 2);
}

#[test]
fn names_that_are_no_constants() {
    let enum_ = "@copy enum Color(Red, Green)";
    err(&matching(enum_, "Color", "Color::Gren => 1, _ => 2"), "hint: a similar name exists: `Green`");
    err(&matching("i64 LIMIT = 3", "i64", "0..=LIMTI => 1, _ => 2"), "cannot find the constant `LIMTI` [hint: a similar name exists: `LIMIT`");
    err(&matching("", "i64", "codes::DENIED => 1, _ => 2"), "cannot find enum variant or constant `codes::DENIED`");
    err(&matching("u32 g() { 1 }", "u32", "g => 1, _ => 2"), "`g` is already the name of the function `g`");
    err(&matching("u32 MAX = 1", "u32", "mut MAX => 1"), "`MAX` is already the name of a global variable `MAX`");
    err(&matching("i32 MAX = 1", "u32", "MAX => 1, _ => 2"), "expected `u32`, found the constant `MAX` of type `i32`");
}

/// An unknown name is a new variable, also if a constant with a similar name exists; the warnings name that one.
#[test]
fn misspelt_constants_are_variables() {
    let items = "i64 NOT_FOUND = 2\ni64 DENIED = 3";
    let first = matching(items, "i64", "NOT_FUOND => 1, DENIED => 2, NOT_FOUND => 3");
    assert_eq!(unreachable_arms(&first), ["DENIED", "NOT_FOUND"]);
    warn(&first, "unreachable match arm: all its values are matched by earlier arms [hint: a similar name exists: `NOT_FOUND`");
}

/// Arms of constants with equal values are no mistake: the values may differ elsewhere.
#[test]
fn equal_constants_are_not_unreachable() {
    let items = "u8 AGAIN = 11\nu8 WOULD_BLOCK = 11\nu8 HIGH = 200";
    let arms = |arms: &str| unreachable_arms(&matching(items, "u8", arms));
    assert!(arms("AGAIN => 1, WOULD_BLOCK => 2, _ => 3").is_empty());
    assert!(arms("11 => 1, AGAIN => 2, _ => 3").is_empty());
    assert!(arms("AGAIN => 1, 11 => 2, _ => 3").is_empty());
    assert!(arms("0..HIGH => 1, AGAIN => 2, _ => 3").is_empty());
    assert!(arms("0..=AGAIN => 1, 0..=WOULD_BLOCK => 2, _ => 3").is_empty());
    // whatever the values are, these never run
    assert_eq!(arms("AGAIN => 1, AGAIN => 2, _ => 3"), ["AGAIN"]);
    assert_eq!(arms("_ => 1, AGAIN => 2"), ["AGAIN"]);
    assert_eq!(arms("0..=AGAIN => 1, 0..=AGAIN => 2, _ => 3"), ["0..=AGAIN"]);
    assert_eq!(arms("u8::MIN..=u8::MAX => 1, AGAIN => 2"), ["AGAIN"]);
    assert_eq!(arms("255 => 1, u8::MAX => 2, _ => 3"), ["u8::MAX"]);
    assert_eq!(arms("AGAIN => 1, 5 => 2, 5 => 3, _ => 4"), ["5"]);
    // by position in a tuple
    let pairs = |arms: &str| unreachable_arms(&matching(items, "(u8, u8)", arms));
    assert!(pairs("(AGAIN, WOULD_BLOCK) => 1, (WOULD_BLOCK, AGAIN) => 2, _ => 3").is_empty());
    assert_eq!(pairs("(AGAIN, _) => 1, (AGAIN, 3) => 2, _ => 3"), ["(AGAIN, 3)"]);
}

/// Constants count with their values for exhaustiveness and for empty ranges.
#[test]
fn constants_cover_their_values() {
    let items = "u8 LIMIT = 5\nu8 LOW = 9";
    ok(&matching(items, "u8", "u8::MIN..LIMIT => 1, LIMIT..=u8::MAX => 2"));
    err(&matching(items, "u8", "0..LIMIT => 1, LIMIT => 2"), "non-exhaustive match: `6` not covered");
    err(&matching(items, "u8", "LOW..=LIMIT => 1, _ => 2"), "this range pattern is empty");
}
