//! Literals, type inference and operators.

use super::*;

// ------------------------------------------------------------------------------------------------
// literals and inference
// ------------------------------------------------------------------------------------------------

#[test]
fn literal_defaults() {
    let t = ok_main("a := 7\nb := 3000000000\nc := 10000000000000000000\nd := 1.5\ne := -5\nf := 'x'\ng := true");
    assert_eq!(local_ty(&t, "a"), "i32");
    assert_eq!(local_ty(&t, "b"), "i64");
    assert_eq!(local_ty(&t, "c"), "u64");
    assert_eq!(local_ty(&t, "d"), "f64");
    assert_eq!(local_ty(&t, "e"), "i32");
    assert_eq!(local_ty(&t, "f"), "char");
    assert_eq!(local_ty(&t, "g"), "u1");
}

#[test]
fn string_literals_are_links_to_arrays() {
    let t = ok_main(
        "s := \"Hello\"\n[]char t = \"Hi\"\nn := s.len\nu1 c = true\nanswer := if c { \"yes\" } else { \"no\" }\n\
         same := if c { \"ab\" } else { \"cd\" }\nname := typeof(n)",
    );
    assert_eq!(local_ty(&t, "s"), "&[char; 5]");
    assert_eq!(local_ty(&t, "t"), "[]char");
    assert_eq!(local_ty(&t, "n"), "usize");
    assert_eq!(local_ty(&t, "answer"), "[]char");
    assert_eq!(local_ty(&t, "same"), "&[char; 2]");
    assert_eq!(local_ty(&t, "name"), "&[char; 5]");
    // a literal converted to a slice is built as one, without a dereference of the link
    let b = main_body(&t);
    assert!(b.exprs.iter().any(|e| matches!(&e.kind, ExprKind::Str(s) if s == b"Hi") && ty_name(&t, e.ty) == "[]char"));
    err_main("mut s := \"ab\"\ns = \"abc\"", "expected `&[char; 2]`, found `&[char; 3]`");
}

#[test]
fn literals_take_type_from_context() {
    let t = ok_main("u8 a = 200\nf64 e = 3\ni8 x = -128\nx2 := 7u64\nu64 y = 1 + 2\nf32 z = 1.5");
    assert_eq!(local_ty(&t, "x2"), "u64");
    // `f64 e = 3` becomes a float literal
    let b = main_body(&t);
    assert!(b.exprs.iter().any(|e| matches!(e.kind, ExprKind::Lit(Lit::Float(f)) if f == 3.0)));
    // `-128` is a single negative literal
    assert!(b.exprs.iter().any(|e| matches!(e.kind, ExprKind::Lit(Lit::Int(v)) if v as i128 == -128)));
}

#[test]
fn literal_out_of_range() {
    err_main("u8 b = 300", "integer literal `300` does not fit in `u8`");
    err_main("x := 300u8", "does not fit in `u8`");
    err_main("u8 x = -1", "unsigned");
    err_main("i32 x = 1.5", "mismatched types: expected `i32`, found `float literal`");
    err_main("u1 b = 1", "mismatched types");
}

/// D119: an integer literal where a float is expected must be exactly representable; float literals must lie in
/// the range of the float type.
#[test]
fn literals_in_float_positions_must_be_exact() {
    ok_main("f32 a = 16777216\nf32 b = -16777216\nf32 c = 4294967296\nf64 d = 9007199254740992\nf32 e = 3.4e38");
    let inexact = "integer literal `2321331212332311233` is not exactly representable in `f32`";
    err_main("f32 a = 2321331212332311233", inexact);
    err_main("f32 a = 16777217", "is not exactly representable in `f32`");
    err_main("f32 a = -16777217", "integer literal `-16777217` is not exactly representable in `f32`");
    err_main("f64 a = 9007199254740993", "is not exactly representable in `f64`");
    err("u0 f(f32 x) { }\nu8 main() { f(16777217)\n 0 }", "`16777217` is not exactly representable in `f32`");
    // also when unified with a float literal
    err_main("f32 a = 16777217 + 0.5", "is not exactly representable in `f32`");
    let src = "u8 main() {\nf32 a = 16777217\n0\n}\n";
    assert_eq!(fixed(src, "not exactly representable"), src.replace("16777217", "16777217.0"));
    err_main("f32 a = 1e40", "float literal `1e40` is out of the range of `f32`");
    err_main("f32 a = -1e40", "float literal `-1e40` is out of the range of `f32`");
    err_main("a := 1e40f32", "out of the range of `f32`");
    // the range check uses the rounded value: these literals round to the largest finite `f32`
    ok_main("f32 a = 3.40282347e38\nf32 b = -3.40282347e38\nf32 c = 3.4028235e38");
    err_main("f32 a = 3.4028236e38", "out of the range of `f32`");
}

#[test]
fn literal_typed_by_other_operand() {
    let t = ok_main("u8 a = 1\nb := a + 2\nc := 2 * a");
    assert_eq!(local_ty(&t, "b"), "u8");
    assert_eq!(local_ty(&t, "c"), "u8");
}

// ------------------------------------------------------------------------------------------------
// operators
// ------------------------------------------------------------------------------------------------

#[test]
fn operator_widening() {
    let t = ok_main("u8 a = 1\nu32 b = 2\nu32 c = a + b\nu1 lt = a < b\ni64 w = b");
    assert!(has_coercion(&t, Coercion::NumericWiden));
    assert_eq!(local_ty(&t, "lt"), "u1");
}

#[test]
fn operator_errors() {
    err_main("u32 b = 2\ni32 d = -1\ne := b + d", "mismatched operand types for `+`: `u32` and `i32`");
    err_main("x := true + false", "operator `+` cannot be applied to values of type `u1`");
    err_main("x := 'a' < 1", "mismatched operand types");
    err_main("u32 x = 1\ny := -x", "cannot negate a value of the unsigned type `u32`");
    err_main("x := !1", "cannot apply `!`");
    err_main("i32 a = 1\n&i32 r = &a\nx := r + 1", "links are not dereferenced");
    err_main("i32 a = 1\n&i32 r = &a\nx := r < r", "links cannot be ordered with `<`");
    err_main("?*i32 a = none\nb := new 1\nx := b == b", "owners cannot be compared with `==`");
    err_main("a := [1u8, 2]\nb := ['a', 'b']\nx := a == b", "mismatched element types for `==`: `u8` and `char`");
    err_main("?i32 n = none\na := [n]\nx := a < a", "sequences of `?i32` cannot be compared with `<`");
    err_main("x := 1 && true", "mismatched types: expected `u1`");
}

/// `e == none` tests any optional for emptiness, also optionals whose payload has no `==`.
#[test]
fn compare_with_none() {
    let src = "@copy struct Node(i32 v)\n";
    let t = ok(&format!(
        "{}u8 main() {{ ?*Node n = none\nu1 a = n == none\nu1 b = none != n\n?&i32 l = none\nu1 c = (l) == none\n0 }}",
        src
    ));
    // lowered to a test that inspects the optional in place
    assert!(main_body(&t).exprs.iter().any(|e| matches!(e.kind, ExprKind::Match { .. })));
    ok_main("?i32 x = some(1)\nu1 a = x == none\nu1 b = none == none\nu1 c = x == some(1)");
    err_main("i32 x = 1\nu1 a = x == none", "only optionals can be compared with `none`, found `i32`");
}

#[test]
fn operator_kinds() {
    ok_main(
        "x := 1 << 3\ny := 7u8 >> 1u32\nz := 5 & 3 | 1 ^ 2\nb := true & false\nc := 'a' <= 'z'\nf := 1.5 % 2.0\nn := ~0u8",
    );
}

#[test]
fn shifts_keep_left_type() {
    let t = ok_main("u8 a = 1\nb := a << 3u64");
    assert_eq!(local_ty(&t, "b"), "u8");
}

/// The boolean type is spelled `u1`; `bool` is an unknown name with an explanation and a fix.
#[test]
fn the_boolean_type_is_u1() {
    let t = ok_main("u1 b = true\nc := 1 < 2");
    assert_eq!((local_ty(&t, "b"), local_ty(&t, "c")), ("u1".to_string(), "u1".to_string()));
    err_main("u32 x = true", "mismatched types: expected `u32`, found `u1`");
    for (src, msg) in [
        ("u8 main() { bool b = true\n 0 }", "cannot find type `bool`"),
        ("u8 main() { ?bool b = none\n 0 }", "cannot find type `bool`"),
        ("u8 main() { x := 1 as bool\n 0 }", "cannot find type `bool`"),
        ("u8 main() { x := bool(1)\n 0 }", "cannot find function `bool`"),
    ] {
        let d = error_with(src, msg);
        assert!(d.notes.iter().any(|n| n.contains("the boolean type is spelled `u1` since 0.0.7")), "{src}: {d:?}");
        assert_eq!(d.hints(), vec!["write `u1`"], "{src}");
        assert_eq!(d.fixed(src), src.replace("bool", "u1"), "{src}");
    }
}

#[test]
fn membership() {
    ok_main("x := 7\nu1 a = x in 0..10\nu1 b = x !in ..=3\n[i32; 3] xs = [1, 2, 3]\nu1 c = 2 in xs\nu1 d = 'c' in 'a'..='z'");
    err_main("[i32; 3] xs = [1, 2, 3]\nu1 c = 2u32 in xs", "mismatched types");
    err_main("u1 c = 2 in 5", "`in` cannot look for elements in a value of type `i32`");
    err("@copy struct P(i32 x)\nu8 main() { [P; 1] ps = [P(1)]\n u1 c = P(1) in ps\n 0 }", "elements of type `P` cannot be compared");
    err("@copy struct P(i32 x)\nu8 main() { u1 c = P(1) in P(0)..P(2)\n 0 }", "values of type `P` have no order");
    // a type answers `in` with its method `contains`
    ok("@copy struct Evens(u32 max)\nimpl Evens { u1 .contains(&u32 n) { *n % 2 == 0 && *n <= this.max } }\n\
        u8 main() { u1 c = 4u32 in Evens(10)\n 0 }");
}
