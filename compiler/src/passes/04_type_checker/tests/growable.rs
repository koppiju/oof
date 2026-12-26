//! The implicit conversion to growable arrays (`growable.rs`) and f-strings where text is expected.

use super::*;
use crate::datastructures::ir::hir::{self, Collect};

#[test]
fn literals_and_arrays_convert_where_a_growable_array_is_expected() {
    let t = ok_main("[char] s = \"abc\"\n[u8; 2] a = [1, 2]\n[u8] b = a\n[u8] c = &a\nn := a[0]");
    assert_eq!(local_ty(&t, "s"), "[char]");
    assert_eq!(local_ty(&t, "b"), "[u8]");
    assert!(has_coercion(&t, Coercion::ToGrowable));
    // the conversion is the collecting loop over the elements
    let b = main_body(&t);
    let converted = |e: &&hir::Expr| matches!(e.kind, ExprKind::Coerce { kind: Coercion::ToGrowable, .. });
    for e in b.exprs.iter().filter(converted) {
        let ExprKind::Coerce { expr, .. } = e.kind else { unreachable!() };
        assert!(matches!(b.expr(expr).kind, ExprKind::For { collect: Some(Collect::Buffer { filter: false }), .. }));
    }
}

#[test]
fn no_conversion_without_a_target_type() {
    let t = ok_main("x := \"abc\"\n[char] buf = \"zz\"\nsame := buf == \"zz\"\nanswer := if same { \"yes\" } else { \"no\" }");
    assert_eq!(local_ty(&t, "x"), "&[char; 3]");
    assert_eq!(local_ty(&t, "answer"), "[]char");
    // only the declaration of `buf` converts; the comparison does not allocate
    let b = main_body(&t);
    let n = b.exprs.iter().filter(|e| matches!(e.kind, ExprKind::Coerce { kind: Coercion::ToGrowable, .. })).count();
    assert_eq!(n, 1);
}

#[test]
fn slices_and_links_to_move_elements_do_not_convert() {
    err_main("[]char s = \"abc\"\n[char] t = s", "`[]char` does not convert implicitly to a growable array `[char]`");
    err_main("[char] s = \"abc\"\n[char] t = &s", "pass the growable array itself to move it");
    err_main(
        "[[char]; 1] a = [\"x\"]\n[[char]] b = &a",
        "a link to an array converts to a growable array `[[char]]` only if its elements are copy values",
    );
    // a nested array converts only at the top: the elements stay arrays
    err_main("[[u8; 2]; 1] a = [[1, 2]]\n[[u8]] b = a", "mismatched types");
}

#[test]
fn fstrings_become_text_where_text_is_expected() {
    ok("u0 view([]char s) { }\n[char] label(u32 n) { f\"item {n}\" }\nu8 main() { view(f\"x{1}\"); [char] s = f\"y\"; 0 }");
    err_main("s := f\"x{1}\"", "an f-string is not a value");
    // an `@implicit` ext type of text takes the text the f-string becomes
    ok("@implicit ext []char as Name\nu0 show(Name n) { }\nu8 main() { show(f\"x{1}\"); 0 }");
}

#[test]
fn fstrings_become_temporary_text_behind_slices_and_links() {
    ok("u0 a(&[]char s) { }\nu0 b(&[char] s) { }\nu8 main() { a(f\"x{1}\"); b(f\"y{2}\"); 0 }");
    // a slice local borrows the temporary text, which lives as long as the local
    let t = ok_main("[]char s = f\"x{1}\"");
    assert_eq!(local_ty(&t, "s"), "[]char");
    // text methods and fields of the temporary text
    let t = ok_main("n := f\"abc{1}\".len");
    assert_eq!(local_ty(&t, "n"), "usize");
}

#[test]
fn fstrings_convert_to_text_type_arguments_and_overloads() {
    // a generic link parameter whose type argument is known from the receiver (`Map[[]char, V].get(&K)`)
    ok("struct Keys[K](K k)\nimpl Keys[K] { u1 .has(&K key) { true } }\n\
        u8 main() { ks := Keys[[]char](\"k\"); discard ks.has(f\"k{1}\"); 0 }");
    // an overload taking text is selected among others
    ok("u0 put([]u8 b) { }\nu0 put([]char s) { }\nu8 main() { put(f\"x{1}\"); 0 }");
    // an explicit type argument makes a type parameter text
    ok("u0 show[T](T x) { }\nu8 main() { show[[char]](f\"x{1}\"); 0 }");
}

#[test]
fn fstrings_without_a_text_type_are_errors_with_the_reason() {
    err_labeled("u8 main() { u32 x = f\"a{1}\"; 0 }", "an f-string does not convert to `u32`", &["`x` is declared"]);
    err_labeled(
        "u0 show[T](T x) { }\nu8 main() { show(f\"x{1}\"); 0 }",
        "the type parameter `T` may be any type",
        &["parameter `x`"],
    );
    err("u0 put([]u8 b) { }\nu0 put(u32 n) { }\nu8 main() { put(f\"x{1}\"); 0 }", "argument types (f-string)");
    err_labeled(
        "[]char name(u32 n) { f\"n{n}\" }\nu8 main() { 0 }",
        "cannot be returned as `[]char`",
        &["the function returns `[]char`"],
    );
    err("&[char] name(u32 n) { return f\"n{n}\" }\nu8 main() { 0 }", "declare the return type as `[char]`");
}

/// `[T]()` is a list literal called like a constructor: the error points to `new [T]`.
#[test]
fn called_array_types_hint_new() {
    err("u8 main() { xs := [u32](); 0 }", "create an empty growable array with `new [u32]`");
    assert_eq!(fixed("u8 main() { xs := [u32](); 0 }", "`[u32]` cannot be called"), "u8 main() { xs := new [u32]; 0 }");
    // with arguments there is no fix, and a list of a value is no type
    assert!(error_with("u8 main() { xs := [u32](4); 0 }", "cannot be called").fixes.is_empty());
    err("u8 main() { n := 1; xs := [n](); 0 }", "a value of type `[i32; 1]` cannot be called");
}
