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
