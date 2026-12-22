//! Const generic parameters and the values given for them (D164).

use super::*;

#[test]
fn const_parameters_are_two_names_with_an_optional_condition() {
    let ItemKind::Struct(s) = only_item("struct Matrix[T, usize R, usize C]([[T; C]; R] cells)").kind else { panic!() };
    let params: Vec<(&str, Option<String>)> =
        s.generics.iter().map(|g| (g.name.name.as_str(), g.kind.as_ref().map(ty_str))).collect();
    assert_eq!(params, vec![("T", None), ("R", Some("usize".into())), ("C", Some("usize".into()))]);
    assert_eq!(ty_str(&s.fields[0].ty), "[[T; C]; R]");

    let ItemKind::Fn(f) = only_item("T first[T: Copy, usize N: N > 0 && N < 9](&[T; N] xs) { xs[0] }").kind else {
        panic!()
    };
    assert_eq!(f.sig.generics[0].bounds.iter().map(path_str).collect::<Vec<_>>(), vec!["Copy"]);
    assert!(f.sig.generics[0].cond.is_none());
    assert_eq!(f.sig.generics[1].cond.as_deref().map(sx).as_deref(), Some("(&& (> N 0) (< N 9))"));
}

#[test]
fn values_in_type_arguments_are_const_arguments() {
    assert_eq!(t("Matrix[f64, 3, 3]"), "Matrix[f64, const 3, const 3]");
    assert_eq!(t("Buf[u8, N + 1]"), "Buf[u8, const (+ N 1)]");
    assert_eq!(t("Flags['a', true, -1]"), "Flags[const 'a', const true, const (neg 1)]");
    // a plain name stays a path: the type checker decides whether it names a type or a const parameter
    assert_eq!(t("Buf[u8, N]"), "Buf[u8, N]");
    assert_eq!(t("[T; N * 2]"), "[T; (* N 2)]");
}

#[test]
fn values_in_bracket_arguments_of_expressions() {
    assert_eq!(e("Matrix[f64, 2, 2](cells)"), "(call Matrix::[f64, const 2, const 2] cells)");
    // a single bracket argument stays an index until the type checker knows what `sum` denotes
    assert_eq!(e("sum[3](xs)"), "(call (idx sum 3) xs)");
    assert_eq!(e("f[u8, N - 1]()"), "(call f::[u8, const (- N 1)])");
}
