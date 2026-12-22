//! Const generic parameters (D164): declaration, values given for them, inference from array lengths, use as values,
//! and the diagnostics for arguments of the wrong kind, unmet bounds and parameters that cannot be inferred.

use super::*;

const MATRIX: &str = "@copy struct Matrix[T, usize R, usize C]([[T; C]; R] cells)\n";

#[test]
fn values_given_for_const_parameters_are_part_of_the_type() {
    let t = ok(&format!("{MATRIX}u8 main() {{ m := Matrix[u8, 2, 3]([[1, 2, 3], [4, 5, 6]]); c := m.cells; 0 }}"));
    assert_eq!(local_ty(&t, "m"), "struct");
    assert_eq!(local_ty(&t, "c"), "[[u8; 3]; 2]");
    // the lengths of the field infer the arguments
    let t = ok(&format!("{MATRIX}u8 main() {{ m := Matrix([[1u8, 2], [3, 4], [5, 6]]); c := m.cells; 0 }}"));
    assert_eq!(local_ty(&t, "c"), "[[u8; 2]; 3]");
    err(&format!("{MATRIX}u8 main() {{ Matrix[u8, 2, 2] m = Matrix[u8, 2, 3]([[1, 2, 3], [4, 5, 6]]); 0 }}"), "mismatched types");
}

#[test]
fn const_parameters_are_inferred_from_array_lengths() {
    let src = "usize count[T, usize N](&[T; N] xs) { N }\n\
               u8 main() { a := [1u8, 2, 3]; n := count(&a); 0 }";
    let t = ok(src);
    assert_eq!(call_ty_args(&t), vec!["u8", "3"]);
}

#[test]
fn const_parameters_are_values_in_bodies() {
    let t = ok("u16 twice[u16 N]() { N * 2 }\nu8 main() { x := twice[21](); 0 }");
    assert_eq!(local_ty(&t, "x"), "u16");
    ok("char letter[char C]() { C }\nu1 flag[u1 B]() { B }\nu8 main() { c := letter['q'](); f := flag[false](); 0 }");
    // repetitions and lengths of local arrays
    ok("[u8; N + 1] padded[usize N]() { [0u8; N + 1] }\nu8 main() { p := padded[2](); 0 }");
}

#[test]
fn impl_headers_introduce_const_parameters_at_their_positions() {
    let src = format!(
        "{MATRIX}impl Matrix[T, R, C] {{ pub usize .rows() {{ R }} }}\n\
         u8 main() {{ m := Matrix[u8, 1, 2]([[1, 2]]); r := m.rows(); 0 }}"
    );
    let t = ok(&src);
    assert_eq!(local_ty(&t, "r"), "usize");
}

#[test]
fn arguments_of_the_wrong_kind() {
    let msg = "`T` of `Matrix` takes a type, but the value `2` is given";
    err(&format!("{MATRIX}u8 main() {{ Matrix[2, 2, 2] m = Matrix([[1u8, 2], [3, 4]]); 0 }}"), msg);
    let msg = "`R` of `Matrix` takes a value of type `usize`, but the type `u8` is given";
    err(&format!("{MATRIX}u8 main() {{ Matrix[u8, u8, 2] m = Matrix([[1u8, 2], [3, 4]]); 0 }}"), msg);
    err("u8 tiny[u8 N]() { N }\nu8 main() { t := tiny[256](); 0 }", "`N` of `tiny` takes a value of type `u8`, but the value `256` is given");
    err("char c[char C]() { C }\nu8 main() { x := c[1](); 0 }", "`C` of `c` takes a value of type `char`, but the value `1` is given");
    err("usize f[f64 X]() { 0 }\nu8 main() { 0 }", "the const parameter `X` cannot have the type `f64`");
    err("usize f[usize N]() { N x = 1; x }\nu8 main() { 0 }", "a variable cannot have the type `N`: `N` is a const parameter");
}

#[test]
fn arguments_of_the_wrong_kind_are_reported_where_they_are_given_only() {
    let (_, diags) = check(&format!("{MATRIX}u8 main() {{ m := Matrix[3, u8, 2]([[1, 2]]); 0 }}"));
    let errors: Vec<&String> = diags.errors().map(|d| &d.msg).collect();
    assert_eq!(errors.len(), 2, "{errors:#?}");
    // the parameter's declaration is labeled
    err_labeled(&format!("{MATRIX}u8 main() {{ Matrix[u8, u8, 2] m = Matrix([[1u8, 2]]); 0 }}"), "takes a value", &[
        "`R` is declared in `Matrix` here",
    ]);
    err_labeled("usize pos[usize N: N > 0]() { N }\nu8 main() { a := pos[0](); 0 }", "do not satisfy", &[
        "`pos` requires `N > 0` here",
    ]);
}

#[test]
fn bounds_are_checked_at_every_instantiation_with_values() {
    let src = "usize pos[usize N: N > 0 && N <= 8]() { N }\n";
    ok(&format!("{src}u8 main() {{ a := pos[8](); 0 }}"));
    err(&format!("{src}u8 main() {{ a := pos[0](); 0 }}"), "the arguments of `pos` do not satisfy its bound `N > 0 && N <= 8`");
    err(&format!("{src}u8 main() {{ a := pos[9](); 0 }}"), "the bound is false with `N = 9`");
    // in a generic item, the bound is checked for its instances (by monomorphization)
    ok(&format!("{src}usize outer[usize M]() {{ pos[M + 1]() }}\nu8 main() {{ 0 }}"));
    err("usize f[usize N: N]() { 0 }\nu8 main() { 0 }", "the condition of a const parameter must compare const values");
}

#[test]
fn conditions_compare_with_lengths_instead_of_const_parameters() {
    ok("u8 get[usize N](&[u8; N] xs, usize i: i < xs.len) { xs[i] }\nu8 main() { get(&[1u8, 2], 1) }");
    err("u8 get[usize N](&[u8; N] xs, usize i: i < N) { xs[i] }\nu8 main() { 0 }", "hint: compare with the length");
}

#[test]
fn parameters_that_cannot_be_inferred() {
    err("usize zero[usize N]() { 0 }\nu8 main() { z := zero(); 0 }", "cannot infer the argument `N` of `zero`");
    err("usize zero[usize N]() { 0 }\nu8 main() { z := zero(); 0 }", "inferred from the length of an array argument");
}

#[test]
fn values_given_for_const_parameters_are_literals_or_arithmetic() {
    ok("[u8; N * 2 - 1] odd[usize N: N > 0]() { [0u8; N * 2 - 1] }\nu8 main() { o := odd[3](); 0 }");
    err("[u8; N / 0] f[usize N]() { [0u8; N / 0] }\nu8 main() { 0 }", "the value of this expression is undefined");
    err("usize id[usize N]() { N }\nu8 main() { mut x := 1usize; v := id[x](); 0 }", "cannot find");
}

/// The type arguments of the first call of a generic function in `main`.
fn call_ty_args(t: &Typed) -> Vec<String> {
    let b = main_body(t);
    let args = b.exprs.iter().find_map(|e| match &e.kind {
        ExprKind::Call { ty_args, .. } if !ty_args.is_empty() => Some(ty_args.clone()),
        _ => None,
    });
    args.expect("a generic call").iter().map(|ty| ty_name(t, *ty)).collect()
}
