//! Lambdas `(params) => body` (`docs/language-reference/src/expr/lambdas.md`).

use super::*;

/// A non-generic higher-order function used by several tests.
const APPLY: &str = "u32 apply(u32 x, fn u32 (u32) f) { f(x) }\n";

#[test]
fn parameter_types_come_from_the_expected_function_type() {
    let t = ok_main("fn u1 (u32, u32) cmp = (a, b) => a < b\nu1 less = cmp(1, 2)");
    assert_eq!(local_ty(&t, "a"), "u32");
    assert_eq!(local_ty(&t, "cmp"), "fn u1 (u32, u32)");
    let t = ok(&format!("{APPLY}u8 main() {{ r := apply(2, (x) => x * 3); 0 }}"));
    assert_eq!(local_ty(&t, "x"), "u32");
    assert_eq!(local_ty(&t, "r"), "u32");
    // through an optional function type, and with explicit types that match the expected ones
    ok_main("?fn u0 (u8) cb = (v) => {}");
    ok_main("fn u64 (u64, u64) f = (u64 a, mut u64 b) => { b += a; b }");
}

#[test]
fn return_type_is_inferred_without_expected_type() {
    let t = ok_main("add := (u32 a, u32 b) => a + b\nr := add(1, 2)");
    assert_eq!(local_ty(&t, "add"), "fn u32 (u32, u32)");
    let t = ok("use std.io\nu8 main() { hello := () => io::println(\"hi\"); 0 }");
    assert_eq!(local_ty(&t, "hello"), "fn u0 ()");
    // the first `return` operand decides, the body is converted to its type
    let t = ok_main("f := (u1 c) => { if c { return 1u8 }; 2 }");
    assert_eq!(local_ty(&t, "f"), "fn u8 (u1)");
    let t = ok_main("g := (u1 c) => { if c { return }; discard 1 }");
    assert_eq!(local_ty(&t, "g"), "fn u0 (u1)");
}

#[test]
fn lambda_errors() {
    err_main("fn u1 (u32, u32) cmp = (a) => true", "this lambda takes 1 parameter, but the expected function type");
    err_main(
        "f := (a, u32 b) => b",
        "cannot infer the type of lambda parameter `a`; add a type or use the lambda where a function type is expected",
    );
    err_main("fn u32 (u32) f = (x) => x == 1", "mismatched types");
    err_main("fn u32 (u32) f = (x) => { if x > 1 { return true }; x }", "mismatched types");
    err_main("fn u32 (u32) f = (u8 x) => 1", "mismatched types");
    err_main("f := (u32 a, u32 a) => a", "`a` is already declared in this scope");
}

/// A lambda may use the locals, parameters and `this` of the enclosing code (D169): whether such a closure escapes
/// is checked when the lambdas are lifted (`mir_build::closures`).
#[test]
fn lambdas_capture_enclosing_locals() {
    ok_main("u32 base = 10\nf := (u32 x) => x + base\nu32 y = f(1)");
    ok_main("mut n := 0u32\ninc := () => n += 1\ninc()");
    ok_main("f := (u32 x) => (u32 y) => x + y");
    ok("@copy struct C(u32 n)\nimpl C { u32 .run() { f := () => this.n\n f() } }\nu8 main() { 0 }");
    // items, own parameters and own locals are fine
    ok("u32 twice(u32 x) { 2 * x }\nu8 main() { f := (u32 x) => { y := twice(x); y + 1 }; 0 }");
}

#[test]
fn lambdas_hide_the_enclosing_control_flow() {
    err_main("loop { f := () => { break }; break }", "`break` outside of a loop");
    // a lambda fails with its expected function type's errors, or infers them (D228)
    err("@copy enum E( A )\nu0 f() !E { fn u0 () g = () => oof::E::A }\nu8 main() { 0 }", "a lambda cannot fail");
    ok("@copy enum E( A )\n@copy enum F(B)\nu0 f() !E | F { g := (u1 x) => { if x { oof::E::A }\n oof F::B }\n g(true)! }\n\
        u8 main() { 0 }");
    // several error types make an error union, a message is owned text (D249)
    ok("u0 f() !u8 | [char] { g := (u1 x) => { if x { oof 1u8 }\n oof \"text\" }\n g(true)! }\nu8 main() { 0 }");
    // `return` returns from the lambda, also in a context block
    ok_main("p := thread::spawn { f := (u32 x) => { return x }; f(1) }\nv := Future::join(p)");
}

#[test]
fn lambda_lowers_to_a_function_pointer_type() {
    let t = ok_main("f := (u32 x) => x\nu32 y = f(2)");
    let b = main_body(&t);
    assert!(b.exprs.iter().any(|e| matches!(e.kind, ExprKind::Lambda { .. })));
    assert!(b.exprs.iter().any(|e| matches!(e.kind, ExprKind::CallIndirect { .. })));
}
