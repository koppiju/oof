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

/// Generic functions that take lambdas, and a type with a method that has a type parameter of its own.
const GENERIC: &str = "?&T smallest[T, K: Ord]([]T xs, fn K (&T) key) {\n\
    if xs.len == 0 { return none }\n    discard key(&xs[0]) < key(&xs[0])\n    some(&xs[0])\n}\n\
    ?&T first_smallest[T, K: Ord](fn K (&T) key, []T xs) { smallest(xs, key) }\n\
    B fold[T, B]([]T xs, B init, fn B (B, &T) f) {\n    mut acc := init\n    for i in 0..xs.len { acc = f(acc, &xs[i]) }\n    acc\n}\n\
    [U] map[T, U]([]T xs, fn U (&T) f) { for i in 0..xs.len => f(&xs[i]) }\n\
    C pipe[A, B, C](A x, fn C (B) g, fn B (A) f) { g(f(x)) }\n\
    [U] keep_some[T, U]([]T xs, fn ?U (&T) f) {\n    mut out := new [U]\n    for i in 0..xs.len { if some(y) = f(&xs[i]) { out.push(y) } }\n    out\n}\n\
    T made[T](fn T (T) f, T x) { f(x) }\n\
    u32 twice(fn u32 (u32) f) { f(f(1)) }\n\
    struct Bag[T]([T] xs)\n\
    impl Bag[T] { ?&T .smallest[K: Ord](fn K (&T) key) { smallest(this.xs, key) } }\n";

/// The type-checked program [`generic_main`] of `body`.
fn ok_generic(body: &str) -> Typed {
    ok(&generic_main(body))
}

/// The source of a program whose `main` has a list of texts `ls` and the body `body`, after the functions of
/// [`GENERIC`].
fn generic_main(body: &str) -> String {
    format!("{GENERIC}u8 main() {{\n[[char]] ls := [\"flower\", \"flow\"]\n{body}\n0\n}}")
}

/// The messages of the errors of `src`.
fn errors_of(src: &str) -> Vec<String> {
    check(src).1.errors().map(|d| d.msg.clone()).collect()
}

/// The parameter types come from the receiver or the other arguments, the type parameter in the result (`K`) from
/// the body.
#[test]
fn the_body_of_a_lambda_determines_type_arguments() {
    let t = ok_generic("m := smallest(ls, e => e.len)");
    assert_eq!(local_ty(&t, "e"), "&[char]");
    assert_eq!(local_ty(&t, "m"), "?&[char]");
    let t = ok_generic("b := Bag[[char]]([\"a\"])\nm := b.smallest(e => e.len)");
    assert_eq!(local_ty(&t, "e"), "&[char]");
    // an argument after the lambda
    let t = ok_generic("m := first_smallest(e => e.len, ls)");
    assert_eq!(local_ty(&t, "e"), "&[char]");
    let t = ok_generic("n := map(ls, e => e.len)\nd := map(n, x => *x as f64 / 2.0)");
    assert_eq!(local_ty(&t, "n"), "[usize]");
    assert_eq!(local_ty(&t, "d"), "[f64]");
    // a `return` decides like the body; the body is converted to what the result stands for
    let t = ok_generic("n := map(ls, e => { if e.len > 4 { return 'a' }; 'b' })");
    assert_eq!(local_ty(&t, "n"), "[char]");
    let t = ok_generic("n := keep_some(ls, e => e.len)");
    assert_eq!(local_ty(&t, "n"), "[usize]");
    // named arguments, parentheses and types that are written
    ok_generic("m := smallest(key: (e => e.len), xs: ls)");
    ok_generic("m := smallest(ls, (&[char] e) => e.len)");
}

#[test]
fn several_lambdas_and_literals_determine_type_arguments_together() {
    let t = ok_generic("n := fold(ls, 0, (acc, e) => acc + e.len)");
    assert_eq!(local_ty(&t, "n"), "usize");
    // a literal takes the expected type before the lambda uses it
    let t = ok_generic("ns := [1u32, 2]\nu64 n = fold(ns, 0, (acc, x) => acc + *x)");
    assert_eq!(local_ty(&t, "acc"), "u64");
    // `g` waits for the result of `f`, which is written after it
    let t = ok_generic("n := pipe(1u8, b => b == 'x', a => { discard a; 'x' })");
    assert_eq!(local_ty(&t, "b"), "char");
    assert_eq!(local_ty(&t, "n"), "u1");
    // from the expected type of the call
    let t = ok_generic("[?u32] ns = map(ls, e => none)");
    assert_eq!(local_ty(&t, "ns"), "[?u32]");
    let t = ok_generic("u16 n = made(x => x, 7)");
    assert_eq!(local_ty(&t, "x"), "u16");
}

/// A mistake with a lambda is one error, which names what is missing.
#[test]
fn open_types_of_lambda_arguments_are_one_error() {
    let src = "u32 run[T](fn u32 (T, u8) f) { 0 }\nu8 main() { discard run((x, mut n) => 1); 0 }";
    let d = error_with(src, "cannot infer the type of lambda parameter `x`");
    assert_eq!(errors_of(src).len(), 1);
    let text = format!("{d:?}");
    assert!(text.contains("neither the other arguments nor the expected type determine `T`"), "{text}");
    assert!(text.contains("write the types, with your type for `T`: `(T x, mut u8 n) => ..`"), "{text}");
    err_labeled(src, "cannot infer the type of lambda parameter `x`", &["parameter `f` is declared here"]);
    // the type arguments that the body would have determined are not reported as well
    assert_eq!(errors_of(&generic_main("m := smallest(ls, e => e.size)")).len(), 1);
    // the lambda leaves the type of its result open
    let src = generic_main("m := map(ls, e => none)");
    err_labeled(&src, "cannot infer the type argument `U` of `map`", &["the result of this lambda does not determine it"]);
    assert_eq!(errors_of(&src).len(), 1);
    // no function at all
    let src = generic_main("m := smallest(ls, 3)");
    err(&src, "mismatched types: expected a function `fn K (&T)`, found `integer literal`");
    assert_eq!(errors_of(&src).len(), 1);
    // another number of parameters
    let src = generic_main("m := smallest(ls, (a, b) => 1)");
    err(&src, "this lambda takes 2 parameters, but the expected function type");
    assert_eq!(errors_of(&src).len(), 1);
}

/// The bounds of a type parameter are checked with the type the lambda gives it.
#[test]
fn bounds_hold_for_the_results_of_lambdas() {
    let src = format!("struct Key(u8 n)\n{}", generic_main("m := smallest(ls, e => Key(1))"));
    err(&src, "the trait bound `Key: Ord` is not satisfied");
    assert_eq!(errors_of(&src).len(), 1);
    let link = error_with(&generic_main("m := smallest(ls, e => e)"), "the trait bound `&[char]: Ord` is not satisfied");
    assert!(format!("{link:?}").contains("use the value the link leads to"), "{link:?}");
}

/// Among several functions with the same name, a lambda selects one with a function type of as many parameters, and a
/// link or a literal one without.
#[test]
fn lambdas_select_an_overload_by_their_form() {
    let src = "u32 count[T: Eq]([]T xs, &T x) { 1 }\nu32 count[T]([]T xs, fn u1 (&T) pred) { 2 }\n\
               u32 count[T]([]T xs, fn u1 (usize, &T) pred) { 3 }\n";
    let main = |body: &str| format!("{src}u8 main() {{ xs := [1u8, 2]\n{body}\n0 }}");
    let t = ok(&main("n := count(xs, x => *x > 1)"));
    assert_eq!(local_ty(&t, "x"), "&u8");
    let t = ok(&main("n := count(xs, (i, x) => i == 0 && *x > 1)"));
    assert_eq!(local_ty(&t, "i"), "usize");
    ok(&main("n := count(xs, &1)"));
    ok(&main("y := 1u8\nl := &y\nn := count(xs, l)"));
    ok(&format!("{src}u1 big(&u8 x) {{ *x > 1 }}\nu8 main() {{ n := count([1u8], big); 0 }}"));
    let wrong = main("n := count(xs, (a, b, c) => true)");
    err(&wrong, "no overload of `count` takes these arguments");
    assert_eq!(errors_of(&wrong).len(), 1);
}
