//! Structs and features that are not supported yet (enums: `enums.rs`).

use super::*;
use crate::datastructures::types::test_plans::{SutTarget, TestMode};

// ------------------------------------------------------------------------------------------------
// structs, fields, constructors
// ------------------------------------------------------------------------------------------------

#[test]
fn constructors() {
    ok(&format!("{}u8 main() {{ a := Point(1, 2); b := Point(y: 2, x: 1); c := new Point(1, 2); 0 }}", POINT));
    err(&format!("{}u8 main() {{ a := Point(1); 0 }}", POINT), "expected 2 arguments, found 1");
    err(&format!("{}u8 main() {{ a := Point(1, true); 0 }}", POINT), "mismatched types: expected `i32`, found `u1`");
    err(&format!("{}u8 main() {{ a := Point(x: 1, z: 2); 0 }}", POINT), "no parameter named `z`");
    err(
        &format!("{}u8 main() {{ a := Point(x: 1, 2); 0 }}", POINT),
        "positional argument cannot follow a named argument",
    );
    ok("@copy struct Marker()\nu8 main() { m := Marker(); 0 }");
}

/// User-defined constructors `Self init(..)` (D71, `docs/language-reference/src/items/structs.md#constructors`).
const CTORS: &str = "@copy struct Point(i32 x, i32 y)\nimpl Point {\n Self init(i32 v) { Self(v, v) }\n \
                     Point init(u1 b) { Point(0, 0) }\n}\n";

#[test]
fn user_defined_constructors_overload_the_field_wise_one() {
    let t = ok(&format!("{}u8 main() {{ a := Point(1); b := Point(true); c := Point(1, 2); d := new Point(3); 0 }}", CTORS));
    let b = main_body(&t);
    assert_eq!(b.exprs.iter().filter(|e| matches!(e.kind, ExprKind::Call { .. })).count(), 3);
    ok("struct B[T](T v)\nimpl B[T] { Self init(T a, T b) { Self(a) } }\nu8 main() { b := B(1u8, 2u8); 0 }");
    // `Self(..)` is always the field-wise constructor, `Q(..)` chooses among all constructors
    let q = "@copy struct Q(u32 v)\nimpl Q { Self init(u8 s) { Self(1) } }\n";
    err(&format!("{}u8 main() {{ q := Q(1); 0 }}", q), "ambiguous call to `Q`");
    ok(&format!("{}u8 main() {{ q := Q(s: 1); r := Q(v: 1); 0 }}", q));
}

/// D143: `@impl(..)` on enums derives `Clone`, `Fmt` and `Eq` from the payload fields of every variant; `Clone`
/// rejects link fields (D138), naming the variant's field.
#[test]
fn derived_traits_of_enums() {
    ok("@impl(Clone, Fmt, Eq)\nenum E(A(i32), B(i32 x, u1 y), C)\nu8 main() { e := E::A(1); f := e.clone(); u1 s = e == f; 0 }");
    ok("@impl(Fmt, Eq)\nenum O[T](S(T v), N)\nu8 main() { a := O::S(1); u1 s = a == O::S(2); 0 }");
    err_labeled(
        "@impl(Clone)\nenum E(A(i32), L(&i32 r))\nu8 main() { 0 }",
        "`Clone` cannot be implemented for `E`: it has fields that hold links",
        &["field `r` of variant `L` holds a link (`&i32`)"],
    );
    err("@impl(Eq)\nenum E(A(*i32))\nu8 main() { 0 }", "payload 1 of variant `A` of type `*i32` does not implement `Eq`");
    err(
        "use std.cmp\n@impl(Eq)\nenum E(A(i32))\nimpl cmp::Eq for E { u1 .eq(&Self o) { true } }\nu8 main() { 0 }",
        "`E` is declared `@impl(Eq)` and cannot implement `Eq` explicitly too",
    );
    ok("@impl(Ord)\nenum E(A(i32), B)\nu8 main() { u1 b = E::A(1) < E::B; 0 }");
}

/// D140: an `init` with exactly the field types replaces the field-wise constructor for every call `T(..)` (also in
/// the type's module and with `new`); `Self(..)` stays the field-wise constructor, and `T(..)` inside the `init` that
/// it would call again is warned about.
#[test]
fn constructors_with_the_field_types_replace_the_field_wise_one() {
    let src = "@copy struct P(i32 x, i32 y)\nimpl P { Self init(i32 x, i32 y) { Self(x * 2, y) } }\n";
    let t = ok(&format!("{src}u8 main() {{ a := P(1, 2); b := P(y: 2, x: 1); c := new P(3, 4); 0 }}"));
    let b = main_body(&t);
    assert_eq!(b.exprs.iter().filter(|e| matches!(e.kind, ExprKind::Call { .. })).count(), 3, "every call goes to `init`");
    assert!(!b.exprs.iter().any(|e| matches!(e.kind, ExprKind::StructInit { .. })));
    let recursive = "@copy struct P(i32 x)\nimpl P { Self init(i32 x) { P(x) } }\nu8 main() { 0 }";
    warn(recursive, "`P(..)` calls this constructor itself [a constructor with the field types replaces the field-wise one");
    ok("@copy struct P(i32 x)\nimpl P { Self init(i32 x) { Self(x) } }\nu8 main() { p := P(1); 0 }");
}

#[test]
fn malformed_constructors_are_reported() {
    err("@copy struct P(i32 x)\nimpl P { u0 mut.init(u8 a) {} }\nu8 main() { 0 }", "must be declared as `Self init(..)`");
    err("@copy struct P(i32 x)\nimpl P { i32 init(u8 a) { 1 } }\nu8 main() { 0 }", "must be declared as `Self init(..)`");
    err("@copy enum E(A)\nimpl E { u0 mut.init(u8 a) {} }\nu8 main() { 0 }", "must be declared as `Self init(..)`");
    err(
        "@copy struct P(u8 a)\next P as Q\nimpl Q { Self init(u1 b) { Q(P(1)) } }\nu8 main() { 0 }",
        "only structs and enums can declare a constructor `init` [`T(..)` builds a value of a struct or an enum",
    );
    err(
        "@copy struct P(i32 x)\nimpl P { override Self init(i32 a) { Self(a) } }\nu8 main() { 0 }",
        "`override` is only allowed in trait impls",
    );
    let src = "@copy struct P(i32 x)\nimpl P { @implicit_discardable\n Self init(u8 a) { Self(1) } }\nu8 main() { 0 }";
    err(src, "a constructor cannot be `@implicit_discardable` [a constructor's whole purpose is the value it returns");
    assert_eq!(fixed(src, "@implicit_discardable"), "@copy struct P(i32 x)\nimpl P { \n Self init(u8 a) { Self(1) } }\nu8 main() { 0 }");
}

#[test]
fn constructors_are_only_called_through_their_type() {
    err(&format!("{}u8 main() {{ p := Point::init(1); 0 }}", CTORS), "the constructor `Point::init` cannot be named");
    err(&format!("{}u8 main() {{ f := Point::init; 0 }}", CTORS), "cannot be named");
    err(&format!("{}u8 main() {{ p := Point(1); q := p.init(2); 0 }}", CTORS), "call it as `Point(..)`");
}

#[test]
fn fallible_constructors_must_be_handled() {
    let src = "@copy enum E( BAD )\n@copy struct P(i32 x)\nimpl P { Self init(u8 a) !E { Self(1) } }\n";
    ok(&format!("{}u8 main() {{ p := P(1u8)!!; q := new (P(2u8) catch {{ P(0) }}); 0 }}", src));
    // a constructor's outcome is handled where a value is expected (`p := P(1u8)` stores it as a result, D228)
    err(&format!("{}u8 main() {{ P p = P(1u8); 0 }}", src), "unhandled errors of `E` from call to the constructor `P(..)`");
}

#[test]
fn named_args_reordered_keep_source_order() {
    let t = ok(&format!("{}u8 main() {{ b := Point(y: 2, x: 1); 0 }}", POINT));
    let b = main_body(&t);
    // the arguments are evaluated into temporaries in source order
    assert!(b.locals.iter().any(|l| l.name == "<arg>"));
}

#[test]
fn field_access_and_autoderef() {
    let t = ok(&format!(
        "{}i32 f(&Point p) {{ p.x }}\ni32 g(*Point p) {{ p.y }}\ni32 h(&&Point p) {{ p.x }}\nu8 main() {{ 0 }}",
        POINT
    ));
    let derefs =
        t.bodies.values().flat_map(|b| b.exprs.iter()).filter(|e| matches!(e.kind, ExprKind::Deref(_))).count();
    assert!(derefs >= 4);
    err(&format!("{}i32 f(&Point p) {{ p.z }}\nu8 main() {{ 0 }}", POINT), "no field `z` on type `Point`");
}

#[test]
fn field_mutability() {
    err(&format!("{}u8 main() {{ Point q = Point(3, 4); q.x = 0; 0 }}", POINT), "`q` is not declared `mut`");
    ok(&format!("{}u8 main() {{ mut Point p = Point(1, 2); p.x = 5; &mut i32 rx = &mut p.x; 0 }}", POINT));
    err(&format!("{}u0 f(&Point p) {{ p.x = 1; }}\nu8 main() {{ 0 }}", POINT), "immutable link `&Point`");
    ok(&format!("{}u0 f(&mut Point p) {{ p.x = 1; }}\nu8 main() {{ 0 }}", POINT));
    // owners: the mutability of the target is part of the owner type, the place only decides reassignment
    ok(&format!("{}u8 main() {{ p := new Point(1, 2); p.x = 3; 0 }}", POINT));
    err(&format!("{}u8 main() {{ mut *Point p = new Point(1, 2); p.x = 3; 0 }}", POINT), "read-only owner `*Point`");
    ok(&format!("{}u8 main() {{ mut *Point p = new Point(1, 2); p = new Point(3, 4); 0 }}", POINT));
    err(
        &format!("{}u8 main() {{ *mut Point p = new Point(1, 2); p = new Point(3, 4); 0 }}", POINT),
        "`p` is not declared `mut`",
    );
    err(&format!("{}u8 main() {{ Point a = Point(1, 2); r := &mut a; 0 }}", POINT), "cannot create a mutable link");
}

#[test]
fn struct_rules() {
    err("@copy struct Bad(u32 v, ?Bad next)\nu8 main() { 0 }", "`Bad` contains itself");
    ok("struct Node(u32 v, ?*Node next)\nu8 main() { 0 }");
    err("@copy struct S(u0 x)\nu8 main() { 0 }", "a field cannot have type `u0`");
    err("@copy struct Holder(*u32 p)\nu8 main() { 0 }", "which is not a copy type");
}

/// The fields of a `@copy struct` are copy types (`docs/language-reference/src/items/structs.md`).
#[test]
fn copy_types_hold_copy_types_only() {
    ok("@copy enum Color(Red, Green)\n@copy struct S(i32 a, &i32 r, ?u8 o, [f32; 2] xy, Color c, ?&mut S next)\n\
        u8 main() { v := 1; a := S(1, &v, none, [1.0, 2.0], Color::Red, none); b := a; c := a; 0 }");
    ok("@copy struct P(i32 x)\n@copy struct Line(P from, P to)\nu8 main() { 0 }");
    ok("@copy struct P(i32 x)\nstruct Shape(P origin, *P extent, [P] points, ?*Shape next)\nu8 main() { 0 }");
    err_labeled(
        "@copy struct Holder(*u32 p)\nu8 main() { 0 }",
        "field `p` of the copy type `Holder` has type `*u32`, which is not a copy type [the values of a copy type are \
         duplicated bit by bit, so it can only hold copy types; hint: remove `@copy` to make `Holder` a move type]",
        &["`Holder` is declared a copy type here"],
    );
    err("@copy struct S([u8] bytes)\nu8 main() { 0 }", "field `bytes` of the copy type `S` has type `[u8]`");
    err("@affine struct C(i32 v)\n@copy struct S(C c)\nu8 main() { 0 }", "field `c` of the copy type `S` has type `C`");
    err("@affine struct C(i32 v)\n@copy struct S(?C c)\nu8 main() { 0 }", "field `c` of the copy type `S` has type `?C`");
    err("@copy struct S(Future[i32] p)\nu8 main() { 0 }", "field `p` of the copy type `S` has type `Future[i32]`");
    err("@copy enum E(A(*i32))\nu8 main() { 0 }", "payload 1 of variant `A` of the copy type `E` has type `*i32`");
    err("@copy enum E(R(*i32 p))\nu8 main() { 0 }", "field `p` of variant `R` of the copy type `E` has type `*i32`");
    err_labeled(
        "@copy struct F(i32 fd)\nimpl F { @implicit pub u0 drop(Self self) { } }\nu8 main() { 0 }",
        "the copy type `F` cannot have a destructor [the values of a copy type are duplicated bit by bit and never \
         destroyed; hint: remove `@copy` to make `F` a move type with a destructor]",
        &["`F` is declared a copy type here"],
    );
}

/// `@clone` was replaced by `@impl(Clone)`; `@copy` and `@linear` are for structs and enums (D146).
#[test]
fn removed_and_misplaced_type_attributes() {
    err("@clone\nstruct C(*i32 v)\nu8 main() { 0 }", "hint: write `@impl(Clone)`");
    err("@copy\nu8 main() { 0 }", "`@copy` cannot be written on functions [`@copy` applies to structs and enums");
    err("@linear\nmut i32 n = 0\nu8 main() { 0 }", "`@linear` cannot be written on global variables");
    warn("@impl(Clone)\n@copy enum E(A)\nu8 main() { 0 }", "`@impl(Clone)` is redundant: `E` is a copy type");
    err("@impl(Clone)\nu8 main() { 0 }", "`@impl` cannot be written on functions");
    // the attribute table (`datastructures::attributes`): unknown attributes and attributes in the wrong place
    err("@tls\nstruct S(i32 v)\nu8 main() { 0 }", "`@tls` cannot be written on structs [`@tls` applies to global variables");
    err("@inmpl(Clone)\nstruct S(i32 v)\nu8 main() { 0 }", "unknown attribute `@inmpl` [hint: did you mean `@impl`?");
    ok("extern \"C\" { @stack_size(256_000) i32 abs(i32 x) }\nu8 main() { 0 }");
    err("@stack_size(100)\nu0 f() {}\nu8 main() { 0 }", "applies only to functions of `extern` blocks");
    for wrong in ["", "()", "(0)", "(\"16\")", "(1, 2)", "(1u8)"] {
        let source = format!("extern \"C\" {{ @stack_size{wrong} i32 abs(i32 x) }}\nu8 main() {{ 0 }}");
        err(&source, "takes the number of bytes that the function needs at most");
    }
    err("@foo\nu8 main() { 0 }", "the attributes of functions are `@implements`, `@implicit`, `@implicit_discardable`, `@entry_hook`, `@export`, `@noescape`, `@stack_size`, `@static`, `@strict`");
    // `@readonly` is a contract of the compiler with the foreign functions of its own library
    err("extern \"C\" {\n @readonly usize ex_len(#u8 p)\n}\nu8 main() { 0 }", "`@readonly` applies only to functions of `extern` blocks of the standard library");
    err("@readonly\nu8 main() { 0 }", "`@readonly` applies only to functions of `extern` blocks of the standard library");
    err("@!stric\nu8 main() { 0 }", "unknown attribute `@stric` [hint: did you mean `@strict`?");
    err("@!tls\nu8 main() { 0 }", "`@tls` cannot be written on modules");
    err("@copy struct S(i32 v)\nimpl S {\n @tls\n u0 f() {}\n}\nu8 main() { 0 }", "`@tls` cannot be written on functions");
    assert_eq!(fixed("@foo\nu8 main() { 0 }", "unknown attribute"), "u8 main() { 0 }");
    ok("@!strict\n@implicit_discardable\nu8 main() { 0 }\n@tls\nmut i32 n = 0");
}

/// Destructors are explicit unless they are `@implicit`: an explicit one is only called explicitly, an implicit one
/// never (`docs/language-reference/src/ownership/lifecycle.md#destructors`).
#[test]
fn destructors_are_called_explicitly_only_if_explicit() {
    let t = ok("@linear struct F(i32 fd)\nimpl F {\n u0 drop(Self self) { }\n}\nu8 main() { F::drop(F(1))\n 0 }");
    assert!(t.structs.values().any(|s| s.destructor.is_some_and(|d| !d.implicit && !d.provided)));
    err_labeled(
        "struct F(i32 fd)\nimpl F { @implicit pub u0 drop(Self self) { } }\nu8 main() { F::drop(F(1))\n 0 }",
        "the destructor `F::drop` cannot be called explicitly",
        &["the destructor is declared `@implicit` here"],
    );
    err(
        "@copy struct F(i32 fd)\nimpl F {\n @implicit\n u0 close(Self self) { }\n}\nu8 main() { 0 }",
        "`@implicit` can only be used on destructors and constructors of a type's inherent impl [`@implicit u0 drop",
    );
    let explicit = "@linear struct F(i32 fd)\nimpl F {\n @explicit\n u0 drop(Self self) { }\n}\nu8 main() { 0 }";
    err(explicit, "the attribute `@explicit` does not exist [destructors are explicit by default now");
    assert_eq!(fixed(explicit, "`@explicit`"), "@linear struct F(i32 fd)\nimpl F {\n u0 drop(Self self) { }\n}\nu8 main() { 0 }");
    err(
        "struct F(i32 fd)\nimpl F { @implicit pub u0 drop(mut Self self) { } }\nu8 main() { 0 }",
        "the receiver of an `@implicit` destructor cannot be `mut`",
    );
}

/// `@implicit(on_error)` marks an explicit destructor that also runs on error exits: the type stays linear, the
/// destructor callable (`docs/language-reference/src/errors.md#error-path-destructors`).
#[test]
fn error_path_destructors_stay_explicit() {
    let t = ok("@linear struct F(i32 fd)\nimpl F {\n @implicit(on_error) u0 drop(Self self) { }\n}\nu8 main() { F(1)->drop()\n 0 }");
    assert!(t.structs.values().any(|s| s.destructor.is_some_and(|d| d.on_error == Some(d.def) && !d.implicit && !d.provided)));
    let bad = "@linear struct F(i32 fd)\nimpl F {\n @implicit(always) u0 drop(Self self) { }\n}\nu8 main() { 0 }";
    err_labeled(bad, "the only argument of `@implicit` is `on_error`", &["in this attribute"]);
    let both = "@linear struct F(i32 fd)\nimpl F {\n @implicit @implicit(on_error) u0 drop(Self self) { }\n}\nu8 main() { 0 }";
    err(both, "exclude each other [`@implicit` makes the type affine (destroyed implicitly everywhere)");
    err(
        "@copy struct F(i32 fd)\nimpl F {\n @implicit(on_error)\n u0 close(Self self) { }\n}\nu8 main() { 0 }",
        "`F::close` is marked `@implicit(on_error)`, but `F` is not linear [values of `F` may be destroyed implicitly",
    );
    err(
        "u0 f(i32 x) {}\n@implicit(on_error) u0 g(i32 x) {}\nu8 main() { 0 }",
        "`@implicit` can only be used on destructors",
    );
}

/// D226: `@implicit(on_error)` may mark another consuming method of a linear type; it becomes the type's error-path
/// release, next to the destructor (here the provided one).
#[test]
fn error_path_releases_may_be_any_consuming_method() {
    let t = ok("@linear struct F(i32 fd)\nimpl F {\n @implicit(on_error) u0 abort(Self self) { }\n}\nu8 main() { F(1)->abort()\n 0 }");
    // the only provided destructor with an error-path release (the library has written ones)
    let d = t.structs.values().find_map(|s| s.destructor.filter(|d| d.provided && d.on_error.is_some())).expect("F's");
    assert!(!d.implicit && d.on_error.is_some_and(|m| m != d.def), "{d:?}");
    let bad = "@linear struct F(i32 fd)\nimpl F {\n @implicit(on_err) u0 abort(Self self) { }\n}\nu8 main() { 0 }";
    err_labeled(bad, "the only argument of `@implicit` is `on_error`", &["in this attribute"]);
    let mutable = "@linear struct F(i32 fd)\nimpl F {\n @implicit(on_error) u0 abort(&mut Self self) { }\n}\nu8 main() { 0 }";
    err_labeled(mutable, "an error-path destructor must be declared as `u0 abort(Self self)`", &["marked as the error-path destructor here"]);
}

/// D-2026-12-25y: the arguments of `@static` and `@strict` are categories of checks or `all`.
#[test]
fn static_mode_arguments_are_checked() {
    let src = "@static(bound)\nu8 main() { 0 }";
    let msg = "the arguments of `@static` are `all` or a comma-separated list of `memory`, `bounds`, `arith`, `stack` and `contract`";
    err_labeled(src, msg, &["this names no category of runtime checks", "static mode is declared here"]);
    ok("@static(memory, bounds, arith)\nu8 main() { 0 }");
    ok("@static(contract)\nu8 main() { 0 }");
    ok("@!static(all)\nu8 main() { 0 }");
    let src = "@strict(bound)\nu8 main() { 0 }";
    let msg = "the arguments of `@strict` are `all` or a comma-separated list of `memory`, `bounds`, `arith`, `stack` and `contract`";
    err_labeled(src, msg, &["this names no category of runtime checks", "strict mode is declared here"]);
    ok("@strict\nu8 main() { 0 }");
    ok("@strict(bounds, arith, stack)\nu8 main() { 0 }");
    ok("@!strict(all)\nu8 main() { 0 }");
}

/// `@entry_hook` prepares a SAL port before `main`: a program's own module cannot declare one.
#[test]
fn entry_hooks_only_in_sal_modules() {
    err("@entry_hook\nu0 setup() {}\nu8 main() { 0 }", "`@entry_hook` is only allowed in modules of `sal`");
}

/// A struct without a field list is an opaque type of a SAL reference module; anywhere else it is an error.
#[test]
fn opaque_structs_only_in_reference_modules() {
    err("pub struct Handle\nu8 main() { 0 }", "the struct `Handle` has no field list");
}

/// `@test` functions: `u0 name()`, not `pub`, not a member; no code calls them or takes their address.
#[test]
fn test_functions() {
    let t = ok("@test\nu0 adds() { }\n@test\nu0 more() { }\nu8 main() { 0 }");
    assert_eq!(t.tests.len(), 2);
    for (decl, why) in [
        ("@test\nu32 f() { 1 }", "returns `u0` and has no type parameters"),
        ("@test\nu0 f[T](T a) { }", "returns `u0` and has no type parameters"),
        ("@test\npub u0 f() { }", "neither `pub` nor `unsafe`"),
        ("@copy enum E(A)\n@test\nu0 f() !E { }", "cannot fail with an error"),
        ("struct S(u32 a)\nimpl S { @test\n u0 f() { } }", "a function of a module"),
    ] {
        err(&format!("{decl}\nu8 main() {{ 0 }}"), why);
    }
    err_labeled(
        "@test\nu0 t() { }\nu8 main() { t()\n 0 }",
        "the test `t` cannot be called or used as a value",
        &["`t` is declared `@test` here"],
    );
    err("@test\nu0 t() { }\nu8 main() { f := t\n f()\n 0 }", "the test `t` cannot be called or used as a value");
}

/// Parameterized tests: inputs of enumerable types with evaluable conditions, the modes of `@test(..)` and the
/// globals made inputs by `test::any()` (0.2.7).
#[test]
fn parameterized_tests() {
    let src = "use std.test\nenum Color(Red, Green)\n@tls mut u32 limit = 5\n\
               @test\nu0 a(u64 n: n <= 92, u1 flag, char c, Color k) { }\n\
               @test(exhaustive)\nu0 b(u8 x) { }\n@test(sample = 50, seed = 3)\nu0 sampled(i32 x: x > -4 && x * 2 < 9) { }\n\
               @test\nu0 d(u8 k) {\n    limit = test::any()\n}\n@test\nu0 plain() { }\nu8 main() { 0 }";
    let t = ok(src);
    let modes: Vec<TestMode> = t.tests.iter().filter_map(|d| t.test_plans.get(d)).map(|p| p.mode).collect();
    assert_eq!(modes, vec![TestMode::Auto, TestMode::Exhaustive, TestMode::Sample { count: 50, seed: Some(3) }, TestMode::Auto]);
    assert_eq!(t.test_plans.values().map(|p| p.globals.len()).sum::<usize>(), 1);
    assert_eq!(t.test_plans.len(), 4, "a test without inputs has no plan");
    for (decl, why) in [
        ("@test\nu0 f(f64 x) { }", "whose values the test runner cannot choose"),
        ("@test\nu0 f([]u8 s) { }", "whose values the test runner cannot choose"),
        ("u1 even(u32 x) { x % 2 == 0 }\n@test\nu0 f(u32 x: even(x)) { }", "cannot evaluate this precondition"),
        ("@test(exhaustive)\nu0 f() { }", "chooses inputs, but the test `f` has none"),
        ("@test(sample = 0)\nu0 f(u8 x) { }", "a sample of no inputs"),
        ("@test(seed = 1)\nu0 f(u8 x) { }", "give its size with `sample = <count>`"),
        ("@test(sample = 5, sample = 6)\nu0 f(u8 x) { }", "`sample` is given twice"),
        ("@test(rounds = 5)\nu0 f(u8 x) { }", "`rounds` is no argument of `@test`"),
        ("use std.test\nu32 LIMIT = 5\n@test\nu0 f() {\n LIMIT = test::any()\n}", "is not mutable"),
        ("use std.test\n@tls mut u32 g = 5\n@test\nu0 f() {\n g = test::any()\n g = test::any()\n}", "an input of the test already"),
        ("use std.test\n@tls mut u32 g = 5\nu0 f() {\n g = test::any()\n}", "only allowed as the value of a test's global input"),
        ("use std.test\n@tls mut u32 g = 5\n@test\nu0 f(u1 b) {\n if b { g = test::any() }\n}", "only allowed as the value"),
        ("use std.test\n@test\nu0 f() {\n any := test::any[u32]\n _ := any()\n}", "only allowed as the value"),
        ("use std.test\nu32 call(fn() u32 f) { f() }\nu32 g() { call(test::any[u32]) }", "only allowed as the value"),
        ("use std.test\nu32 G = test::any()", "only allowed as the value"),
    ] {
        err(&format!("{decl}\nu8 main() {{ 0 }}"), why);
    }
}

/// `@test(sut = ..)` (D-2026-12-21i): the systems under test of a test — functions, methods, types or modules, alone
/// or in a list — next to the arguments that choose the inputs. A path that names nothing is an error that says so.
#[test]
fn systems_under_test() {
    let src = "struct Stack(u32 n)\nimpl Stack { u0 mut.push() { this.n += 1 } }\nu32 twice(u32 x) { x * 2 }\n\
               @test(sut = twice)\nu0 a() { }\n@test(sut = [Stack, Stack::push], exhaustive)\nu0 b(u1 x) { }\n\
               @test(sample = 5, sut = twice)\nu0 c(u8 x) { }\n@test\nu0 d() { }\nu8 main() { 0 }";
    let t = ok(src);
    let suts: Vec<usize> = t.tests.iter().map(|d| t.test_suts.get(d).map_or(0, Vec::len)).collect();
    assert_eq!(suts, vec![1, 2, 1, 0]);
    assert!(t.test_suts.values().flatten().all(|s| matches!(s, SutTarget::Item(_))));
    let modes: Vec<TestMode> = t.tests.iter().filter_map(|d| t.test_plans.get(d)).map(|p| p.mode).collect();
    assert_eq!(modes, vec![TestMode::Exhaustive, TestMode::Sample { count: 5, seed: None }]);
    for (decl, why) in [
        ("@test(sut = nothing)\nu0 f() { }", "`sut` names `nothing`, which is not a function, type or module"),
        ("@test(sut = 3)\nu0 f() { }", "`sut` takes the path of a function, type or module"),
        ("u0 g() { }\n@test(sut = g, sut = g)\nu0 f() { }", "`sut` is given twice"),
        ("u0 g() { }\n@test(sut = [])\nu0 f() { }", "`sut` lists no system under test"),
    ] {
        err(&format!("{decl}\nu8 main() {{ 0 }}"), why);
    }
}
