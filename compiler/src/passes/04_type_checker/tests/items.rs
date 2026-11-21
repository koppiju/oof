//! Structs and features that are not supported yet (enums: `enums.rs`).

use super::*;

// ------------------------------------------------------------------------------------------------
// structs, fields, constructors
// ------------------------------------------------------------------------------------------------

#[test]
fn constructors() {
    ok(&format!("{}u8 main() {{ a := Point(1, 2); b := Point(y: 2, x: 1); c := new Point(1, 2); 0 }}", POINT));
    err(&format!("{}u8 main() {{ a := Point(1); 0 }}", POINT), "expected 2 arguments, found 1");
    err(&format!("{}u8 main() {{ a := Point(1, true); 0 }}", POINT), "mismatched types: expected `i32`, found `bool`");
    err(&format!("{}u8 main() {{ a := Point(x: 1, z: 2); 0 }}", POINT), "no parameter named `z`");
    err(
        &format!("{}u8 main() {{ a := Point(x: 1, 2); 0 }}", POINT),
        "positional argument cannot follow a named argument",
    );
    ok("struct Marker()\nu8 main() { m := Marker(); 0 }");
}

/// User-defined constructors `Self init(..)` (D71, `docs/book/src/items/structs.md#constructors`).
const CTORS: &str = "struct Point(i32 x, i32 y)\nimpl Point {\n Self init(i32 v) { Self(v, v) }\n \
                     Point init(bool b) { Point(0, 0) }\n}\n";

#[test]
fn user_defined_constructors_overload_the_field_wise_one() {
    let t = ok(&format!("{}u8 main() {{ a := Point(1); b := Point(true); c := Point(1, 2); d := new Point(3); 0 }}", CTORS));
    let b = main_body(&t);
    assert_eq!(b.exprs.iter().filter(|e| matches!(e.kind, ExprKind::Call { .. })).count(), 3);
    ok("class B[T](T v)\nimpl[T] B[T] { Self init(T a, T b) { Self(a) } }\nu8 main() { b := B(1u8, 2u8); 0 }");
    // `Self(..)` is always the field-wise constructor, `Q(..)` chooses among all constructors
    let q = "struct Q(u32 v)\nimpl Q { Self init(u8 s) { Self(1) } }\n";
    err(&format!("{}u8 main() {{ q := Q(1); 0 }}", q), "ambiguous call to `Q`");
    ok(&format!("{}u8 main() {{ q := Q(s: 1); r := Q(v: 1); 0 }}", q));
}

#[test]
fn malformed_constructors_are_reported() {
    err("struct P(i32 x)\nimpl P { Self init(i32 a) { Self(a) } }\nu8 main() { 0 }", "are the field types");
    err("struct P(i32 x)\nimpl P { u0 mut.init(u8 a) {} }\nu8 main() { 0 }", "must be declared as `Self init(..)`");
    err("struct P(i32 x)\nimpl P { i32 init(u8 a) { 1 } }\nu8 main() { 0 }", "must be declared as `Self init(..)`");
    err("enum E { A }\nimpl E { Self init(u8 a) { E::A } }\nu8 main() { 0 }", "only structs and classes");
    err(
        "struct P(i32 x)\nimpl P { override Self init(i32 a) { Self(a) } }\nu8 main() { 0 }",
        "`override` is only allowed in trait impls",
    );
    err(
        "struct P(i32 x)\nimpl P { @implicit\n Self init(u8 a) { Self(1) } }\nu8 main() { 0 }",
        "`@implicit` constructors are not supported yet",
    );
}

#[test]
fn constructors_are_only_called_through_their_type() {
    err(&format!("{}u8 main() {{ p := Point::init(1); 0 }}", CTORS), "the constructor `Point::init` cannot be named");
    err(&format!("{}u8 main() {{ f := Point::init; 0 }}", CTORS), "cannot be named");
    err(&format!("{}u8 main() {{ p := Point(1); q := p.init(2); 0 }}", CTORS), "call it as `Point(..)`");
}

#[test]
fn fallible_constructors_must_be_handled() {
    let src = "errset E { BAD }\nstruct P(i32 x)\nimpl P { Self init(u8 a) !E { Self(1) } }\n";
    ok(&format!("{}u8 main() {{ p := P(1u8)!!; q := new P(2u8) catch {{ P(0) }}; 0 }}", src));
    err(&format!("{}u8 main() {{ p := P(1u8); 0 }}", src), "unhandled errors of `E` from call to the constructor `P(..)`");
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
    // owners: inherited mutability
    err(&format!("{}u8 main() {{ p := new Point(1, 2); p.x = 3; 0 }}", POINT), "target of an owner");
    ok(&format!("{}u8 main() {{ mut p := new Point(1, 2); p.x = 3; 0 }}", POINT));
    err(&format!("{}u8 main() {{ Point a = Point(1, 2); r := &mut a; 0 }}", POINT), "cannot create a mutable link");
}

#[test]
fn struct_rules() {
    err("struct Bad(u32 v, ?Bad next)\nu8 main() { 0 }", "`Bad` contains itself");
    ok("class Node(u32 v, ?*Node next)\nu8 main() { 0 }");
    err("struct S(u0 x)\nu8 main() { 0 }", "a field cannot have type `u0`");
    err("struct Holder(*u32 p)\nu8 main() { 0 }", "which is not a copy type");
}

/// A struct is always a copy type, a class is always moved (`docs/book/src/items/structs.md`,
/// `docs/book/src/items/classes.md`).
#[test]
fn structs_are_copy_types_and_classes_are_not() {
    ok("enum Color { Red, Green }\nstruct S(i32 a, &i32 r, ?u8 o, [f32; 2] xy, Color c, ?&mut S next)\n\
        u8 main() { v := 1; a := S(1, &v, none, [1.0, 2.0], Color::Red, none); b := a; c := a; 0 }");
    ok("struct P(i32 x)\nstruct Line(P from, P to)\nu8 main() { 0 }");
    ok("struct P(i32 x)\nclass Shape(P origin, *P extent, [P] points, ?*Shape next)\nu8 main() { 0 }");
    err(
        "struct Holder(*u32 p)\nu8 main() { 0 }",
        "field `p` of the struct `Holder` has type `*u32`, which is not a copy type [a struct is always a copy type; \
         declare `Holder` as `class` to give it move semantics]",
    );
    err("struct S([u8] bytes)\nu8 main() { 0 }", "field `bytes` of the struct `S` has type `[u8]`");
    err("class C(i32 v)\nstruct S(C c)\nu8 main() { 0 }", "field `c` of the struct `S` has type `C`");
    err("class C(i32 v)\nstruct S(?C c)\nu8 main() { 0 }", "field `c` of the struct `S` has type `?C`");
    err("struct S(Promise[i32] p)\nu8 main() { 0 }", "field `p` of the struct `S` has type `Promise[i32]`");
    err(
        "struct F(i32 fd)\nimpl F { u0 drop(Self self) { } }\nu8 main() { 0 }",
        "the struct `F` cannot have a destructor [a struct is always a copy type; declare `F` as `class`",
    );
    ok("class F(i32 fd)\nimpl F { u0 drop(Self self) { } }\nu8 main() { 0 }");
}

/// `@copy` and `@clone` were replaced by `struct`/`class` and `@impl(Clone)`; `@impl` is for structs and classes.
#[test]
fn removed_and_misplaced_type_attributes() {
    err("@copy\nstruct S(i32 v)\nu8 main() { 0 }", "the attribute `@copy` does not exist [a `struct` is always a copy type");
    err("@clone\nclass C(*i32 v)\nu8 main() { 0 }", "the attribute `@clone` does not exist [write `@impl(Clone)`");
    err("@copy\nenum E { A }\nu8 main() { 0 }", "the attribute `@copy` does not exist");
    err("@impl(Clone)\nenum E { A }\nu8 main() { 0 }", "`@impl` is only allowed on structs and classes");
    err("@impl(Clone)\nu8 main() { 0 }", "`@impl` is only allowed on structs and classes");
}

/// Destructors run implicitly and cannot be called, unless they are `@explicit`
/// (`docs/book/src/ownership/lifecycle.md#destructors`).
#[test]
fn destructors_are_called_explicitly_only_if_explicit() {
    let t = ok("class F(i32 fd)\nimpl F {\n @explicit\n u0 drop(Self self) { }\n}\nu8 main() { F::drop(F(1))\n 0 }");
    assert!(t.structs.values().any(|s| s.destructor.is_some_and(|d| d.explicit)));
    err(
        "class F(i32 fd)\nimpl F { u0 drop(Self self) { } }\nu8 main() { F::drop(F(1))\n 0 }",
        "the destructor `F::drop` cannot be called explicitly",
    );
    err(
        "struct F(i32 fd)\nimpl F {\n @explicit\n u0 close(Self self) { }\n}\nu8 main() { 0 }",
        "`@explicit` can only be used on destructors",
    );
}

// ------------------------------------------------------------------------------------------------
// unsupported features
// ------------------------------------------------------------------------------------------------

#[test]
fn unsupported_features_are_reported() {
    err_main("f := fn u32 { 11 }", "lambdas are not supported yet");
}
