//! Members of impls for some instances of a generic type (D131, `impl_instances.rs`): every way to name or reach a
//! function, constant, constructor or destructor takes the one of the instance at hand, never that of another instance.

use super::*;

/// `L` with the same members in the impls of two instances.
const TWO: &str = "struct L[T](T x)\n\
    impl L[u8] {\n pub usize N = 1\n pub usize M = Self::N + 1\n pub [u8; 1] id() { [0; 1] }\n @pure pub u1 ok(usize i) { i < Self::N }\n}\n\
    impl L[u16] {\n pub usize N = 5\n pub usize M = Self::N + 1\n pub [u8; 5] id() { [0; 5] }\n @pure pub u1 ok(usize i) { i < Self::N }\n}\n";

/// `L` with members in the impl of `L[u8]` only.
const ONE: &str = "struct Big(u64 a, u64 b)\nstruct L[T]([T] xs)\n\
    impl L[u8] {\n pub usize N = 1\n pub usize id() { 1 }\n pub usize take(Self self) { 1 }\n \
    @pure pub u1 ok(usize i) { i < 1 }\n pub Self init(usize n) { Self(new [0u8]) }\n}\n";

/// The type of the local `name` of `main`.
fn local_ty(t: &Typed, name: &str) -> String {
    let l = main_body(t).locals.iter().find(|l| l.name == name).unwrap_or_else(|| panic!("no local {name}"));
    ty_name(t, l.ty)
}

/// The type arguments of the instance that the local `name` of `main` has as its type.
fn local_args(t: &Typed, name: &str) -> Vec<String> {
    let l = main_body(t).locals.iter().find(|l| l.name == name).unwrap_or_else(|| panic!("no local {name}"));
    match t.types.kind(l.ty) {
        TyKind::Struct { args, .. } | TyKind::Enum { args, .. } | TyKind::Ext { args, .. } => args.iter().map(|a| ty_name(t, *a)).collect(),
        k => panic!("`{name}` is no instance: {k:?}"),
    }
}

/// Every form of a path to a member of `L[u16]` names the member of its impl.
#[test]
fn paths_name_the_members_of_their_instance() {
    let names = "use L[u16] as V\nuse V as W\next L[u16] as X\nuse L[T] as G[T: Affine]\n";
    for path in ["L[u16]", "V", "W", "X", "G[u16]"] {
        let t = ok(&format!(
            "{TWO}{names}u8 main() {{ a := {path}::id()\n f := {path}::id\n b := f()\n c := [0u8; {path}::N]\n d := [0u8; {path}::M]\n 0 }}"
        ));
        for (name, len) in [("a", 5), ("b", 5), ("c", 5), ("d", 6)] {
            assert_eq!(local_ty(&t, name), format!("[u8; {len}]"), "{path} {name}");
        }
        err(&format!("{ONE}{}u8 main() {{ {path}::id()\n 0 }}", names.replace("u16", "Big")).replace("u16", "Big"), "`id` is not defined for");
        err(&format!("{ONE}{}u8 main() {{ f := {path}::id\n 0 }}", names.replace("u16", "Big")).replace("u16", "Big"), "`id` is not defined for");
        err(&format!("{ONE}{}u8 main() {{ {path}::N as u8 }}", names.replace("u16", "Big")).replace("u16", "Big"), "`N` is not defined for");
        err(&format!("{ONE}{}u0 f(usize i: {path}::ok(i)) {{ }}\nu8 main() {{ 0 }}", names.replace("u16", "Big")).replace("u16", "Big"), "`ok` is not defined for");
    }
}

/// In an impl, `Self` is the instance of the impl.
#[test]
fn self_names_the_members_of_its_impl() {
    let t = ok("struct L[T](T x)\n\
        impl L[u8] { pub [u8; 1] id() { [0; 1] }\n pub fn [u8; 1] () f() { Self::id } }\n\
        impl L[u16] { pub [u8; 5] id() { [0; 5] }\n pub fn [u8; 5] () f() { Self::id } }\n\
        u8 main() { a := L[u16]::f()()\n 0 }");
    assert_eq!(local_ty(&t, "a"), "[u8; 5]");
}

/// A path without type arguments does not choose among the impls of several instances.
#[test]
fn paths_without_an_instance_are_ambiguous() {
    err(&format!("{TWO}u8 main() {{ L::id()\n 0 }}"), "ambiguous call to `L::id`");
    err(&format!("{TWO}u0 f(usize i: L::ok(i)) {{ }}\nu8 main() {{ 0 }}"), "ambiguous call to `L::ok`");
    err("struct L[T](T x)\nimpl L[u8] { pub u32 id() { 1 } }\nimpl L[u16] { pub u32 id() { 2 } }\n\
         u8 main() { fn u32 () f = L::id\n 0 }", "`L::id` is overloaded; cannot determine which function is meant");
}

/// An impl for all instances next to one for a certain instance is an error, for every kind of member.
#[test]
fn members_of_overlapping_impls_are_reported() {
    for member in ["pub u32 M = 1", "pub u32 M() { 1 }", "pub u32 .M() { 1 }"] {
        err(
            &format!("struct L[T](T x)\nimpl L[T] {{ {member} }}\nimpl L[u8] {{ {member} }}\nu8 main() {{ 0 }}"),
            "`M` is defined twice for the instances that `L[T]` and `L[u8]` have in common",
        );
    }
}

/// `x->f()` calls the function of the instance of `x`.
#[test]
fn moving_calls_take_the_function_of_the_value() {
    let t = ok("struct L[T](T x)\nimpl L[u8] { pub u8 take(Self self) { 1 } }\nimpl L[u16] { pub u16 take(Self self) { 2 } }\n\
                u8 main() { a := L(1u16)->take()\n b := L(1u8)->take()\n 0 }");
    assert_eq!((local_ty(&t, "a").as_str(), local_ty(&t, "b").as_str()), ("u16", "u8"));
    let (_, diags) = check(&format!("{ONE}u8 main() {{ L(new [Big(1, 2)])->take()\n 0 }}"));
    assert!(diags.errors().count() > 0);
}

/// A constructor belongs to the instances of its impl: another instance does not have it, and is built field by field if
/// no constructor of its own takes the arguments.
#[test]
fn constructors_belong_to_their_instance() {
    ok(&format!("{ONE}u8 main() {{ a := L[u8](3usize)\n b := L[Big](new [Big(1, 2)])\n 0 }}"));
    let names = "use L[Big] as V\next L[Big] as X\n";
    for ty in ["L[Big]", "X"] {
        let (_, diags) = check(&format!("{ONE}{names}u8 main() {{ a := {ty}(3usize)\n 0 }}"));
        assert!(diags.errors().count() > 0, "{ty}");
    }
    // the field-wise constructor is left: the error names the impl that has the other one
    let src = "struct L[T](T x)\nimpl L[u8] { pub Self init() { Self(1) } }\nu8 main() { L[u16]()\n 0 }";
    let (_, diags) = check(src);
    let d = diags.errors().next().expect("an error");
    assert!(d.labels_by_line(src).contains(&"2: a constructor is defined only for `L[u8]`, in `impl L[u8]`".to_string()));
    // without a field-wise constructor (an enum), the impl that has a constructor is named
    let src = "enum E[T](A(T x), B)\nimpl E[u8] { pub Self init(u8 n) { Self::A(n) } }\nu8 main() { E[u16](3)\n 0 }";
    let (_, diags) = check(src);
    let d = diags.errors().next().expect("an error");
    assert_eq!(d.msg, "`E[u16]` has no constructor");
    assert_eq!(d.labels_by_line(src), ["2: a constructor is defined only for `E[u8]`, in `impl E[u8]`"]);
}

/// The variants of an enum named through an alias or an `ext` type are those of its instance.
#[test]
fn variants_belong_to_the_instance_of_the_name() {
    let decl = "struct Big(u64 a, u64 b)\nenum E[T](A([T] xs), B)\nuse E[Big] as V\next E[Big] as X\n";
    for name in ["V", "X"] {
        ok(&format!("{decl}u8 main() {{ a := {name}::A(new [Big(1, 2)])\n b := {name}::B\n 0 }}"));
        err(&format!("{decl}u8 main() {{ a := {name}::A(new [1u8])\n 0 }}"), "mismatched types: expected `[Big]`, found `[u8]`");
    }
    // a generic `ext` type of some instances only
    let part = "struct P[A, B](A a, B b)\next P[u8, T] as X[T: Affine]\n";
    ok(&format!("{part}u8 main() {{ a := X[u16](1, 2)\n b := X(1u8, 2u16)\n 0 }}"));
    err(&format!("{part}u8 main() {{ a := X(1u16, 2u16)\n 0 }}"), "`X` is made from `P[u8, T]`, but this is a value of the type `P[u16, u16]`");
}

/// Implicit constructors convert only to the instances of their impl, wherever a value is converted.
#[test]
fn implicit_constructors_convert_to_their_instances() {
    // (declarations, statements of `main`) with a `u32` value where an `L[@]` is expected
    let places = [
        ("u0 f(L[@] l) { }\n", "f(7u32)"),
        ("L[@] f(u32 v) { v }\n", "a := f(7)"),
        ("L[@] f(u32 v) { if v > 1 { return v }\n return v }\n", "a := f(7)"),
        ("struct H(L[@] l, u8 y)\n", "h := H(7u32, 1)"),
        ("struct H[T](L[T] l, u8 y)\n", "h := H[@](7u32, 1)"),
        ("enum H(A(L[@] l), B)\n", "h := H::A(7u32)"),
        ("u0 ap(fn L[@] (u32) f) { }\n", "ap((v) => { v })"),
        ("L[@] G = 7u32\n", ""),
        ("", "L[@] l = 7u32"),
        ("", "mut L[@] l = 7u32\n l = 8u32"),
        ("", "[L[@]; 1] h = [7u32]"),
        ("", "*L[@] h = new 7u32"),
        ("", "?L[@] h = some(7u32)"),
        ("", "mut h := new [L[@]]\n h.push(7u32)"),
        ("", "(L[@], u8) t = (7u32, 1)"),
    ];
    // (field, the instance needed, another instance, the values that their constructors store)
    let elements = [
        ("*T x", "u64", "u8", "new 5u64", "new 5u8"),
        ("&T x", "u64", "u8", "&GL", "&GS"),
        ("T x", "&u64", "usize", "&GL", "4096usize"),
        ("[T] x", "u64", "u8", "new [5u64]", "new [5u8]"),
    ];
    for (field, needed, other, right, wrong) in elements {
        for (decls, body) in places {
            let program = |of: &str, value: &str| {
                let uses = format!("{decls}u8 main() {{\n {body}\n 0 }}").replace('@', needed);
                format!(
                    "u64 GL = 7\nu8 GS = 5\nstruct L[T]({field})\nimpl L[{of}] {{ @implicit pub Self init(u32 v) {{ Self({value}) }} }}\n{uses}"
                )
            };
            ok(&program(needed, right));
            let src = program(other, wrong);
            let (_, diags) = check(&src);
            assert!(diags.errors().any(|d| d.msg.contains("mismatched types")), "accepted:\n{src}");
        }
    }
}

/// A literal whose type is still open takes the type that the `ext` type has there, and the default type in a variable.
#[test]
fn open_literals_take_the_type_of_the_instance() {
    let two = |arg: &str, body: &str| {
        format!(
            "struct Big(u64 a, u64 b)\nstruct L[T](T x)\nstruct Two[T](L[T] a, L[T] b)\n\
             impl L[{arg}] {{ @implicit pub Self init(u32 v) {{ Self({body}) }} }}\nu8 main() {{ t := Two(L(5), 7u32)\n 0 }}"
        )
    };
    let t = ok(&two("u8", "1"));
    assert_eq!(local_args(&t, "t"), ["u8"]);
    // the constructor of an instance that the literal cannot become
    err(&two("Big", "Big(1, 2)"), "mismatched types: expected `L[i32]`, found `u32`");
    let t = ok("struct P[A, B](A a, A c, B b)\next P[u8, T] as X[T: Affine]\nu8 main() { x := X(5, 9, 2u16)\n a := x.c\n 0 }");
    assert_eq!((local_args(&t, "x"), local_ty(&t, "a").as_str()), (vec!["u16".to_string()], "u8"));
}

/// One open literal that is a type argument twice takes one type: no instance with two different ones covers it.
#[test]
fn a_literal_that_occurs_twice_takes_one_type() {
    let program = |imp: &str| {
        format!(
            "struct P[A, B](A a, B b)\nstruct K[T](T k, P[T, T] v)\n\
             impl {imp} {{ @implicit pub Self init(u32 v) {{ Self(1, 2) }} }}\nu8 main() {{ k := K(5, 7u32)\n 0 }}"
        )
    };
    assert_eq!(local_args(&ok(&program("P[u8, u8]")), "k"), ["u8"]);
    err(&program("P[u8, u64]"), "mismatched types");
}

/// A path that gives some of the type arguments of a type names no instance of it.
#[test]
fn paths_give_all_type_arguments_or_none() {
    let decl = "struct P[A, B](A a, B b)\nimpl P[u16, T] { pub u32 id() { 7 }\n pub usize N = 1 }\n";
    for use_ in ["a := P[u8]::id()", "f := P[u8]::id", "a := P[u8]::N", "a := P::id[u8]()"] {
        err(&format!("{decl}u8 main() {{ {use_}\n 0 }}"), "`P` takes 2 type arguments but 1 given");
    }
    ok(&format!("{decl}u8 main() {{ a := P[u16, u8]::id()\n b := P[u16, u8]::N\n 0 }}"));
}

/// A type has one destructor, for all its instances: an impl of some instances cannot declare it.
#[test]
fn destructors_belong_to_all_instances() {
    let decl = "trait Name { u32 .name(); }\nstruct Plain[T](T x)\nstruct Named[T: Name](T x)\n@linear struct Line[T](T x)\nstruct Buf[usize N]([u8; N] x)\n";
    let program = |imp: &str| format!("{decl}{imp}\nu8 main() {{ 0 }}");
    let drop = "{ @implicit pub u0 drop(Self self) { } }";
    ok(&program(&format!("impl Plain[A] {drop}\nimpl Named[T: Name] {drop}\nimpl Buf[N] {drop}")));
    for (head, name) in [("Plain[u8]", "Plain"), ("Plain[T: Name]", "Plain"), ("Buf[4]", "Buf")] {
        err(&program(&format!("impl {head} {drop}")), &format!("the destructor of `{name}` is declared for some of its instances only"));
    }
    // bounds that those on the declaration imply hold for all instances
    let bounded = |decl: &str, imp: &str| {
        ok(&format!("use std.num::{{ num }}\ntrait M {{ }}\ntrait N: M {{ }}\nstruct P[A: {decl}](A a)\nimpl P[A: {imp}] {drop}\nu8 main() {{ 0 }}"))
    };
    for (decl, imp) in [("num", "num + Fmt"), ("num", "num + Copy + Affine"), ("Copy", "Copy + Affine + Clone"), ("N", "M + N")] {
        bounded(decl, imp);
    }
    err(
        &program("impl Line[u8] { @implicit(on_error) u0 undo(Self self) { self->drop() } }"),
        "the destructor of `Line` is declared for some of its instances only",
    );
}

/// A value of an `ext` type ends with the destructor of the type it is made from: it cannot declare one of its own.
#[test]
fn ext_types_have_no_destructor_of_their_own() {
    let drop = "{ @implicit pub u0 drop(Self self) { } }";
    err(&format!("struct Q(*u64 x)\next Q as X\nimpl X {drop}\nu8 main() {{ 0 }}"), "the `ext` type `X` cannot have a destructor of its own");
    err(
        &format!("struct Q[T](T x)\next Q[T] as X[T]\nimpl X[u8] {drop}\nu8 main() {{ 0 }}"),
        "the `ext` type `X` cannot have a destructor of its own",
    );
}

/// A bound that holds for one of the types that an open literal can take has to hold for the one that it takes.
#[test]
fn bounds_hold_for_the_type_that_a_literal_takes() {
    let decl = "trait Tr { u32 .t()\n u32 d() { 1 } }\nstruct L[T](T x)\nimpl Tr for L[u8] { u32 .t() { 1 } }\n\
                impl Clone for L[u8] { Self .clone() { Self(1) } }\nimpl Eq for L[u8] { u1 .eq(&Self other) { true } }\n\
                T same[T: Tr + Affine](T a) { a }\nu32 number[T: Tr + Affine](T a) { T::d() }\nu0 copied[T: Clone + Affine](T a) { b := a.clone()\n discard b }\n";
    let program = |body: &str| format!("{decl}u8 main() {{ {body}\n 0 }}");
    for body in ["n := number(L(5))", "copied(L(5))", "e := L(5) == L(6)", "e := [L(5)] == [L(6)]", "e := (L(5), 1) == (L(6), 1)"] {
        err(&program(body), "is not satisfied");
        ok(&program(&body.replace("L(5)", "L(5u8)")));
    }
    err(&program("a := [L(5); 2]"), "cannot repeat a value of the move type `L[i32]`");
    ok(&program("a := [L(5u8); 2]\n [L[u8]; 2] b = [L(5); 2]"));
    // the context decides the literal after the bound was checked
    let t = ok(&program("L[u8] l = same(L(5))"));
    assert_eq!(local_args(&t, "l"), ["u8"]);
    ok(&program("for i in 0..3 { e := (i, L(1u8)) == (1, L(5))\n usize n = i }"));
}

/// The error that a bound does not hold for the type of a literal says why the literal has that type and what to write.
#[test]
fn unmet_bounds_of_a_literal_name_the_literal() {
    let decl = "trait Tag[R] { u32 key(Self s, R r) }\nstruct L[T](T x)\nimpl Clone for L[u8] { Self .clone() { Self(1) } }\n\
                impl Tag[u64] for L[u8] { u32 key(Self s, u64 r) { 2 } }\nimpl Tag[char] for L[i32] { u32 key(Self s, char r) { 4 } }\n\
                u0 copied[T: Clone + Affine](T a) { b := a.clone()\n discard b }\nT same[T: Clone + Affine](T a) { a }\n";
    let program = |body: &str| format!("{decl}u8 main() {{\n {body}\n 0 }}");
    let cases = [
        ("copied(L(5))", "the trait bound `L[i32]: Clone` is not satisfied"),
        ("a := [L(5); 2]", "cannot repeat a value of the move type `L[i32]`: it does not implement `Clone`"),
        ("n := Tag::key(L(5), 7u64)", "cannot tell the arguments of `Tag` for `L[i32]` here"),
    ];
    for (body, msg) in cases {
        let src = program(body);
        let d = error_with(&src, msg);
        let labels = d.labels_by_line(&src).join("\n");
        assert!(labels.contains("this literal is of type `i32`: nothing else determines its type"), "{labels}");
        assert_eq!(d.hints(), ["give the literal the type that is needed: `5u8`"]);
    }
    // a type that no literal can take
    let d = error_with(&program("copied(L(5.5))"), "the trait bound `L[f64]: Clone` is not satisfied");
    assert!(d.hints()[0].starts_with("implement it"), "{:?}", d.hints());
    // the rejected call would have given the literal its type
    let (_, diags) = check(&program("[L[u8]; 1] a = [L(5u8)]\n a.push(same(L(6)))"));
    assert_eq!(diags.errors().count(), 1, "{:#?}", diags.list);
}

/// A literal in an `ext` type takes its type as it does in a struct.
#[test]
fn literals_in_ext_types_take_a_type() {
    let decl = "struct Q[T](T q)\next Q[T] as X[T: Affine]\ntrait Tr { u32 .t() }\nimpl Tr for X[i32] { u32 .t() { 1 } }\n\
                impl Tr for X[u8] { u32 .t() { 2 } }\nu32 number[T: Tr + Affine](T a) { a.t() }\n";
    let t = ok(&format!("{decl}u8 main() {{ x := X(3)\n n := number(X(4))\n 0 }}"));
    assert_eq!(local_args(&t, "x"), ["i32"]);
}

/// Impls overlap if any type is an instance of both, whatever kind of type it is.
#[test]
fn overlapping_impls_are_found_in_every_kind_of_type() {
    let decl = "struct Q[T](T x)\next Q[T] as X[T: Affine]\nuse [T; N] as A[T: Affine, usize N]\nstruct L[T](T x)\n";
    let program = |a: &str, b: &str| {
        format!("{decl}impl L[{a}] {{ pub u32 ID = 1 }}\nimpl L[{b}] {{ pub u32 ID = 2 }}\nu8 main() {{ 0 }}")
    };
    for (a, b) in [("fn T ()", "fn u8 ()"), ("fn u8 (T)", "fn u8 (u16)"), ("fn T (u8 n: n > 0)", "fn u8 (u8 n: n > 0)"), ("X[T: Affine]", "X[u8]"), ("A[T: Affine, N]", "[u8; 4]"), ("A[u8, N]", "A[T: Affine, 4]")] {
        err(&program(a, b), "`ID` is defined twice for the instances");
    }
    for (a, b) in [("fn T ()", "fn u8 (u8)"), ("fn u8 (u8)", "fn u8 (u16)"), ("X[u16]", "X[u8]"), ("X[u8]", "Q[u8]"), ("fn u8 (u8 n: n > 0)", "fn u8 (u8)"), ("fn u8 (u8 n: n > 0)", "fn T (u8 n: n > 1)"), ("[u8; 3]", "[u8; 4]"), ("A[u16, N]", "[u8; 4]")] {
        ok(&program(a, b));
    }
}

/// Each instance has its own constructor with the field types, which replaces the field-wise one.
#[test]
fn constructors_of_two_instances_replace_the_field_wise_one() {
    let decl = "struct L[T](T x)\nimpl L[u8] { pub Self init(u8 x) { Self(x) } }\nimpl L[u16] { pub Self init(u16 x) { Self(x + 1) } }\n";
    let t = ok(&format!("{decl}u8 main() {{ a := L[u8](5)\n b := L[u16](5)\n c := L[u32](5)\n 0 }}"));
    assert_eq!(["a", "b", "c"].map(|n| local_args(&t, n).concat()), ["u8", "u16", "u32"]);
}

/// An error-path destructor of an `ext` type is as pointless as a destructor: the type it is made from decides, also if that
/// one is linear.
#[test]
fn ext_types_have_no_error_path_destructor() {
    for decl in ["@linear struct Q(u8 x)", "struct Q(u8 x)"] {
        let src = format!("{decl}\next Q as X\nimpl X {{ @implicit(on_error) u0 undo(Self self) {{ loop {{}} }} }}\nu8 main() {{ 0 }}");
        let d = error_with(&src, "the `ext` type `X` cannot have a destructor of its own");
        assert!(d.hints().iter().any(|h| h.contains("declare `undo` in an impl of the type")), "{d:#?}");
    }
}
