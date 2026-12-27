//! Error unions (D249, `docs/language-reference/src/errors.md#error-unions`).

use super::*;

/// Declarations used by several tests.
const DECLS: &str = "use std.io\n\
                     @copy enum ParseErr( EMPTY, BAD )\n\
                     @copy enum IoErr( NOT_FOUND )\n\
                     @copy struct Pos(u32 line)\n\
                     u32 parse(u32 n) !ParseErr { if n == 0 { oof::EMPTY }\n n }\n";

fn with_decls(rest: &str) -> String {
    format!("{DECLS}{rest}\nu8 main() {{ 0 }}\n")
}

/// The error type of the result stored in the local `name` of `main`.
fn stored_error(t: &Typed, name: &str) -> TyId {
    let l = main_body(t).locals.iter().find(|l| l.name == name).expect("local");
    match t.types.kind(l.ty) {
        TyKind::Enum { args, .. } => args[1],
        k => panic!("not a stored result: {k:?}"),
    }
}

#[test]
fn unions_are_sets_of_their_members() {
    let src = format!(
        "{DECLS}u32 a() ![char] | u32 | ParseErr {{ 1 }}\nu32 b() !ParseErr | u32 | [char] | u32 {{ a()! }}\n\
         u32 c() !(u32 | Pos) | ParseErr {{ 1 }}\nu8 main() {{\n ra := a()\n rb := b()\n rc := c()\n 0\n}}"
    );
    let t = ok(&src);
    assert_eq!(stored_error(&t, "ra"), stored_error(&t, "rb"));
    // a member that is a union contributes its members
    let TyKind::EnumSet(set) = t.types.kind(stored_error(&t, "rc")) else { panic!("not a union") };
    assert_eq!((set.atoms.len(), set.values.len()), (1, 2));
}

#[test]
fn values_convert_to_their_member() {
    ok(&with_decls("u32 a(u32 n) ![char] | u32 | Pos {\n if n == 1 { oof \"text\" }\n if n == 2 { oof 7 }\n oof Pos(1)\n}"));
    assert!(has_coercion(&ok(&with_decls("u32 a() !u32 | Pos { oof 7 }")), Coercion::IntoUnion));
    err(&with_decls("u32 a() !u32 | i64 { oof 7 }"), "converts to none or to several of them");
    err(&with_decls("u32 a() !u32 | Pos { oof 1.5 }"), "mismatched types: expected `u32 | Pos`");
}

#[test]
fn forwarding_needs_a_subset() {
    ok(&with_decls("u32 a(u32 n) !Pos | ParseErr { parse(n)! }"));
    ok(&with_decls("u32 a(u32 n) !Pos | ParseErr | IoErr { b(n)! }\nu32 b(u32 n) !ParseErr | IoErr { parse(n)! }"));
    ok(&with_decls("u32 a() !u32 | [char] | Pos { b()! }\nu32 b() ![char] | u32 { 1 }"));
    err(
        &with_decls("u32 a() !u32 | Pos { b()! }\nu32 b() ![char] | u32 { 1 }"),
        "add the errors of `u32 | [char]` to the clause (`!u32 | Pos | [char]`)",
    );
}

#[test]
fn matches_need_every_member() {
    let fns = "u32 a(u32 n) ![char] | u32 | ParseErr { parse(n)! }\n";
    ok(&with_decls(&format!(
        "{fns}u32 b() {{ a(1) catch e {{ match e {{ [char] m => 1, u32 c => c, ParseErr::EMPTY => 2, ParseErr p => 3 }} }} }}"
    )));
    ok(&with_decls(&format!("{fns}u32 b() {{ a(1) catch e {{ match e {{ u32 c => c, _ => 2 }} }} }}")));
    err(
        &with_decls(&format!("{fns}u32 b() {{ a(1) catch e {{ match e {{ [char] m => 1, ParseErr p => 3 }} }} }}")),
        "non-exhaustive match: `u32 _` not covered",
    );
    err(
        &with_decls(&format!("{fns}u32 b() {{ a(1) catch e {{ match e {{ [char] m => 1, u32 c => c, ParseErr::BAD => 3 }} }} }}")),
        "non-exhaustive match: `ParseErr::EMPTY` not covered",
    );
    warn(
        &with_decls(&format!("{fns}u32 b() {{ a(1) catch e {{ match e {{ ParseErr p => 3, ParseErr::BAD => 4, _ => 5 }} }} }}")),
        "unreachable match arm",
    );
}

#[test]
fn type_patterns_need_members() {
    let fns = "u32 a() ![char] | u32 { 1 }\n";
    err(&with_decls(&format!("{fns}u32 b() {{ a() catch e {{ match e {{ u8 m => 1, _ => 2 }} }} }}")), "is not a member of");
    err(&with_decls("u32 b(u32 n) { match n { u32 m => 1 } }"), "a type pattern needs a value of an error union");
}

#[test]
fn members_and_places_of_unions() {
    err(&with_decls("u32 a[T](T t) !T | u32 { 1 }"), "the type parameter `T` cannot be a member of an error union");
    // a parameter alone is an error type, and so is a parameter wrapped in a type of its own
    ok(&with_decls("u32 a[T](T t) !T { 1 }"));
    ok(&with_decls("@copy struct Failed[T](T error)\nu32 a[T: Copy](T t) !Failed[T] | u32 { 1 }"));
    err(&with_decls("u0 a([char] | u32 v) {}"), "`|` combines enums here, found `[char]`");
    err(&with_decls("u32 a() !u0 | u32 { 1 }"), "cannot be the error type of a function");
    ok(&with_decls("u0 a() { Result[u32, [char] | u32] r = Ok(1) }"));
}

#[test]
fn unions_print_when_every_member_does() {
    ok(&with_decls("@impl(Fmt) struct P(u32 x)\nu32 a() !u32 | P { 1 }\nu32 b() { a() catch e { io::println(f\"{e}\"); 0 } }"));
    err(
        &with_decls("u32 a() !u32 | Pos { 1 }\nu32 b() { a() catch e { io::println(f\"{e}\"); 0 } }"),
        "Fmt",
    );
}

/// A linear member, or one that is no copy type, decides for the whole union, wherever it stands and whichever kind of type
/// it is: the bound is not satisfied at the call, and no operator drops the error.
#[test]
fn a_union_is_as_linear_and_as_copyable_as_its_members() {
    let decls = "@linear struct Lin(u32 n)\n@copy enum B(Z)\nu0 lose[T: Affine](T x) { discard x }\nu0 twice[T: Copy](T x) { discard x }\n\
                 T cloned[T: Clone](&T x) { x.clone() }\nu8 b() !B { 1 }\n";
    // declared behind its use, too: sets are lowered before the destructors are known
    let plain = "@linear enum Plain(X, Y)\n";
    let sum = "@linear enum Sum(V(u32), W)\n";
    let body = |error: &str, body: &str| {
        format!("{plain}{decls}u8 f() !{error} {{ 1 }}\n?u8 o() !{error} {{ 1 }}\nu8 main() {{\n {body}\n 0 }}\n{sum}")
    };
    for member in ["Lin", "Plain", "Sum", "[Lin]", "(Lin, u8)", "?Plain"] {
        for others in ["", " | B", " | u32", " | B | u32"] {
            let error = format!("{member}{others}");
            for operator in ["x := f() catch 0", "x := f() catch { 0 }"] {
                err(&body(&error, operator), "must be consumed, but `catch` drops it");
            }
            err(&body(&error, "x := o()?.leading_zeros()"), "must be consumed, but `?.` drops it");
            err(&body(&error, &format!("Result[u8, {error}] r = f()\n lose(r)")), ": Affine` is not satisfied");
            err(&body(&error, &format!("Result[u8, {error}] r = f()\n twice(r)")), ": Copy` is not satisfied");
        }
    }
    err(&body("[char] | u32", "discard f() catch e { twice(e)\n 0 }"), ": Copy` is not satisfied");
    err(&body("[char] | u32", "discard f() catch e { discard cloned(&e)\n 0 }"), ": Clone` is not satisfied");
    ok(&body("B | u32", "discard f() catch e { twice(e)\n lose(cloned(&e))\n 0 }"));
}
