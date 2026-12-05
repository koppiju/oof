//! Error sets and error handling (`docs/language-reference/src/errors.md`, `docs/language-reference/src/items/errsets.md`).

use super::*;
use crate::datastructures::ir::hir::Handler;
use crate::datastructures::types::ty::EnumSetTy;

/// Error sets used by several tests.
const SETS: &str = "errset MathErr ( DIV_ZERO, OVERFLOW )\n\
                    errset IoErr ( NOT_FOUND, DENIED )\n\
                    errset ParseErr ( NOT_FOUND, BAD )\n\
                    errset AppErr = IoErr | ParseErr\n\
                    u32 div(u32 a, u32 b) !MathErr {\n if b == 0 { oof::DIV_ZERO }\n a / b\n}\n";

fn with_sets(rest: &str) -> String {
    format!("{}{}", SETS, rest)
}

/// The handlers of all `Handle` expressions of `main`.
fn handlers(t: &Typed) -> Vec<Handler> {
    main_body(t)
        .exprs
        .iter()
        .filter_map(|e| match e.kind {
            ExprKind::Handle { handler, .. } => Some(handler),
            _ => None,
        })
        .collect()
}

// ------------------------------------------------------------------------------------------------
// declarations
// ------------------------------------------------------------------------------------------------

#[test]
fn error_ids_are_numbered_in_declaration_order() {
    let (t, own) = ok_own(&with_sets("u8 main() { 0 }"));
    let ids: Vec<DefId> = t.variant_ids.ids.iter().copied().filter(|id| own.contains(id)).collect();
    assert_eq!(ids.len(), 6);
    let codes: Vec<u32> = ids.iter().map(|id| t.variant_ids.code(*id)).collect();
    assert_eq!(codes, vec![1, 2, 3, 4, 5, 6]);
    assert!(t.variant_ids.ids.windows(2).all(|w| w[0] < w[1]));
}

#[test]
fn unions_contain_the_ids_of_their_operands() {
    let (t, own) = ok_own(&with_sets("errset All3 = AppErr | MathErr\nu8 main() { 0 }"));
    let size_of = |n: usize| t.variant_ids.sets.iter().filter(|(set, ids)| own.contains(set) && ids.len() == n).count();
    // MathErr, IoErr, ParseErr: 2 ids; AppErr: 4; All3: 6
    assert_eq!(size_of(2), 3);
    assert_eq!(size_of(4), 1);
    assert_eq!(size_of(6), 1);
}

#[test]
fn errset_declaration_rules() {
    err("errset E ( A, A )\nu8 main() { 0 }", "the error id `A` is declared twice in `E`");
    err("errset X = Y | MathErr\nerrset Y = X | MathErr\nerrset MathErr ( A )\nu8 main() { 0 }", "contains itself");
    err("errset E ( A )\nerrset U = all | E\nu8 main() { 0 }", "`all` cannot be an operand of an error set union");
    err("errset E ( A )\nerrset U = empty | E\nu8 main() { 0 }", "`empty` cannot be an operand");
    err("errset E ( A )\nerrset U = E | Nope\nu8 main() { 0 }", "cannot find error set `Nope`");
    err("@copy struct S(u32 x)\nerrset E ( A )\nerrset U = E | S\nu8 main() { 0 }", "`S` is not an error set");
    err(
        "errset E ( A )\nerrset F ( B )\npub errset U = E | F\nu8 main() { 0 }",
        "the public error set `U` cannot contain the private error set `E`",
    );
}

// ------------------------------------------------------------------------------------------------
// error ids as values
// ------------------------------------------------------------------------------------------------

#[test]
fn error_ids_are_copy_values_of_their_set() {
    let t = ok(&with_sets("u8 main() {\n e := IoErr::DENIED\n f := e\n g := e\n u1 same = f == g\n 0\n}"));
    assert!(matches!(t.types.kind(main_body(&t).locals[0].ty), TyKind::EnumSet(EnumSetTy::Union(s)) if s.len() == 1));
    let t = ok(&with_sets("u8 main() {\n IoErr e = IoErr::DENIED\n AppErr a = e\n all x = a\n u1 b = a == e\n 0\n}"));
    assert!(has_coercion(&t, Coercion::SetWiden));
    // ids of unrelated sets can be compared too
    ok(&with_sets("u8 main() {\n u1 b = IoErr::DENIED == MathErr::OVERFLOW\n 0\n}"));
    err(&with_sets("u8 main() {\n u1 b = IoErr::DENIED < IoErr::NOT_FOUND\n 0\n}"), "cannot be applied");
    err(&with_sets("u8 main() {\n AppErr a = IoErr::DENIED\n IoErr b = a\n 0\n}"), "expected `IoErr`, found `AppErr`");
    err(
        &with_sets("u8 main() {\n x := IoErr::DENIED as u32\n 0\n}"),
        "cannot convert a value of type `IoErr` to `u32`",
    );
    err(&with_sets("u8 main() { x := MathErr\n 0 }"), "`MathErr` is an error set, not a value");
}

#[test]
fn error_ids_through_unions() {
    ok(&with_sets("u8 main() { AppErr a = AppErr::DENIED\n 0 }"));
    err(
        &with_sets("u8 main() { x := AppErr::NOT_FOUND\n 0 }"),
        "`AppErr::NOT_FOUND` is ambiguous in the union `AppErr`",
    );
    err(&with_sets("u8 main() { x := AppErr::NOPE\n 0 }"), "the error set `AppErr` has no error id `NOPE`");
}

#[test]
fn matching_error_ids_is_exhaustive_over_the_set() {
    ok(&with_sets(
        "u32 f(IoErr e) {\n match e {\n IoErr::NOT_FOUND => 1,\n IoErr::DENIED => 2,\n }\n}\nu8 main() { 0 }",
    ));
    ok(&with_sets(
        "u32 f(AppErr e) {\n match e {\n AppErr::DENIED | IoErr::NOT_FOUND => 1,\n ParseErr::NOT_FOUND => 2,\n ParseErr::BAD => 3,\n }\n}\nu8 main() { 0 }",
    ));
    err(
        &with_sets(
            "u32 f(AppErr e) {\n match e {\n IoErr::NOT_FOUND => 1,\n IoErr::DENIED => 2,\n }\n}\nu8 main() { 0 }",
        ),
        "non-exhaustive match: `ParseErr::NOT_FOUND` not covered",
    );
    // `all` is open: it always needs a wildcard
    err(&with_sets("u32 f(all e) {\n match e {\n IoErr::DENIED => 1,\n }\n}\nu8 main() { 0 }"), "`_` not covered");
    ok(&with_sets("u32 f(all e) {\n match e {\n IoErr::DENIED => 1,\n _ => 2,\n }\n}\nu8 main() { 0 }"));
    err(
        &with_sets("u32 f(IoErr e) {\n match e {\n MathErr::DIV_ZERO => 1,\n _ => 2,\n }\n}\nu8 main() { 0 }"),
        "`MathErr::DIV_ZERO` is not an error id of `IoErr`",
    );
    err(
        &with_sets("u32 f(u32 x) {\n match x {\n IoErr::DENIED => 1,\n _ => 2,\n }\n}\nu8 main() { 0 }"),
        "found the error id",
    );
}

// ------------------------------------------------------------------------------------------------
// handling fallible calls
// ------------------------------------------------------------------------------------------------

#[test]
fn fallible_calls_must_be_handled() {
    err(&with_sets("u8 main() { u32 d = div(1, 2)\n 0 }"), "unhandled errors of `MathErr` from call to `div`");
    err(&with_sets("u8 main() { discard div(1, 2)\n 0 }"), "unhandled errors of `MathErr`");
    err(
        &with_sets(
            "@copy struct S(u32 x)\nimpl S { u32 .get() !IoErr { this.x } }\nu8 main() { s := S(1)\n x := s.get() + 1\n 0 }",
        ),
        "unhandled errors of `IoErr` from call to `get`",
    );
    err(
        &with_sets("u8 main() { fn u32 (u32, u32) !MathErr op = div\n u32 r = op(1, 2)\n 0 }"),
        "unhandled errors of `MathErr` from call through a function pointer",
    );
    let t = ok(&with_sets(
        "u8 main() {\n u32 a = div(1, 2) catch { 0 }\n u32 b = div(1, 2)!!\n discard div(4, 2)!!\n 0\n}",
    ));
    assert!(matches!(handlers(&t).as_slice(), [Handler::Catch { binding: None, .. }, Handler::Abort, Handler::Abort]));
}

#[test]
fn handlers_apply_to_calls_of_fallible_functions_only() {
    err(
        &with_sets("u8 main() { u32 x = 5 catch { 1 }\n 0 }"),
        "`catch` can only be applied to a call of a fallible function",
    );
    err(&with_sets("u32 g() { 1 }\nu32 f() !MathErr { g()! }\nu8 main() { 0 }"), "`!` can only be applied to a call");
    // `!!` handles errors only; the optional result of an infallible call is unwrapped with `?!` (D76)
    let abort = with_sets("?u32 g() { some(1) }\nu8 main() { u32 x = g()!!\n 0 }");
    err(&abort, "unwrap an optional with `?!`");
    assert_eq!(fixed(&abort, "`!!`"), abort.replace("g()!!", "g()?!"));
    let forward = with_sets("u32 g() { 1 }\nu32 f() !MathErr { g()! }\nu8 main() { 0 }");
    assert_eq!(fixed(&forward, "`!`"), forward.replace("g()!", "g()"));
    let t = ok(&with_sets("?u32 g() { some(1) }\nu8 main() { u32 x = g()?!\n 0 }"));
    assert!(handlers(&t).is_empty());
    // `f()!!?!`: `!!` handles the error, `?!` unwraps the optional
    let t = ok(&with_sets("?u32 g() !IoErr { none }\nu8 main() { u32 x = g()!!?!\n 0 }"));
    assert_eq!(handlers(&t), vec![Handler::Abort]);
    assert!(main_body(&t).exprs.iter().any(|e| matches!(e.kind, ExprKind::Unwrap(_))));
}

#[test]
fn catch_is_typed_like_if_else() {
    let t =
        ok(&with_sets("u8 main() {\n x := div(1, 2) catch e { if e == MathErr::OVERFLOW { 1 } else { 2 } }\n 0\n}"));
    assert_eq!(local_ty(&t, "x"), "u32");
    let e = main_body(&t).locals.iter().find(|l| l.name == "e").unwrap();
    assert!(matches!(t.types.kind(e.ty), TyKind::EnumSet(EnumSetTy::Union(s)) if s.len() == 1));
    let t = ok(&with_sets("u8 main() { ?u32 t = div(1, 2) catch { none }\n 0 }"));
    assert!(has_coercion(&t, Coercion::WrapSome));
    ok(&with_sets("u32 f() { div(1, 0) catch { return 1 } }\nu8 main() { 0 }"));
    ok(&with_sets("u8 main() { for i in 0..3 { u32 q = div(6, i) catch { continue }\n } 0 }"));
    err(
        &with_sets("u8 main() { x := div(1, 2) catch { true }\n 0 }"),
        "the call and the `catch` block have incompatible types",
    );
    err(
        &with_sets("u8 main() { u32 x = div(1, 2) catch { true }\n 0 }"),
        "mismatched types: expected `u32`, found `u1`",
    );
    // the binding is immutable and local to the handler
    err(
        &with_sets("u8 main() { u32 x = div(1, 2) catch e { e = MathErr::OVERFLOW\n 0 }\n 0 }"),
        "`e` is not declared `mut`",
    );
    err(&with_sets("u8 main() { u32 x = div(1, 2) catch e { 0 }\n f := e\n 0 }"), "cannot find value `e`");
}

#[test]
fn forwarding_needs_a_superset_clause() {
    let t = ok(&with_sets("u32 f() !MathErr | IoErr { div(1, 2)! }\nu8 main() { 0 }"));
    let f = t.bodies.values().find(|b| b.exprs.iter().any(|e| matches!(e.kind, ExprKind::Handle { .. }))).unwrap();
    assert!(f.exprs.iter().any(|e| matches!(e.kind, ExprKind::Handle { handler: Handler::Forward, .. })));
    ok(&with_sets("u32 f() !all { div(1, 2)! }\nu8 main() { 0 }"));
    ok(&with_sets("u0 g() !IoErr { }\nu0 f() !AppErr { g()!\n discard div(1, 2)!! }\nu8 main() { 0 }"));
    err(
        &with_sets("u32 f() !IoErr { div(1, 2)! }\nu8 main() { 0 }"),
        "cannot forward errors of `MathErr`: `MathErr` is not a subset of `IoErr`, the error set of this function",
    );
    err(
        &with_sets("u32 f() { div(1, 2)! }\nu8 main() { 0 }"),
        "cannot forward errors of `MathErr`: this function has no error set clause",
    );
    err(&with_sets("u32 f() !empty { div(1, 2)! }\nu8 main() { 0 }"), "this function has no error set clause");
    err(
        &with_sets("u32 f() !MathErr { p := context { div(1, 2)! }\n Promise::join(p) }\nu8 main() { 0 }"),
        "cannot forward errors of `MathErr` out of a `context` block",
    );
}

#[test]
fn throwing_errors() {
    ok(&with_sets("u32 f() !AppErr { oof::DENIED }\nu8 main() { 0 }"));
    ok(&with_sets("u32 f() !AppErr { oof::ParseErr::NOT_FOUND }\nu8 main() { 0 }"));
    ok(&with_sets("u32 f(?u32 o) !AppErr { o else oof::AppErr::BAD }\nu8 main() { 0 }"));
    ok(&with_sets("u32 f() !AppErr { IoErr e = IoErr::DENIED\n oof e }\nu8 main() { 0 }"));
    ok(&with_sets("u32 f() !all { oof::MathErr::OVERFLOW }\nu8 main() { 0 }"));
    err(&with_sets("u32 f() !AppErr { oof::NOT_FOUND }\nu8 main() { 0 }"), "the error id `NOT_FOUND` is ambiguous");
    err(&with_sets("u32 f() !IoErr { oof::OVERFLOW }\nu8 main() { 0 }"), "`OVERFLOW` is not an error id of `IoErr`");
    err(
        &with_sets("u32 f() !IoErr { oof::MathErr::OVERFLOW }\nu8 main() { 0 }"),
        "`MathErr::OVERFLOW` is not an error id of `IoErr`, the error set of this function",
    );
    err(
        &with_sets("u32 f() { oof::MathErr::OVERFLOW }\nu8 main() { 0 }"),
        "cannot throw errors of `MathErr`: this function has no error set clause",
    );
    err(&with_sets("u32 f() { oof::OVERFLOW }\nu8 main() { 0 }"), "this function has no error set clause");
    err(
        &with_sets("u32 f() !IoErr { AppErr e = AppErr::DENIED\n oof e }\nu8 main() { 0 }"),
        "`AppErr` is not a subset of `IoErr`",
    );
    err(&with_sets("u32 f() !IoErr { oof 3 }\nu8 main() { 0 }"), "`oof` needs an error id");
    err(&with_sets("u32 f() !IoErr { oof::IoErr::NOPE }\nu8 main() { 0 }"), "`IoErr::NOPE` is not an error id");
}

#[test]
fn panicking_with_errors() {
    let t = ok(&with_sets(
        "u8 main() {\n if false { oof::MathErr::OVERFLOW!! }\n e := IoErr::DENIED\n if false { oof e!! }\n 0\n}",
    ));
    let panics = main_body(&t).exprs.iter().filter(|e| matches!(e.kind, ExprKind::PanicWithError(_))).count();
    assert_eq!(panics, 2);
    // an unqualified id is looked up in the function's own set
    ok(&with_sets("u32 f() !IoErr { oof::DENIED!! }\nu8 main() { 0 }"));
    // D144: another unqualified name panics with that name (see `panics_may_name_undeclared_error_ids`)
    ok(&with_sets("u8 main() { oof::OVERFLOW!!\n 0 }"));
    ok(&with_sets("u32 f() !IoErr { oof::OVERFLOW!! }\nu8 main() { 0 }"));
}

// ------------------------------------------------------------------------------------------------
// where errors cannot occur, function pointers
// ------------------------------------------------------------------------------------------------

#[test]
fn functions_that_cannot_have_error_sets() {
    err(&with_sets("u8 main() !MathErr { 0 }"), "`main` cannot have an error set clause");
    ok(&with_sets("u8 main() !empty { 0 }"));
    err(
        &with_sets("@copy struct S(u32 x)\nimpl S { @implicit pub u0 drop(Self self) !MathErr { } }\nu8 main() { 0 }"),
        "a destructor cannot have an error set clause",
    );
    err(
        &with_sets("extern \"C\" {\n i32 abs(i32 x) !MathErr;\n}\nu8 main() { 0 }"),
        "functions in an `extern` block cannot have an error set clause",
    );
    err(&with_sets("u32 f() !Nope { 1 }\nu8 main() { 0 }"), "cannot find error set `Nope`");
}

#[test]
fn function_pointers_with_error_sets() {
    let t = ok(&with_sets("u8 main() {\n fn u32 (u32, u32) !MathErr op = div\n u32 r = op(6, 3)!!\n 0\n}"));
    let op = main_body(&t).locals.iter().find(|l| l.name == "op").unwrap();
    assert!(matches!(t.types.kind(op.ty), TyKind::Fn(f) if f.errset.is_some()));
    // a superset of the errors, and `!all`
    let t = ok(&with_sets(
        "u8 main() {\n fn u32 (u32, u32) !MathErr | IoErr op = div\n fn u32 (u32, u32) !all op2 = div\n 0\n}",
    ));
    assert!(has_coercion(&t, Coercion::SetWiden));
    err(&with_sets("u8 main() { fn u32 (u32, u32) !IoErr op = div\n 0 }"), "mismatched types");
    err(
        &with_sets("u8 main() { fn u32 (u32, u32) op = div\n 0 }"),
        "expected `fn u32 (u32, u32)`, found `fn u32 (u32, u32) !MathErr`",
    );
    err(
        &with_sets("u32 plain(u32 a, u32 b) { a }\nu8 main() { fn u32 (u32, u32) !MathErr op = plain\n 0 }"),
        "cannot be used as a fallible function pointer yet",
    );
}

#[test]
fn error_set_types_display_their_sets() {
    let src = with_sets("u8 main() { x := typeof(IoErr::DENIED)\n 0 }");
    let t = ok(&src);
    let s = main_body(&t).exprs.iter().find_map(|e| match &e.kind {
        ExprKind::Str(s) => Some(String::from_utf8(s.clone()).unwrap()),
        _ => None,
    });
    assert_eq!(s.as_deref(), Some("main::IoErr"));
}

/// Error-handling and declaration errors name the clause, the first declaration and the reads of a cycle (D87).
#[test]
fn error_handling_errors_name_the_clause() {
    let src = "errset IoErr ( NOT_FOUND )\nerrset ParseErr ( BAD )\nu32 read() !IoErr { 1 }\n\
               u32 parse() !ParseErr {\n read()!\n }\nu8 main() { 0 }";
    let d = error_with(src, "`IoErr` is not a subset of `ParseErr`");
    assert_eq!(d.labels_by_line(src), vec!["4: the function may fail with the errors of `ParseErr`, declared here"]);
    assert!(d.hints()[0].starts_with("add the errors of `IoErr` to the clause"), "{:?}", d.hints());
    let src = "u8 main() {\n x := 1\n x := 2\n 0 }";
    let d = error_with(src, "`x` is already declared in this scope");
    let labels = vec!["2: the variable `x` is declared here", "3: this declares a second variable named `x`"];
    assert_eq!(d.labels_by_line(src), labels);
    let src = "i32 A = B\ni32 B = A\nu8 main() { 0 }";
    let d = error_with(src, "cyclic initialization");
    assert_eq!(d.labels.len(), 2, "{:?}", d.labels);
    let src = "u8 main() {\n a := [1, true]\n 0 }";
    let d = error_with(src, "the elements of an array literal must have the same type");
    assert_eq!(d.labels.len(), 2, "{:?}", d.labels);
}

/// D144: `oof::NAME!!` may name an id that no error set declares (it panics printing the name); a throw still needs an
/// id of the function's error set.
#[test]
fn panics_may_name_undeclared_error_ids() {
    let t = ok("u8 main() {\n oof::SHOULD_NOT_HAPPEN!!\n}\n");
    assert!(main_body(&t).exprs.iter().any(|e| matches!(&e.kind, ExprKind::PanicNamed(n) if n == "SHOULD_NOT_HAPPEN")));
    ok("errset E ( BAD )\nu8 f() !E {\n oof::ELSEWHERE!!\n}\nu8 main() { 0 }");
    err("u8 main() {\n oof::NOPE\n}\n", "cannot find error id `NOPE`: this function has no error set clause");
    err("errset E ( BAD )\nu8 f() !E {\n oof::NOPE\n}\nu8 main() { 0 }", "or panic with `oof::NOPE!!`");
}

// ------------------------------------------------------------------------------------------------
// formatting (D154)
// ------------------------------------------------------------------------------------------------

/// Every error set implements `Fmt`: a caught error of a set or a combined set can be written into an f-string, as
/// its id or (`#`) qualified, padded like a string, passed for a `Fmt` bound and converted with `.to_str()`.
#[test]
fn every_error_set_implements_fmt() {
    let src = "use std.io\nu0 show[T: Fmt](T v) { io::println(f\"{v}\") }\n\
               u32 open() !AppErr { oof::IoErr::DENIED }\n\
               u8 main() {\n\
               x := div(1, 0) catch e { io::println(f\"failed: {e} {e:#} {e:>12} {e:<#20.6}\"); 0 }\n\
               y := open() catch e { show(e); [char] s = e.to_str(); 0 }\n\
               0\n}";
    ok(&with_sets(src));
}

/// The alternate form `#` is for error ids and integers in another radix (with the prefix, `{b:#x}`); a radix does
/// not apply to error ids.
#[test]
fn format_specifications_of_error_ids() {
    ok("use std.io\nu8 main() {\n io::println(f\"{255u8:#x} {5:#b}\")\n 0\n}");
    let src = "use std.io\nu8 main() {\n x := div(1, 0) catch e { io::println(f\"{e:x}\"); 0 }\n io::println(f\"{1:#}\")\n 0\n}";
    err(&with_sets(src), "the format specification `x` does not apply to a value of type `MathErr`");
    err(&with_sets(src), "`#` writes an error id with its error set");
}

/// D227: `e.trace()` and `{e:trace}` give the error trace of a caught error, a `std.fmt::ErrorTrace` implementing
/// `Fmt`; `trace` takes no arguments and the specification applies to error ids only.
#[test]
fn error_traces_of_caught_errors() {
    let src = "use std.io\nu8 main() {\n\
               x := div(1, 0) catch e { t := e.trace(); io::println(f\"{t}\\n{e:trace}\"); [char] s = t.to_str(); 0 }\n\
               0\n}";
    let t = ok(&with_sets(src));
    assert_eq!(local_ty(&t, "t"), "struct");
    let src = "u8 main() {\n x := div(1, 0) catch e { _ := e.trace(1); 0 }\n 0\n}";
    err(&with_sets(src), "`trace` takes no arguments");
    let src = "use std.io\nu8 main() {\n io::println(f\"{3:trace}\")\n 0\n}";
    err(src, "the format specification `trace` does not apply to a value of type");
}

/// `@impl(Fmt)` on an error set is redundant: a warning whose fix removes the attribute. The compiler implements
/// no other trait for error sets.
#[test]
fn impl_fmt_on_an_error_set_is_redundant() {
    let src = "@impl(Fmt)\nerrset E ( A )\nu8 main() { 0 }";
    warn(src, "`@impl(Fmt)` is redundant: every error set implements `Fmt`");
    let (_, diags) = check(src);
    let d = diags.list.iter().find(|d| d.msg.contains("is redundant")).expect("the warning");
    assert_eq!(d.fixed(src), "errset E ( A )\nu8 main() { 0 }");
    err("@impl(Clone)\nerrset E ( A )\nu8 main() { 0 }", "`@impl` cannot be written on error sets");
}

/// The source `src` after the fix of the warning whose message contains `needle`.
#[track_caller]
fn fixed_warning(src: &str, needle: &str) -> String {
    let (_, diags) = check(src);
    let found = diags.list.iter().find(|d| d.severity == Severity::Warning && d.msg.contains(needle));
    found.unwrap_or_else(|| panic!("no warning containing {needle:?} in:\n{src}")).fixed(src)
}

/// `errset` is deprecated (D228): an enumeration becomes a copy enum, a union a set alias; the fixed program
/// compiles without the warning.
#[test]
fn errset_declarations_are_deprecated_with_a_fix() {
    let src = "pub errset E ( A, B )\nerrset F(C)\nerrset U = E | F\nu32 f() !U { oof::C }\nu8 main() { 0 }";
    warn(src, "`errset` is deprecated: declare `E` as an enum or set alias");
    warn(src, "hint: declare `U` as `use .. as U`");
    let once = fixed_warning(src, "declare `E`");
    assert_eq!(once, src.replace("pub errset E", "@copy pub enum E"));
    let twice = fixed_warning(&once, "declare `F`");
    let all = fixed_warning(&twice, "declare `U`");
    let expected = "@copy pub enum E ( A, B )\n@copy enum F(C)\nuse E | F as U\nu32 f() !U { oof::C }\nu8 main() { 0 }";
    assert_eq!(all, expected);
    let (_, diags) = check(&all);
    assert!(diags.list.is_empty(), "{:#?}", diags.list);
}

/// The predeclared sets `all` and `empty` are deprecated (D228).
#[test]
fn all_and_empty_are_deprecated() {
    warn("u32 f() !all { 0 }\nu8 main() { 0 }", "`all` is deprecated and will be removed");
    warn("u32 f() !empty { 0 }\nu8 main() { 0 }", "hint: remove the error clause");
}
