//! Error types and error handling (`docs/language-reference/src/errors.md`).

use super::*;
use crate::datastructures::ir::hir::Handler;

/// Error enums used by several tests.
const SETS: &str = "@copy enum MathErr( DIV_ZERO, OVERFLOW )\n\
                    @copy enum IoErr( NOT_FOUND, DENIED )\n\
                    @copy enum ParseErr( NOT_FOUND, BAD )\n\
                    enum AppErr = IoErr | ParseErr\n\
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
fn variants_are_numbered_in_declaration_order() {
    let (t, own) = ok_own(&with_sets("u8 main() { 0 }"));
    let ids: Vec<DefId> = t.variant_ids.ids.iter().copied().filter(|id| own.contains(id)).collect();
    assert_eq!(ids.len(), 6);
    let codes: Vec<u32> = ids.iter().map(|id| t.variant_ids.code(*id)).collect();
    assert_eq!(codes, vec![1, 2, 3, 4, 5, 6]);
    assert!(t.variant_ids.ids.windows(2).all(|w| w[0] < w[1]));
}

// ------------------------------------------------------------------------------------------------
// variants as values
// ------------------------------------------------------------------------------------------------

#[test]
fn error_variants_are_copy_values() {
    let t = ok(&with_sets("u8 main() {\n e := IoErr::DENIED\n f := e\n g := e\n u1 same = f == g\n 0\n}"));
    assert_eq!(local_ty(&t, "e"), "enum");
    let t = ok(&with_sets("u8 main() {\n IoErr e = IoErr::DENIED\n AppErr a = e\n u1 b = a == e\n 0\n}"));
    assert!(has_coercion(&t, Coercion::EnumToSet));
    // ids of unrelated sets can be compared too
    ok(&with_sets("u8 main() {\n u1 b = IoErr::DENIED == MathErr::OVERFLOW\n 0\n}"));
    err(&with_sets("u8 main() {\n u1 b = IoErr::DENIED < IoErr::NOT_FOUND\n 0\n}"), "cannot be applied");
    err(&with_sets("u8 main() {\n AppErr a = IoErr::DENIED\n IoErr b = a\n 0\n}"), "expected `IoErr`, found `AppErr`");
    err(&with_sets("u8 main() { x := MathErr\n 0 }"), "`MathErr` is a type, not a value");
}

#[test]
fn variants_through_set_aliases() {
    ok(&with_sets("u8 main() { AppErr a = AppErr::DENIED\n 0 }"));
    err(
        &with_sets("u8 main() { x := AppErr::NOT_FOUND\n 0 }"),
        "`AppErr::NOT_FOUND` is ambiguous: write one of",
    );
    err(&with_sets("u8 main() { x := AppErr::NOPE\n 0 }"), "the enum `AppErr` has no variant `NOPE`");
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
    err(
        &with_sets("u32 f(IoErr e) {\n match e {\n MathErr::DIV_ZERO => 1,\n _ => 2,\n }\n}\nu8 main() { 0 }"),
        "mismatched types: expected `IoErr`, found a variant of `MathErr`",
    );
    err(
        &with_sets("u32 f(u32 x) {\n match x {\n IoErr::DENIED => 1,\n _ => 2,\n }\n}\nu8 main() { 0 }"),
        "found a variant of `IoErr`",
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
    assert_eq!(local_ty(&t, "e"), "enum");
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
    ok(&with_sets("u0 g() !IoErr { }\nu0 f() !AppErr { g()!\n discard div(1, 2)!! }\nu8 main() { 0 }"));
    err(
        &with_sets("u32 f() !IoErr { div(1, 2)! }\nu8 main() { 0 }"),
        "cannot forward errors of `MathErr`: `MathErr` is not a subset of `IoErr`, the error type of this function",
    );
    err(
        &with_sets("u32 f() { div(1, 2)! }\nu8 main() { 0 }"),
        "cannot forward errors of `MathErr`: this function has no error clause",
    );
    err(
        &with_sets("u32 f() !MathErr { p := thread::spawn { div(1, 2)! }\n Future::join(p) }\nu8 main() { 0 }"),
        "cannot forward errors of `MathErr` out of a spawned block",
    );
}

#[test]
fn throwing_errors() {
    ok(&with_sets("u32 f() !AppErr { oof::DENIED }\nu8 main() { 0 }"));
    ok(&with_sets("u32 f() !AppErr { oof::ParseErr::NOT_FOUND }\nu8 main() { 0 }"));
    ok(&with_sets("u32 f(?u32 o) !AppErr { o else oof::AppErr::BAD }\nu8 main() { 0 }"));
    ok(&with_sets("u32 f() !AppErr { IoErr e = IoErr::DENIED\n oof e }\nu8 main() { 0 }"));
    err(&with_sets("u32 f() !AppErr { oof::NOT_FOUND }\nu8 main() { 0 }"), "`oof::NOT_FOUND` is ambiguous");
    err(&with_sets("u32 f() !IoErr { oof::OVERFLOW }\nu8 main() { 0 }"), "`OVERFLOW` is not a variant of `IoErr`");
    err(
        &with_sets("u32 f() !IoErr { oof::MathErr::OVERFLOW }\nu8 main() { 0 }"),
        "`MathErr::OVERFLOW` is not a variant of `IoErr`, the error type of this function",
    );
    err(
        &with_sets("u32 f() { oof::MathErr::OVERFLOW }\nu8 main() { 0 }"),
        "cannot throw errors of `MathErr`: this function has no error clause",
    );
    err(&with_sets("u32 f() { oof::OVERFLOW }\nu8 main() { 0 }"), "this function has no error clause");
    err(
        &with_sets("u32 f() !IoErr { AppErr e = AppErr::DENIED\n oof e }\nu8 main() { 0 }"),
        "`AppErr` is not a subset of `IoErr`",
    );
    err(&with_sets("u32 f() !IoErr { oof 3 }\nu8 main() { 0 }"), "`oof` needs a variant");
    err(&with_sets("u32 f() !IoErr { oof::IoErr::NOPE }\nu8 main() { 0 }"), "`IoErr::NOPE` is not a variant of an enum");
}

#[test]
fn panicking_with_errors() {
    let t = ok(&with_sets(
        "u8 main() {\n if false { oof::MathErr::OVERFLOW!! }\n e := IoErr::DENIED\n if false { oof e!! }\n 0\n}",
    ));
    let panics = main_body(&t).exprs.iter().filter(|e| matches!(e.kind, ExprKind::PanicWithError { .. })).count();
    assert_eq!(panics, 2);
    // an unqualified id is looked up in the function's own set
    ok(&with_sets("u32 f() !IoErr { oof::DENIED!! }\nu8 main() { 0 }"));
    // D144: another unqualified name panics with that name (see `panics_may_name_undeclared_variants`)
    ok(&with_sets("u8 main() { oof::OVERFLOW!!\n 0 }"));
    ok(&with_sets("u32 f() !IoErr { oof::OVERFLOW!! }\nu8 main() { 0 }"));
}

/// oof has no `panic` function: the error shows `oof "message"!!`, whose message is printed as text.
#[test]
fn panic_calls_hint_aborting_with_a_message() {
    let src = "u8 main() {\n panic(\"bad\")\n 0\n}";
    err(src, "hint: abort with a message: `oof \"message\"!!`");
    assert_eq!(fixed(src, "cannot find function `panic`"), "u8 main() {\n oof \"bad\"!!\n 0\n}");
    let t = ok("u8 main() {\n oof \"bad\"!!\n}");
    let texts = main_body(&t).exprs.iter().filter(|e| matches!(e.kind, ExprKind::PanicWithError { text: Some(_), .. }));
    assert_eq!(texts.count(), 1);
}

// ------------------------------------------------------------------------------------------------
// where errors cannot occur, function pointers
// ------------------------------------------------------------------------------------------------

#[test]
fn functions_that_cannot_have_error_sets() {
    err(&with_sets("u8 main() !MathErr { 0 }"), "`main` cannot have an error clause");
    err(
        &with_sets("@copy struct S(u32 x)\nimpl S { @implicit pub u0 drop(Self self) !MathErr { } }\nu8 main() { 0 }"),
        "a destructor cannot have an error clause",
    );
    err(
        &with_sets("extern \"C\" {\n i32 abs(i32 x) !MathErr;\n}\nu8 main() { 0 }"),
        "functions in an `extern` block cannot have an error clause",
    );
    err(&with_sets("u32 f() !Nope { 1 }\nu8 main() { 0 }"), "cannot find the error type `Nope`");
}

#[test]
fn function_pointers_with_error_sets() {
    let t = ok(&with_sets("u8 main() {\n fn u32 (u32, u32) !MathErr op = div\n u32 r = op(6, 3)!!\n 0\n}"));
    let op = main_body(&t).locals.iter().find(|l| l.name == "op").unwrap();
    assert!(matches!(t.types.kind(op.ty), TyKind::Fn(f) if f.error_ty.is_some()));
    // a superset of the errors
    let t = ok(&with_sets("u8 main() {\n fn u32 (u32, u32) !MathErr | IoErr op = div\n 0\n}"));
    assert!(has_coercion(&t, Coercion::SetWiden));
    err(&with_sets("u8 main() { fn u32 (u32, u32) !IoErr op = div\n 0 }"), "mismatched types");
    err(
        &with_sets("u8 main() { fn u32 (u32, u32) op = div\n 0 }"),
        "expected `fn u32 (u32, u32)`, found `fn u32 (u32, u32) !MathErr`",
    );
    err(
        &with_sets("u32 plain(u32 a, u32 b) { a }\nu8 main() { fn u32 (u32, u32) !MathErr op = plain\n 0 }"),
        "pass a lambda that calls the function: `(x1, x2) => plain(x1, x2)`",
    );
}

/// A function pointer keeps its errors where they are: it converts to more errors only if both types store them
/// alike, while the name of a function always converts (`monomorphization::fn_adapters`).
#[test]
fn function_pointers_to_errors_with_values() {
    let program = |rest: &str| with_sets(&format!("@copy enum Text( LINE(u32 n) )\nenum Any = MathErr | Text\n{rest}\nu8 main() {{ 0 }}"));
    let converts = |from: &str, to: &str| {
        let convert = format!("u32 run(fn u32 (u32) !{to} f) {{ f(1) catch 0 }}\nu32 pass_on(fn u32 (u32) !{from} f) {{ run(f) }}");
        program(&convert)
    };
    ok(&converts("MathErr", "MathErr | IoErr"));
    ok(&converts("Any", "MathErr | Text"));
    for (from, to) in [
        ("MathErr", "MathErr | Text"),
        ("Text", "MathErr | Text"),
        ("MathErr", "Any"),
        ("MathErr | Text", "MathErr | IoErr | Text"),
        ("MathErr", "MathErr | u32"),
    ] {
        err(&converts(from, to), "is stored in another form");
    }
    ok(&program("u32 half(u32 n) !MathErr { n / 2 }\nfn u32 (u32) !MathErr | Text g = half\nfn u32 (u32) !Any h = x => half(x)!"));

    let src = converts("MathErr", "MathErr | Text");
    let d = error_with(&src, "mismatched types: expected `fn u32 (u32) !MathErr | Text`, found `fn u32 (u32) !MathErr`");
    let hint = "declare `f` with the type `fn u32 (u32) !MathErr | Text`, or pass a lambda that calls it: `x => f(x)!`";
    assert_eq!(d.hints(), vec![hint]);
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
    let src = "@copy enum IoErr( NOT_FOUND )\n@copy enum ParseErr( BAD )\nu32 read() !IoErr { 1 }\n\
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

/// D144: `oof::NAME!!` may name an id that no error type declares (it panics printing the name); a throw still needs an
/// id of the function's error type.
#[test]
fn panics_may_name_undeclared_variants() {
    let t = ok("u8 main() {\n oof::SHOULD_NOT_HAPPEN!!\n}\n");
    assert!(main_body(&t).exprs.iter().any(|e| matches!(&e.kind, ExprKind::PanicNamed(n) if n == "SHOULD_NOT_HAPPEN")));
    ok("@copy enum E( BAD )\nu8 f() !E {\n oof::ELSEWHERE!!\n}\nu8 main() { 0 }");
    err("u8 main() {\n oof::NOPE\n}\n", "cannot find the variant `NOPE`: this function has no error clause");
    err("@copy enum E( BAD )\nu8 f() !E {\n oof::NOPE\n}\nu8 main() { 0 }", "or panic with `oof::NOPE!!`");
}

// ------------------------------------------------------------------------------------------------
// formatting (D154)
// ------------------------------------------------------------------------------------------------

/// Every enum without payloads implements `Fmt`: a caught error of a set or a combined set can be written into an f-string, as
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

/// The alternate form `#` is for variants and integers in another radix (with the prefix, `{b:#x}`); a radix does
/// not apply to variants.
#[test]
fn format_specifications_of_variants() {
    ok("use std.io\nu8 main() {\n io::println(f\"{255u8:#x} {5:#b}\")\n 0\n}");
    let src = "use std.io\nu8 main() {\n x := div(1, 0) catch e { io::println(f\"{e:x}\"); 0 }\n io::println(f\"{1:#}\")\n 0\n}";
    err(&with_sets(src), "the format specification `x` does not apply to a value of type `MathErr`");
    err(&with_sets(src), "`#` writes a variant of an enum without payloads with its enum");
}

/// D227: `e.trace()` and `{e:trace}` give the error trace of a caught error, a `std.fmt::ErrorTrace` implementing
/// `Fmt`; `trace` takes no arguments and the specification applies to variants and to errors bound by `catch`.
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
    // an error carried as a value has a trace where `catch` binds it, not as any value of its type
    let src = "use std.io\nu32 f() ![char] { oof \"no\" }\n\
               u8 main() {\n x := f() catch e { t := e.trace(); io::println(f\"{e:trace}\"); 0 }\n 0\n}";
    ok(src);
    let src = "use std.io\nu0 show([char] e) { io::println(f\"{e:trace}\") }\nu8 main() { 0 }";
    err(src, "hint: format the error bound by `catch e { .. }` itself, or remove `:trace`");
}

/// The predeclared sets `all` and `empty` were removed (D228): unknown error types with a hint.
#[test]
fn all_and_empty_were_removed() {
    err("u32 f() !all { 0 }\nu8 main() { 0 }", "cannot find the error type `all` in this scope");
    err("u32 f() !all { 0 }\nu8 main() { 0 }", "hint: name the error types the function forwards");
    err("u32 f() !empty { 0 }\nu8 main() { 0 }", "hint: remove the error clause");
}
