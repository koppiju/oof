//! `Result[T, E]` (D228, `docs/language-reference/src/types/results.md`): the prelude enum that `T f() !E` stands
//! for. A function may write either form; both are the same signature, also in function types and trait impls.

use super::*;
use crate::datastructures::ir::hir::Handler;

const ENUMS: &str = "@copy enum ParseErr(Empty, BadDigit)\n@copy enum RangeErr(TooBig)\n";

fn with_enums(rest: &str) -> String {
    format!("{ENUMS}{rest}")
}

#[test]
fn result_return_types_are_error_clauses() {
    let (t, own) = ok_own(&with_enums(
        "Result[u32, ParseErr] digit(char c) { if c < '0' { oof::BadDigit }\n 1 }\n\
         u32 twice(char c) !ParseErr | RangeErr { digit(c)! * 2 }\n\
         Result[u32, ParseErr | RangeErr] thrice(char c) { digit(c)! * 3 }\n\
         u8 main() {\n u32 a = digit('1')!!\n u32 b = thrice('2') catch e { 0 }\n 0\n}",
    ));
    // every function with a `char` parameter is fallible, whichever way it is written
    let own_fns: Vec<_> = t.fns.iter().filter(|(d, f)| own.contains(d) && f.params.len() == 1).collect();
    assert_eq!(own_fns.len(), 3);
    assert!(own_fns.iter().all(|(_, f)| f.error_ty.is_some()));
    // the two forms are one signature: a pointer of either type takes a function of the other
    ok(&with_enums(
        "Result[u32, ParseErr] digit(char c) { 1 }\nu32 other(char c) !ParseErr { 2 }\n\
         u8 main() {\n fn u32 (char) !ParseErr f = digit\n fn Result[u32, ParseErr] (char) g = other\n \
         fn Result[u32, ParseErr | RangeErr] (char) h = digit\n 0\n}",
    ));
}

#[test]
fn trait_impls_may_use_either_form() {
    ok(&with_enums(
        "trait Parse { u32 .get() !ParseErr | RangeErr }\n@copy struct A(u32 v)\n@copy struct B(u32 v)\n\
         impl Parse for A { Result[u32, RangeErr] .get() { oof::TooBig } }\n\
         impl Parse for B { u32 .get() !ParseErr { this.v } }\nu8 main() { 0 }",
    ));
}

#[test]
fn result_return_types_are_checked() {
    err(&with_enums("Result[u32, ParseErr] f() !RangeErr { 1 }\nu8 main() { 0 }"), "cannot have an error clause as well");
    err(&with_enums("Result[u32] f() { 1 }\nu8 main() { 0 }"), "`Result` takes two type arguments, found 1");
    err(&with_enums("Result[u32, u0] f() { 1 }\nu8 main() { 0 }"), "cannot be the error type");
    // a call of either form must be handled
    err(&with_enums("Result[u32, ParseErr] f() { 1 }\nu8 main() { u32 x = f(); 0 }"), "unhandled errors of `ParseErr`");
}

// ------------------------------------------------------------------------------------------------
// results as values
// ------------------------------------------------------------------------------------------------

const DIGIT: &str = "u32 digit(char c) !ParseErr { if c < '0' { oof::BadDigit }\n 1 }\n";

fn with_digit(rest: &str) -> String {
    format!("{ENUMS}{DIGIT}{rest}")
}

#[test]
fn outcomes_are_stored_where_a_result_is_expected() {
    let t = ok(&with_digit(
        "u0 take(Result[u32, ParseErr] r) { discard r catch { 0 } }\n\
         u8 main() {\n r := digit('1')\n Result[u32, ParseErr | RangeErr] w = digit('2')\n take(digit('3'))\n \
         u32 a = r!!\n u32 b = w catch { 0 }\n 0\n}",
    ));
    assert!(has_coercion(&t, Coercion::StoreResult));
    // a value where a result is expected is `Ok`, a stored result widens to a larger error type
    let t = ok(&with_digit(
        "u8 main() {\n Result[u32, ParseErr] a = 5\n Result[u32, ParseErr | RangeErr] b = a\n \
         Result[u32, ParseErr] c = Err(ParseErr::Empty)\n u32 x = b catch { 0 }\n u32 y = c catch { 0 }\n 0\n}",
    ));
    assert!(has_coercion(&t, Coercion::ResultWiden));
    err(&with_digit("u8 main() { Result[u32, RangeErr] r = digit('1'); 0 }"), "mismatched types");
    // a value is not narrowed: the error type must contain the stored one
    err(&with_digit("u8 main() { r := digit('1'); Result[u32, RangeErr] s = r; 0 }"), "mismatched types");
}

#[test]
fn results_are_handled_matched_and_never_lost() {
    ok(&with_digit(
        "u32 f() !ParseErr {\n r := digit('1')\n u32 v = r!\n v\n}\n\
         u8 main() {\n r := digit('2')\n u32 v = match r { Ok(v) => v, Err(_) => 0 }\n u8 n = 0\n n\n}",
    ));
    err(&with_digit("u8 main() { r := digit('1'); r; 0 }"), "unhandled result of type `Result[u32, ParseErr]`");
    err(&with_digit("u8 main() { r := digit('1'); discard r; 0 }"), "unhandled result");
    // a call's outcome is still handled where a plain value is expected
    err(&with_digit("u8 main() { u32 x = digit('1'); 0 }"), "unhandled errors of `ParseErr`");
    err(&with_digit("u8 main() { digit('1'); 0 }"), "unhandled errors of `ParseErr`");
}

#[test]
fn stored_results_are_returned_as_outcomes() {
    ok(&with_digit(
        "u32 f(char c) !ParseErr | RangeErr {\n r := digit(c)\n if c == '0' { return r }\n r\n}\nu8 main() { 0 }",
    ));
    // not into a smaller error type, and not where a plain value is expected
    err(&with_digit("u32 f(char c) !RangeErr {\n r := digit(c)\n r\n}\nu8 main() { 0 }"), "mismatched types");
    err(&with_digit("u32 f(char c) {\n r := digit(c)\n r\n}\nu8 main() { 0 }"), "mismatched types");
}

#[test]
fn results_of_copy_types_are_copied() {
    ok(&with_digit("u8 main() {\n r := digit('1')\n s := r\n u32 a = r!!\n u32 b = s!!\n 0\n}"));
}

// ------------------------------------------------------------------------------------------------
// any error type
// ------------------------------------------------------------------------------------------------

#[test]
fn any_type_can_be_an_error_type() {
    ok("use std.io\nu0 check(u32 n) ![char] { if n > 9 { oof \"too big\" } }\n\
        u32 twice(u32 n) ![char] { check(n)!\n n * 2 }\n\
        u8 main() {\n check(3) catch e { io::println(e) }\n u32 v = twice(4) catch e { 0 }\n r := twice(5)\n \
        u32 w = r catch { 1 }\n 0\n}");
    // a struct error raised by value, a sum type
    ok("@copy struct Pos(u32 line)\nenum Err(At(Pos p), End)\n\
        u8 f(u8 x) !Err { if x == 0 { oof Err::End }\n if x == 1 { oof Err::At(Pos(1)) }\n x }\nu8 main() { 0 }");
}

#[test]
fn error_values_must_fit_the_error_type() {
    let text = "u0 check(u32 n) ![char] { if n > 9 { oof \"too big\" } }\n";
    // forwarding needs the same type, raising converts to it
    err(&format!("{text}u32 f(u32 n) ![]char {{ check(n)!\n 1 }}\nu8 main() {{ 0 }}"), "cannot be the error type");
    err(&format!("{text}@copy enum E(A)\nu32 f(u32 n) !E {{ check(n)!\n 1 }}\nu8 main() {{ 0 }}"), "cannot forward errors of `[char]`");
    err(&format!("{text}u0 g() ![char] {{ oof 5 }}\nu8 main() {{ 0 }}"), "mismatched types");
    err_labeled(
        &format!("{text}u0 g() ![char] {{ oof::Bad }}\nu8 main() {{ 0 }}"),
        "`oof::Bad` needs an enum as error type, this function fails with `[char]`",
        &["declared here"],
    );
    err("u0 g() !u0 { }\nu8 main() { 0 }", "`u0` cannot be the error type of a function");
    err("u0 g() !&u8 { }\nu8 main() { 0 }", "it holds the link `&u8`");
    // a type parameter is an error type too; its instances decide how the error is held
    ok("u32 g[E](E e, u1 fail) !E { if fail { oof e }\n 1 }\n@copy enum A(X)\n        u8 main() { u32 a = g(A::X, true) catch { 2 }\n u32 b = g(\"text\".to_str(), false)!!\n 0 }");
}

#[test]
fn a_linear_error_is_bound_to_be_consumed() {
    let src = "@linear struct L(u8 x)\nu0 f() !L { oof L(1) }\n";
    err(&format!("{src}u8 main() {{ f() catch {{ }}\n 0 }}"), "must be consumed, but `catch` drops it");
}

#[test]
fn oof_constructs_variants_with_payloads() {
    let src = "@copy struct Pos(u32 line)\nenum PErr(At(Pos p), End)\n";
    ok(&format!("{src}u8 f(u8 x) !PErr {{ if x == 0 {{ oof::End }}\n if x == 1 {{ oof::At(Pos(1)) }}\n \
                 if x == 2 {{ oof::PErr::At(p: Pos(2)) }}\n x }}\nu8 main() {{ 0 }}"));
    err(&format!("{src}u8 f(u8 x) !PErr {{ oof::At }}\nu8 main() {{ 0 }}"), "the variant `At` has a payload");
    err(&format!("{src}u8 f(u8 x) !PErr {{ oof::Nope(1) }}\nu8 main() {{ 0 }}"), "`Nope` is no variant of `PErr`");
    err(&format!("{src}u8 f(u8 x) !PErr {{ oof::At(5) }}\nu8 main() {{ 0 }}"), "mismatched types");
    err("u8 f(u8 x) ![char] { oof::At(5) }\nu8 main() { 0 }", "`oof::At` needs an enum as error type");
}

#[test]
fn forwarding_converts_errors_by_implicit_constructors() {
    let src = "@copy enum FsErr(NotFound)\nstruct AppError([char] what)\n\
               impl AppError { @implicit pub Self init(FsErr e) { Self(\"fs\".to_str()) } }\n\
               u32 open() !FsErr { oof::NotFound }\n";
    let t = ok(&format!("{src}u32 load() !AppError {{ open()! }}\nu8 main() {{ 0 }}"));
    let forwards_converted = t.bodies.values().any(|b| {
        b.exprs.iter().any(|e| matches!(e.kind, ExprKind::Handle { handler: Handler::ForwardConverted { .. }, .. }))
    });
    assert!(forwards_converted);
    // without a conversion, the error types must fit
    err("@copy enum FsErr(NotFound)\nstruct Other([char] w)\nu32 open() !FsErr { oof::NotFound }\n\
         u32 load() !Other { open()! }\nu8 main() { 0 }", "cannot forward errors of `FsErr`");
}

#[test]
fn fallible_and_from_error_types() {
    let parsed = "@copy enum PErr(Bad)\nstruct Parsed(u32 v, u1 ok)\n\
                  impl Fallible[u32, PErr] for Parsed {\n Result[u32, PErr] into_result(Self self) { if !self.ok { oof::Bad }\n self.v }\n}\n";
    ok(&format!("{parsed}u32 f() !PErr {{ Parsed(1, true)! }}\nu8 main() {{ u32 x = Parsed(1, false) catch {{ 0 }}\n 0 }}"));
    let response = "@copy enum FsErr(NotFound)\n@copy struct Resp(u16 code)\n\
                    impl FromError[FsErr] for Resp { Self from_error(FsErr error) { Resp(404) } }\n\
                    u32 open() !FsErr { oof::NotFound }\n";
    let t = ok(&format!("{response}Resp serve() {{ n := open()!\n Resp(200) }}\nu8 main() {{ 0 }}"));
    let returns = t.bodies.values().any(|b| {
        b.exprs.iter().any(|e| matches!(e.kind, ExprKind::Handle { handler: Handler::ReturnFromError { .. }, .. }))
    });
    assert!(returns);
    // a return type that does not implement `FromError` cannot take the error
    err("@copy enum FsErr(NotFound)\nu32 open() !FsErr { oof::NotFound }\nu32 serve() { open()! }\nu8 main() { 0 }",
        "this function has no error clause");
}

/// A type may implement `FromError` once per error type: `x!` takes the impl for the error's own type, else the one
/// for a type it widens into; several on that level are ambiguous, and an explicit call needs the impl for the types
/// of its arguments.
#[test]
fn from_error_impls_per_error_type() {
    let impls = "@copy enum A(X)\n@copy enum B(Y)\n@copy enum C(Z)\n@copy struct R(u8 v)\n\
                 impl FromError[A] for R { Self from_error(A e) { R(1) } }\n\
                 impl FromError[B | C] for R { Self from_error(B | C e) { R(2) } }\n\
                 u32 a() !A { oof::X }\nu32 b() !B { oof::Y }\n";
    ok(&format!("{impls}R f() {{ x := a()!\n y := b()!\n R::from_error(A::X) }}\nu8 main() {{ 0 }}"));
    err(&format!("{impls}R f() {{ R::from_error(B::Y) }}\nu8 main() {{ 0 }}"), "`R` does not implement `FromError[B]`");
    let ambiguous = "@copy enum A(X)\n@copy enum B(Y)\n@copy enum C(Z)\n@copy struct R(u8 v)\n\
                     impl FromError[A | B] for R { Self from_error(A | B e) { R(1) } }\n\
                     impl FromError[A | C] for R { Self from_error(A | C e) { R(2) } }\n\
                     u32 a() !A { oof::X }\nR f() { x := a()!\n R(0) }\nu8 main() { 0 }";
    err(ambiguous, "`!` cannot choose how `R` takes the error of type `A`");
    err(ambiguous, "hint: implement `FromError[A]` for `R`");
}

/// D241: `catch` and `else` chain from left to right, each removing one layer of its operand, and the value given to
/// either is the inner one (`some(0)` after `catch`, `Ok(0)` after `else`).
#[test]
fn catch_and_else_remove_one_layer_each() {
    let t = ok(&with_enums(
        "?u32 find(u1 f) !ParseErr { if f { oof::Empty }\n some(1) }\n?Result[u32, ParseErr] cached() { none }\n\
         u8 main() {\n Result[?u32, ParseErr] r = find(true)\n a := r catch 0 else 0\n b := r catch 0\n \
         o := cached()\n c := o else 0 catch 1\n d := o else 0\n e := find(false) catch 0 else 1\n 0\n}",
    ));
    assert_eq!(local_ty(&t, "a"), "u32");
    assert_eq!(local_ty(&t, "b"), "?u32");
    assert_eq!(local_ty(&t, "c"), "u32");
    assert_eq!(local_ty(&t, "d"), "enum");
    assert_eq!(local_ty(&t, "e"), "u32");
    assert!(has_coercion(&t, Coercion::WrapSome));
    // in the other order, each operator meets the wrong layer
    let decls = "?Result[u32, ParseErr] cached() { none }\nResult[?u32, ParseErr] found() { none }\n";
    let unhandled = format!("{decls}u8 main() {{ x := found() else 0 catch 1\n 0 }}");
    err(&with_enums(&unhandled), "unhandled errors of `ParseErr`");
    let stored = format!("{decls}u8 main() {{ Result[?u32, ParseErr] r = found()\n x := r else 0 catch 1\n 0 }}");
    err(&with_enums(&stored), "the left operand of `else` must be an optional");
    let optional = format!("{decls}u8 main() {{ x := cached() catch 0 else 1\n 0 }}");
    err(&with_enums(&optional), "`catch` can only be applied");
}

/// D241: the value after `catch` is typed like a branch, and a variable after `catch` is a value.
#[test]
fn catch_values_are_typed_like_branches() {
    let src = "u32 digit(char c) !ParseErr { if c < '0' { oof::BadDigit }\n 1 }\n";
    let t = ok(&with_enums(&format!("{src}u8 main() {{ u32 fallback = 7\n x := digit('a') catch fallback\n 0 }}")));
    assert_eq!(local_ty(&t, "x"), "u32");
    let t = ok(&with_enums(&format!("{src}u8 main() {{ ?u32 x = digit('a') catch none\n 0 }}")));
    assert_eq!(local_ty(&t, "x"), "?u32");
    ok(&with_enums(&format!("{src}u32 f() {{ digit('a') catch return 2 }}\nu8 main() {{ 0 }}")));
    err(
        &with_enums(&format!("{src}u8 main() {{ x := digit('a') catch true\n 0 }}")),
        "the call and the value after `catch` have incompatible types",
    );
}

/// D241: an unhandled call in the operand of a `catch` that is a prefix or binary operation explains that the
/// `catch` handles the whole operand, with the parenthesized form as the hint.
#[test]
fn catch_after_an_operator_explains_its_operand() {
    let src = "u32 digit(char c) !ParseErr { if c < '0' { oof::BadDigit }\n 1 }\n";
    err_labeled(
        &with_enums(&format!("{src}u8 main() {{ x := 1 + digit('a') catch 0\n 0 }}")),
        "put the operand and the handler in parentheses: `1 + (digit('a') catch ..)`",
        &["the `catch` after it handles `1 + digit('a')`, not the call"],
    );
    err(
        &with_enums(&format!("{src}u8 main() {{ x := -digit('a') catch 0\n 0 }}")),
        "`-(digit('a') catch ..)`",
    );
    // only the explained error: the `catch` of the operand is not reported as well
    let (_, diags) = check(&with_enums(&format!("{src}u8 main() {{ x := new digit('a') catch 0\n 0 }}")));
    let errors: Vec<&String> = diags.errors().map(|d| &d.msg).collect();
    assert_eq!(errors.len(), 1, "{errors:#?}");
}

/// D241: `Result[T, E]` implements `Fmt` when `T` and `E` do.
#[test]
fn results_are_formatted_if_value_and_error_are() {
    ok(&with_enums("u8 main() {\n Result[u32, ParseErr] r = 1\n [char] s = f\"{r}\"\n 0\n}"));
    err(
        &with_enums(
            "struct Opaque(u32 v)\nu8 main() {\n Result[Opaque, ParseErr] r = Opaque(1)\n [char] s = f\"{r}\"\n 0\n}",
        ),
        "cannot be formatted",
    );
}

#[test]
fn calls_matched_by_result_patterns_are_stored() {
    // `Ok(..)` / `Err(..)`, bare or qualified, take the call as its `Result[T, E]`, like `r := f()` before the match
    ok(&with_digit(
        "u8 main() {\n mut u32 sum = 0\n while Ok(d) = digit('1') { sum += d; break }\n \
         if Result::Ok(v) = digit('2') { u32 w = v; sum += w }\n if Err(ParseErr::BadDigit) = digit('x') { sum += 1 }\n \
         u32 m = match digit('3') { Ok(v) => v, Err(e) => 0 }\n \
         match digit('4') { Ok(_) | Err(ParseErr::Empty) => {}, other => {} }\n 0\n}",
    ));
    // the value has the substituted type `u32`, the error the type `ParseErr`
    err(&with_digit("u8 main() { if Ok(v) = digit('1') { u1 b = v }\n 0 }"), "expected `u1`, found `u32`");
    err(&with_digit("u8 main() { if Err(e) = digit('1') { u32 x = e }\n 0 }"), "found `ParseErr`");
    err(&with_digit("u8 main() { u32 m = match digit('3') { Ok(v) => v }\n 0 }"), "non-exhaustive match");
}

#[test]
fn calls_matched_by_other_patterns_are_handled() {
    let maybe = "?u32 maybe(u32 n) !ParseErr { if n > 3 { oof::Empty }\n some(n) }\n";
    let src = with_enums(&format!("{maybe}u8 main() {{ if some(x) = maybe(2) {{ }}\n 0 }}"));
    err_labeled(&src, "unhandled errors of `ParseErr`", &["`some(x)` matches the value of the call"]);
    err(&src, "`if Ok(x) = maybe(2) { .. }`");
    // a `match` on the value reports the call once, without a follow-on coverage warning
    let src = with_enums(&format!("{maybe}u8 main() {{ match maybe(1) {{ some(x) => {{}}, none => {{}} }}\n 0 }}"));
    let (_, diags) = check(&src);
    assert_eq!(diags.errors().count(), 1, "{:#?}", diags.errors().map(|d| &d.msg).collect::<Vec<_>>());
    assert!(diags.list.iter().all(|d| !d.msg.contains("unreachable")));
    // a handled call is matched by its value
    ok(&with_enums(&format!("{maybe}u8 main() {{ if some(x) = maybe(2)!! {{ }}\n 0 }}")));
}
