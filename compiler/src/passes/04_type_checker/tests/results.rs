//! `Result[T, E]` (D228, `docs/language-reference/src/types/results.md`): the prelude enum that `T f() !E` stands
//! for. A function may write either form; both are the same signature, also in function types and trait impls.

use super::*;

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
    assert!(own_fns.iter().all(|(_, f)| f.errset.is_some()));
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
fn results_are_only_return_types_so_far() {
    err(&with_enums("u8 main() { Result[u32, ParseErr] r = 1; 0 }"), "can only be the return type of a function");
    err(&with_enums("u0 f(Result[u32, ParseErr] r) {}\nu8 main() { 0 }"), "can only be the return type");
    err(&with_enums("Result[u32, ParseErr] f() !RangeErr { 1 }\nu8 main() { 0 }"), "cannot have an error clause as well");
    err(&with_enums("Result[u32] f() { 1 }\nu8 main() { 0 }"), "`Result` takes two type arguments, found 1");
    err(&with_enums("@copy struct S(u8 x)\nResult[u32, S] f() { 1 }\nu8 main() { 0 }"), "cannot be the error type");
    // a call of either form must be handled
    err(&with_enums("Result[u32, ParseErr] f() { 1 }\nu8 main() { u32 x = f(); 0 }"), "unhandled errors of `ParseErr`");
}
