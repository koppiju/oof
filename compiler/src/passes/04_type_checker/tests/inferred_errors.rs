//! Inferred error sets (D249, `docs/language-reference/src/errors.md#inferred-error-sets`).

use crate::datastructures::types::display::{self, ItemName};
use super::*;

/// Declarations used by several tests.
const DECLS: &str = "@copy enum ParseErr( EMPTY, BAD )\n\
                     @copy enum IoErr( NOT_FOUND )\n\
                     u32 parse(u32 n) !ParseErr { if n == 0 { oof::EMPTY }\n n }\n\
                     u32 open(u32 n) !IoErr { if n == 0 { oof::NOT_FOUND }\n n }\n";

/// The error type of the result of `call` stored in `main`, as written in diagnostics (`#n` for the enums).
fn inferred(fns: &str, call: &str) -> String {
    let t = ok(&format!("{DECLS}{fns}\nu8 main() {{\n r := {call}\n 0\n}}\n"));
    let l = main_body(&t).locals.iter().find(|l| l.name == "r").expect("local");
    let TyKind::Enum { args, .. } = t.types.kind(l.ty) else { panic!("not a stored result") };
    let names = |d: DefId| ItemName::of(format!("#{}", d.0));
    display::render_ty(args[1], &mut |ty| t.types.kind(ty).clone(), &names)
}

#[test]
fn the_set_is_the_union_of_forwarded_and_thrown_errors() {
    let set = inferred("u32 f(u32 n) ! {\n if n == 1 { oof \"one\" }\n if n == 2 { oof 2u32 }\n parse(n)! + open(n)!\n}", "f(1)");
    assert_eq!(set.matches('|').count(), 3, "{set}");
    assert!(set.contains("[char]") && set.contains("u32"), "{set}");
    // a qualified variant throws its enum; a stored result returned forwards its error type
    let set = inferred("u32 f(u32 n) ! { oof::IoErr::NOT_FOUND }", "f(1)");
    assert!(!set.contains('|'), "{set}");
    inferred("u32 f(u32 n) ! {\n r := parse(n)\n r\n}", "f(1)");
}

#[test]
fn mutually_recursive_functions_get_the_least_sets() {
    let fns = "u32 even(u32 n) ! {\n if n == 0 { return 1 }\n odd(n - 1)!\n}\n\
               u32 odd(u32 n) ! {\n if n == 0 { oof::ParseErr::EMPTY }\n even(n - 1)!\n}\n\
               u32 alone(u32 n) ! { alone(n)! }";
    assert_eq!(inferred(fns, "even(2)"), inferred(fns, "odd(2)"));
    assert!(!inferred(fns, "even(2)").contains('|'));
    // a function that only forwards its own errors cannot fail
    assert_eq!(inferred(fns, "alone(2)"), "empty");
}

/// `src` after the fix of its first warning.
fn fixed_warning(src: &str) -> String {
    let (_, diags) = check(src);
    diags.list.iter().find(|d| d.severity == Severity::Warning).expect("a warning").fixed(src)
}

#[test]
fn an_empty_set_is_a_warning() {
    warn(&format!("{DECLS}u32 f() ! {{ 1 }}\nu8 main() {{ 0 }}"), "`f` cannot fail: its inferred error set is empty");
    // the fix removes the `!`
    assert!(fixed_warning(&format!("{DECLS}u32 f() ! {{ 1 }}\nu8 main() {{ 0 }}")).contains("u32 f() { 1 }"));
    // a body with errors may hide its throws: no warning
    let (_, diags) = check(&format!("{DECLS}u32 g() ! {{ oof::A }}\nu8 main() {{ 0 }}"));
    assert!(diags.list.iter().all(|d| !d.msg.contains("cannot fail")));
}

#[test]
fn a_bare_bang_needs_a_body() {
    err(&format!("{DECLS}use fn u32 () ! as F\nu8 main() {{ 0 }}"), "an error set cannot be inferred in a function type");
    err(&format!("{DECLS}trait T {{ u32 f() ! }}\nu8 main() {{ 0 }}"), "an error set cannot be inferred in a trait member");
    err(
        &format!("{DECLS}trait T {{ u32 f() !IoErr }}\n@copy struct S()\nimpl T for S {{ u32 f() ! {{ 1 }} }}\nu8 main() {{ 0 }}"),
        "an error set cannot be inferred in a trait member",
    );
    err(&format!("{DECLS}Result[u32, IoErr] f() ! {{ 1 }}\nu8 main() {{ 0 }}"), "cannot infer its error set as well");
    err(
        &format!("{DECLS}u32 f() ! {{ oof::EMPTY }}\nu8 main() {{ 0 }}"),
        "the error set of this function is inferred: name the variant through its enum",
    );
}

#[test]
fn callers_handle_the_inferred_set() {
    ok(&format!(
        "{DECLS}u32 f(u32 n) ! {{\n if n == 1 {{ oof \"one\" }}\n parse(n)!\n}}\n\
         u32 g(u32 n) ![char] | ParseErr | IoErr {{ f(n)! + open(n)! }}\n\
         u32 h(u32 n) {{ f(n) catch e {{ match e {{ [char] m => 1, ParseErr p => 2 }} }} }}\nu8 main() {{ 0 }}"
    ));
    err(&format!("{DECLS}u32 f(u32 n) ! {{ parse(n)! }}\nu32 g(u32 n) !IoErr {{ f(n)! }}\nu8 main() {{ 0 }}"), "is not a subset");
}
