//! Optional chains after a call that can fail (`f()?.m()`, `docs/language-reference/src/expr/operators.md`), and the
//! errors that an `else` was meant for.

use super::*;
use crate::datastructures::ir::hir::{self, Handler};

const BAG: &str = "@copy enum E(Missing)\nstruct Bag([u32] items, ?*mut Bag next)\n\
    impl Bag {\n pub usize .count() { this.items.len }\n pub ?u32 .first() { none }\n \
    pub u32 .at(usize i) !E { this.items[i] }\n pub u0 mut.add(u32 v) { this.items.push(v) }\n \
    pub [u32] into_items(Self self) { i, .. := self\n i }\n}\n\
    Bag bag() !E { Bag(new [u32], none) }\n?Bag maybe() !E { none }\n\
    &?Bag shared(&?Bag b) !E { b }\n&mut ?Bag exclusive(&mut ?Bag b) !E { b }\nu32 num() !E { 1 }\n";

/// A program with `stmts` in `main`.
fn bags(stmts: &str) -> String {
    format!("{BAG}u8 main() {{\n mut ?Bag b = none\n{stmts}\n 0\n}}")
}

/// The first error of `main` with `stmt` that contains `needle`, its hints in the order shown.
#[track_caller]
fn hints(stmt: &str, needle: &str) -> Vec<String> {
    error_with(&bags(stmt), needle).hints().into_iter().map(String::from).collect()
}

/// Expects the single error of `stmt` to contain `needle`, and its fix to give `fixed`, which has no errors.
#[track_caller]
fn fixed_to(stmt: &str, needle: &str, expected: &str) {
    let src = bags(stmt);
    let (_, diags) = check(&src);
    assert_eq!(diags.errors().count(), 1, "{:#?}", diags.errors().map(|d| &d.msg).collect::<Vec<_>>());
    assert_eq!(fixed(&src, needle), bags(expected));
    ok(&bags(expected));
}

#[test]
fn an_error_makes_the_chain_none() {
    let t = ok(&bags(
        "n := bag()?.count()\n f := maybe()?.first()\n deep := maybe()?.next?.at(1)!!\n items := bag()?->into_items()\n \
         mid := b?.at(1) catch 0\n s := shared(&b)?.count()\n bag()?.add(1)\n exclusive(&mut b)?.add(1)\n \
         exclusive(&mut b)?.next = none\n sum := (bag())?.count() else 0",
    ));
    for (name, ty) in [("n", "?usize"), ("f", "?u32"), ("deep", "?u32"), ("s", "?usize"), ("sum", "usize")] {
        assert_eq!(local_ty(&t, name), ty, "{name}");
    }
    let caught = |e: &&hir::Expr| {
        matches!(e.kind, ExprKind::Handle { handler: Handler::Catch { binding: None, .. }, .. })
    };
    // the nine calls before `?.` or `?->`, and the written `catch`
    assert_eq!(main_body(&t).exprs.iter().filter(caught).count(), 10);
}

#[test]
fn function_values_and_generic_calls_may_fail_before_a_chain() {
    ok(&bags("fn Bag () !E f = bag\n n := f()?.count()\n g := () => bag()!\n m := g()?.count()"));
    let t = ok(&format!(
        "{BAG}trait Make {{ Self make() !E }}\nimpl Make for Bag {{ Bag make() !E {{ bag()! }} }}\n\
         struct Cell[T](T value)\nCell[T] cell[T: Affine](T v) !E {{ Cell(v) }}\n\
         ?T get[T: Affine](T v) {{ cell(v)?.value }}\nu8 main() {{\n ?u32 a = get(1u32)\n b := get(a)\n 0\n}}"
    ));
    // an optional `T` stays a layer of its own
    assert_eq!(local_ty(&t, "b"), "??u32");
}

#[test]
fn the_last_call_of_a_chain_is_handled_as_before() {
    err(&bags("x := bag()?.at(1)"), "unhandled errors of `E` from call to `at`");
    ok(&bags("x := bag()?.at(1) catch 0 else 1"));
    // a later `!` needs an error clause, the call before `?.` does not
    err(&bags("x := bag()?.at(1)!"), "cannot forward errors of `E`");
    ok(&format!(
        "{BAG}enum F(Other)\n?u32 f() !E {{ bag()?.at(1)! }}\n?usize g() !F {{ bag()?.count() }}\nu8 main() {{ 0 }}"
    ));
}

#[test]
fn a_linear_error_is_not_dropped() {
    let src = format!(
        "{BAG}@linear struct Held(u32 id)\nBag held() !Held {{ oof Held(1) }}\n\
         u8 main() {{\n n := held()?.count()\n 0\n}}"
    );
    err_labeled(
        &src,
        "the error of type `Held` must be consumed, but `?.` drops it",
        &["`?.` turns the error into `none`"],
    );
    err(&src, "bind and consume it, then go on: `held() catch e { .. }`");
}

#[test]
fn only_a_call_gives_its_error_to_the_chain() {
    let src = bags("r := bag()\n n := r?.count()");
    err_labeled(
        &src,
        "`?.` can only follow an optional or a call that can fail, found `Result[Bag, E]`",
        &["this is a stored result"],
    );
    assert_eq!(check(&src).1.errors().count(), 1);
    // a call that cannot fail still needs an optional
    let src = bags("n := new_bag()?.count()").replace("u8 main", "Bag new_bag() { Bag(new [u32], none) }\nu8 main");
    err(&src, "`?.` can only follow an optional, found `Bag`");
}

/// `else` handles `none`: an error in front of it is offered `?.` where a chain follows the call, `catch` otherwise.
#[test]
fn an_else_after_a_call_that_can_fail() {
    let unhandled = "unhandled errors of `E`";
    fixed_to("x := bag().count() else 0", unhandled, "x := bag()?.count() else 0");
    fixed_to("x := bag()\n  .count() else 0", unhandled, "x := bag()\n  ?.count() else 0");
    fixed_to("x := bag()->into_items() else new [1]", unhandled, "x := bag()?->into_items() else new [1]");
    fixed_to("x := num() else 0", unhandled, "x := num() catch 0");
    fixed_to("x := (num())\n  else { 0 }", unhandled, "x := (num())\n  catch { 0 }");
    fixed_to("x := maybe() else return 1", unhandled, "x := maybe() catch none else return 1");
    err_labeled(&bags("x := num() else 0"), unhandled, &["this `else` handles `none`, not an error"]);
    // the fix comes first, nothing is said twice
    let shown = hints("x := bag().count() else 0", unhandled);
    assert!(shown[0].starts_with("write `?.`") && shown[1].starts_with("forward the errors with `!`"), "{shown:#?}");
    let shown = hints("x := bag()?.at(0) else 0", unhandled);
    assert!(shown[0].starts_with("handle the error between the call and the `else`"), "{shown:#?}");
    // calls that do not stand before the `else`
    let argument = "x := b?.at(num() as usize)!! else 0";
    for elsewhere in [argument, "x := bag().at(1)!! + num() else 0", "x := maybe()!! else { num() }"] {
        assert!(!hints(elsewhere, unhandled)[0].contains("else"), "{elsewhere}");
    }
}

/// `f()!.g() else x` and `f()!!.g() else x`: the errors never reach the `else`.
#[test]
fn an_else_after_errors_taken_by_an_operator() {
    let (forward, plain) = ("cannot forward errors of `E`", "the left operand of `else` must be an optional");
    fixed_to("x := bag()!.count() else 0", forward, "x := bag()?.count() else 0");
    fixed_to("x := bag()!.first() else 0", forward, "x := bag()?.first() else 0");
    fixed_to("x := num()! else 0", forward, "x := num() catch 0");
    fixed_to("x := maybe()! else return 1", forward, "x := maybe() catch none else return 1");
    fixed_to("x := bag()!!.count() else 0", plain, "x := bag()?.count() else 0");
    fixed_to("x := num()!! else 0", plain, "x := num() catch 0");
    err_labeled(&bags("x := bag()!!.count() else 0"), plain, &["`!!` panics on an error, so the `else` never sees it"]);
    // in a function that can fail, `!` is no error of its own
    let in_f = |body: &str| format!("{BAG}usize f() !E {{ {body} }}\nu8 main() {{ 0 }}");
    let src = in_f("bag()!.count() else 0");
    err_labeled(&src, plain, &["`!` gives an error to the caller, so the `else` never sees it"]);
    assert_eq!(fixed(&src, plain), in_f("bag()?.count() else 0"));
    ok(&in_f("(bag()!.first() else 0) as usize"));
    // no operator takes an error: the message is the one for any plain value
    assert_eq!(hints("x := 1 else 0", plain), ["remove `else ..`: the value is never `none`"]);
}
