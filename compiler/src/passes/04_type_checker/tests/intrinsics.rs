//! `@intrinsic("..")` declarations in `cix` modules and their calls (`docs/language-reference/src/stdlib/cix.md`).

use super::*;
use crate::passes::resolver::{Library, load_source_with};

/// The errors of the program `src` with the library module `cix.test` replaced by `module`.
fn errors_with_cix_module(module: &str, src: &str) -> Vec<String> {
    let mut diags = Diags::default();
    let library = Library::embedded().with_module("cix.test", module);
    let program = load_source_with(src, &library, &mut diags);
    check_program(&program, &mut diags);
    diags.errors().map(|d| format!("{} [{}]", d.msg, d.notes.join("; "))).collect()
}

#[track_caller]
fn cix_err(module: &str, needle: &str) {
    let errors = errors_with_cix_module(module, "use cix.test\nu8 main() { 0 }");
    assert!(errors.iter().any(|e| e.contains(needle)), "expected {needle:?}, got {errors:#?}");
}

#[test]
fn intrinsics_are_declared_in_cix_only() {
    let errors = errors_with_cix_module(
        "use cix.num::{int}\n@intrinsic(\"llvm.ctpop\") pub T pc[T: int](T x)",
        "use cix.test\nu8 main() { 0 }",
    );
    assert!(errors.is_empty(), "{errors:#?}");
    err(
        "use cix.num::{int}\n@intrinsic(\"llvm.ctpop\") T pc[T: int](T x)\nu8 main() { 0 }",
        "`@intrinsic` is only allowed in modules of `cix`",
    );
}

#[test]
fn declarations_follow_the_table() {
    cix_err("@intrinsic(\"llvm.ctpopp\") pub u8 pc(u8 x)", "hint: did you mean `llvm.ctpop`?");
    cix_err("@intrinsic(llvm) pub u8 pc(u8 x)", "takes the name of the intrinsic as a string");
    cix_err("@intrinsic(\"llvm.ctpop\") pub u8 pc(u8 x, u8 y)", "`llvm.ctpop` takes 1 parameter, but `pc` declares 2");
    cix_err("@intrinsic(\"llvm.ctpop\") pub u8 pc(u8 x) { x }", "the intrinsic `pc` cannot have a body");
    cix_err(
        "@intrinsic(\"llvm.ctpop\") pub T pc[T](T x)",
        "the type parameter `T` of an intrinsic needs a numeric bound",
    );
}

#[test]
fn atomic_orderings_are_constants_allowed_for_the_operation() {
    let prog = |body: &str| {
        format!(
            "use cix.atomic::{{Ordering}}\nuse cix.atomic\nu8 main() {{ mut u32 c = 0\n p := &mut c as #mut u32\n {body}\n 0 }}"
        )
    };
    let errors = |body: &str| errors_with_cix_module("", &prog(body));
    assert!(errors("unsafe atomic::store(p, 1, Ordering::Release)").is_empty());
    let e = errors("o := Ordering::SeqCst\n unsafe atomic::store(p, 1, o)");
    assert!(e.iter().any(|m| m.contains("the memory ordering of an atomic operation must be a constant")), "{e:#?}");
    let e = errors("discard unsafe atomic::load(p as #u32, Ordering::Release)");
    assert!(e.iter().any(|m| m.contains("an atomic load cannot have the ordering `Release`")), "{e:#?}");
    let e = errors("discard unsafe atomic::compare_exchange(p, 0, 1, Ordering::Relaxed, Ordering::SeqCst)");
    assert!(e.iter().any(|m| m.contains("stronger than the success ordering")), "{e:#?}");
}

#[test]
fn an_intrinsic_is_not_a_function_value() {
    let errors = errors_with_cix_module("", "use cix.bits\nu8 main() { f := bits::popcount[u8]\n 0 }");
    assert!(
        errors.iter().any(|e| e.contains("the intrinsic `popcount` cannot be used as a function value")),
        "{errors:#?}"
    );
}

#[test]
fn intrinsics_are_ordinary_calls_to_the_type_checker() {
    ok("use cix.bits\nu8 main() { u8 n = bits::popcount(7u8)\n n }");
    err("use cix.bits\nu8 main() { discard bits::popcount(1.5)\n 0 }", "the trait bound `f64: int` is not satisfied");
    err("use cix.arith\nu8 main() { discard arith::div_unchecked(1, 2)\n 0 }", "unsafe");
}
