//! `@export("oofrt_..")` on functions of the runtime written in oof (D-2026-12-22j, `exports.rs`).

use super::*;
use crate::passes::resolver::{Library, load_source_with};

/// The errors of a program using the library module `rt.test`, whose source is `module`.
fn errors_with_rt_module(module: &str) -> Vec<String> {
    let mut diags = Diags::default();
    let library = Library::embedded().with_module("rt.test", module);
    let program = load_source_with("use rt.test\nu8 main() { 0 }", &library, &mut diags);
    check_program(&program, &mut diags);
    diags.errors().map(|d| format!("{} [{}; {}]", d.msg, d.notes.join("; "), d.hints().join("; "))).collect()
}

#[track_caller]
fn rt_err(module: &str, needle: &str) {
    let errors = errors_with_rt_module(module);
    assert!(errors.iter().any(|e| e.contains(needle)), "expected {needle:?}, got {errors:#?}");
}

#[test]
fn runtime_functions_are_exported_with_a_c_signature() {
    let ok = "@export(\"oofrt_test_add\") pub i64 add(i64 a, i64 b) { a +% b }\n\
              @export(\"oofrt_test_first\") pub u8 first(#u8 p) { unsafe *p }";
    let errors = errors_with_rt_module(ok);
    assert!(errors.is_empty(), "{errors:#?}");
    rt_err("@export(oofrt_x) pub u0 f() {}", "`@export` takes the symbol as a string");
    rt_err("@export(\"strlen\") pub u0 f() {}", "`strlen` is not a symbol of the runtime [");
    rt_err("@export(\"oofrt_a-b\") pub u0 f() {}", "`oofrt_a-b` is not a symbol of the runtime");
    rt_err("@export(\"oofrt_s\") pub u0 f([]u8 s) {}", "type `[]u8` is not FFI-safe");
    rt_err("@export(\"oofrt_g\") pub T g[T](T x) { x }", "an exported function has a C signature");
    rt_err("pub enum E(A)\n@export(\"oofrt_e\") pub u0 e() !E {}", "an exported function has a C signature");
    rt_err(
        "@export(\"oofrt_twice\") pub u0 a() {}\n@export(\"oofrt_twice\") pub u0 b() {}",
        "the symbol `oofrt_twice` is exported twice",
    );
}

#[test]
fn only_the_runtime_exports_functions() {
    err("@export(\"oofrt_mine\") u0 mine() {}\nu8 main() { 0 }", "`@export` is only allowed in modules of `rt`");
}
