//! Tests of the type checker: small programs that must check, and programs with the expected diagnostics.
//! The shared helpers are here, the tests are in `tests/`, by topic.

mod affinity;
mod aliases;
mod assume;
mod blocks;
mod calls;
mod capabilities;
mod claims;
mod collect;
mod collections;
mod conditions;
mod constant_patterns;
mod concurrency;
mod const_generics;
mod control_flow;
mod copying;
mod default_values;
mod empty_list;
mod enum_sets;
mod enums;
mod exts;
mod foreign_links;
mod failing_chains;
mod field_conds;
mod error_unions;
mod errors;
mod generators;
mod generic_traits;
mod helper_attrs;
mod generics;
mod growable;
mod inferred_errors;
mod instances;
mod implicit_inits;
mod exports;
mod intrinsics;
mod items;
mod lambdas;
mod lints;
mod measures;
mod literals_operators;
mod memory;
mod numeric;
mod owners;
mod programs;
mod range_values;
mod results;
mod symbols;
mod templates;
mod trait_bounds;
mod traits;
mod tuples;
mod union_enums;
mod user_index;
mod visibility;
mod whole_slices;

use std::collections::HashSet;

use super::check_program;
use crate::datastructures::ir::hir::{
    BindingMode, Body, Coercion, ElemAccess, ExprKind, ForIter, Intrinsic, Lit, PatKind,
};
use crate::datastructures::types::consts::ArrayLen;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::Typed;
use crate::datastructures::types::ty::{FloatTy, TyId, TyKind};
use crate::passes::resolver::load_source;
use crate::utils::test_sources::with_thread_import;
use crate::utils::diag::{Diag, Diags, Severity};

/// A struct declaration used by several tests.
const POINT: &str = "@copy struct Point(i32 x, i32 y)\n";

fn check(src: &str) -> (Typed, Diags) {
    let mut diags = Diags::default();
    let program = load_source(&with_thread_import(src), &mut diags);
    let typed = check_program(&program, &mut diags);
    (typed, diags)
}

#[track_caller]
fn ok(src: &str) -> Typed {
    let (typed, diags) = check(src);
    let errors: Vec<&String> = diags.errors().map(|d| &d.msg).collect();
    assert!(errors.is_empty(), "unexpected errors: {:#?}\nin:\n{}", errors, src);
    typed
}

/// Checks a program of the root module `main` and the module `name` next to it.
fn check_with_module(main: &str, (name, source): (&str, &str)) -> Diags {
    let mut diags = Diags::default();
    let mut sources = crate::passes::resolver::Overlay::default();
    let root = std::path::PathBuf::from("/virtual/main.oof");
    sources.set(root.clone(), main.to_string());
    sources.set(root.with_file_name(format!("{name}.oof")), source.to_string());
    let program = crate::passes::resolver::load_program_from(&root, &sources, &mut diags);
    check_program(&program, &mut diags);
    diags
}

/// Like [`ok`], with the definitions of the checked source itself (not of the library modules every program
/// loads), for the tests that look at all items of a kind.
#[track_caller]
fn ok_own(src: &str) -> (Typed, HashSet<DefId>) {
    let mut diags = Diags::default();
    let program = load_source(src, &mut diags);
    let typed = check_program(&program, &mut diags);
    let errors: Vec<&String> = diags.errors().map(|d| &d.msg).collect();
    assert!(errors.is_empty(), "unexpected errors: {:#?}\nin:\n{}", errors, src);
    let own = program.defs.iter().filter(|(_, d)| d.module == program.root).map(|(id, _)| id).collect();
    (typed, own)
}

/// Wraps statements into `u8 main() { .. 0 }`.
#[track_caller]
fn ok_main(stmts: &str) -> Typed {
    ok(&format!("u8 main() {{\n{}\n0\n}}\n", stmts))
}

#[track_caller]
fn err(src: &str, needle: &str) {
    let (_, diags) = check(src);
    // the message and the notes of each error
    let errors: Vec<String> = diags.errors().map(|d| format!("{} [{}]", d.msg, d.notes.join("; "))).collect();
    assert!(
        errors.iter().any(|m| m.contains(needle)),
        "expected an error containing {:?}, got {:#?}\nin:\n{}",
        needle,
        errors,
        src
    );
}

/// The source `src` after the first fix of the error whose message contains `needle`.
#[track_caller]
fn fixed(src: &str, needle: &str) -> String {
    let (_, diags) = check(src);
    let found = diags.errors().find(|d| d.msg.contains(needle));
    found.unwrap_or_else(|| panic!("no error containing {needle:?} in:\n{src}")).fixed(src)
}

/// Expects an error containing `needle` (in its message or notes) with a label containing each of `labels`.
#[track_caller]
fn err_labeled(src: &str, needle: &str, labels: &[&str]) {
    let (_, diags) = check(src);
    let found = diags.errors().find(|d| format!("{} [{}]", d.msg, d.notes.join("; ")).contains(needle));
    let Some(d) = found else {
        let errors: Vec<&String> = diags.errors().map(|d| &d.msg).collect();
        panic!("expected an error containing {:?}, got {:#?}\nin:\n{}", needle, errors, src);
    };
    for l in labels {
        assert!(d.labels.iter().any(|x| x.msg.contains(l)), "expected a label {:?} in {:#?}", l, d);
    }
}

/// The first error whose message contains `needle`.
#[track_caller]
fn error_with(src: &str, needle: &str) -> Diag {
    let (_, diags) = check(src);
    let found = diags.errors().find(|d| d.msg.contains(needle)).cloned();
    found.unwrap_or_else(|| {
        let errors: Vec<&String> = diags.errors().map(|d| &d.msg).collect();
        panic!("expected an error containing {needle:?}, got {errors:#?}\nin:\n{src}")
    })
}

/// Expects a warning containing `needle` (in its message or notes) and no errors.
#[track_caller]
fn warn(src: &str, needle: &str) {
    let (_, diags) = check(src);
    let errors: Vec<&String> = diags.errors().map(|d| &d.msg).collect();
    assert!(errors.is_empty(), "unexpected errors: {:#?}\nin:\n{}", errors, src);
    let warnings: Vec<String> = diags
        .list
        .iter()
        .filter(|d| d.severity == Severity::Warning)
        .map(|d| format!("{} [{}]", d.msg, d.notes.join("; ")))
        .collect();
    assert!(warnings.iter().any(|m| m.contains(needle)), "expected a warning containing {:?}, got {:#?}", needle, warnings);
}

#[track_caller]
fn err_main(stmts: &str, needle: &str) {
    err(&format!("u8 main() {{\n{}\n0\n}}\n", stmts), needle)
}

fn main_body(t: &Typed) -> &Body {
    &t.bodies[&t.main.expect("no main")]
}

fn local_ty(t: &Typed, name: &str) -> String {
    let b = main_body(t);
    let l = b.locals.iter().find(|l| l.name == name).unwrap_or_else(|| panic!("no local {}", name));
    ty_name(t, l.ty)
}

/// A type in display form; structs and enums are shown as `struct` and `enum`.
fn ty_name(t: &Typed, ty: TyId) -> String {
    match t.types.kind(ty) {
        TyKind::Int(it) => it.name().to_string(),
        TyKind::Float(FloatTy::F32) => "f32".into(),
        TyKind::Float(FloatTy::F64) => "f64".into(),
        TyKind::Unit => "u0".into(),
        TyKind::Bool => "u1".into(),
        TyKind::Char => "char".into(),
        TyKind::Optional(i) => format!("?{}", ty_name(t, *i)),
        TyKind::Owner { mutable, target } => format!("*{}{}", if *mutable { "mut " } else { "" }, ty_name(t, *target)),
        TyKind::Buffer(i) => format!("[{}]", ty_name(t, *i)),
        TyKind::Link { mutable, target } => format!("&{}{}", if *mutable { "mut " } else { "" }, ty_name(t, *target)),
        TyKind::Slice { mutable, elem } => format!("[]{}{}", if *mutable { "mut " } else { "" }, ty_name(t, *elem)),
        TyKind::Array { elem, len: ArrayLen::Known(len) } => format!("[{}; {}]", ty_name(t, *elem), len),
        TyKind::Array { elem, len: ArrayLen::Generic(len) } => format!("[{}; {}]", ty_name(t, *elem), ty_name(t, *len)),
        TyKind::ConstValue(v) => v.render(),
        TyKind::Tuple(tuple) => {
            let name = |index| tuple.names().get(index).map_or(String::new(), |name| format!(" {name}"));
            let elems = tuple.iter().enumerate().map(|(i, e)| ty_name(t, *e) + &name(i));
            format!("({})", elems.collect::<Vec<_>>().join(", "))
        }
        TyKind::Future(i) => format!("Future[{}]", ty_name(t, *i)),
        TyKind::Sync { writable, inner } => format!("{}sync {}", if *writable { "mut " } else { "" }, ty_name(t, *inner)),
        TyKind::Struct { .. } => "struct".into(),
        TyKind::Enum { .. } => "enum".into(),
        TyKind::Fn(f) => {
            let params: Vec<String> = f.params.iter().map(|p| ty_name(t, *p)).collect();
            format!("fn {} ({})", ty_name(t, f.ret), params.join(", "))
        }
        k => format!("{:?}", k),
    }
}

fn has_coercion(t: &Typed, kind: Coercion) -> bool {
    t.bodies.values().any(|b| b.exprs.iter().any(|e| matches!(e.kind, ExprKind::Coerce { kind: k, .. } if k == kind)))
}
