//! The modes of in-place bindings (phase 0 of MIR construction, HIR → HIR, before lambda lifting).
//!
//! A pattern that matches a place behind a mutable link without `&` or `&mut` (`if some(x) = a.slot`) binds a part of a
//! move type in place. The type checker gives such a binding a `&mut` link, so that the arm may write it. Most arms only
//! read it, and an arm that holds an exclusive view for nothing excludes reads that disturb nobody. So a binding whose
//! target is only read in place ([`captures::targets_only_read`]) becomes a `&` link here, and the view of its arm a
//! shared one, as if the pattern matched `&a.slot`. The program means the same: a use that needs `&mut` keeps it.
//!
//! A pattern that matches an explicit `&mut a.slot` keeps its mode: the source asks for the exclusive view. So does a
//! binding of a value that stores mutable links: an exclusive view also keeps others from reading such a link and writing
//! its target meanwhile.
//!
//! The variable of a loop in a lambda that copies mutable links (`for p in hs`) becomes a shared link in the same way: the
//! lambda then only reads what the links reach, and captures `hs` by `&` link ([`captures`]).
//!
//! The binding of an inner pattern on a part of `x` decides how `x` is used, so inner patterns are decided first: the
//! pass repeats until no binding changes.

use std::collections::HashSet;

use super::TyCx;
use super::captures;
use super::lambdas::{body, body_mut};
use crate::datastructures::ir::hir::{
    BindingMode, Body, Cond, ElemAccess, ExprId, ExprKind, ForIter, LocalId, PatId, PatKind,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::Typed;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::Program;

/// Decides the modes of the in-place bindings of all bodies (see the module documentation).
pub(super) fn infer(program: &Program, typed: &mut Typed) {
    let mut defs: Vec<DefId> = typed.bodies.keys().chain(typed.statics.keys()).copied().collect();
    defs.sort();
    for def in defs {
        share_loop_variables(program, typed, def);
        let tests = pattern_tests(body(typed, def));
        while !tests.is_empty() {
            let read = only_read(program, typed, body(typed, def), &tests);
            if read.is_empty() {
                break;
            }
            for (binding, target) in read {
                let link = typed.types.link(false, target);
                share_binding(body_mut(typed, def), binding, link);
            }
        }
        for test in tests {
            share_scrutinee(typed, def, &test);
        }
    }
}

/// Makes the variables of the loops in the lambdas of `def` that copy mutable links shared links where they only read.
fn share_loop_variables(program: &Program, typed: &mut Typed, def: DefId) {
    let copied = copied_links(typed, body(typed, def));
    if copied.is_empty() {
        return;
    }
    let tcx = TyCx::new(program, typed);
    let read = captures::targets_only_read(&tcx, body(typed, def));
    let shared: Vec<(LocalId, TyId)> =
        copied.into_iter().filter(|(l, target)| read.contains(l) && !tcx.stores_mut_links(*target)).collect();
    for (variable, target) in shared {
        let link = typed.types.link(false, target);
        share_variable(body_mut(typed, def), variable, link);
    }
}

/// The variables of the loops in the lambdas of `body` that hold a copy of a mutable link, with the target of the link.
fn copied_links(typed: &Typed, body: &Body) -> Vec<(LocalId, TyId)> {
    let mut out = Vec::new();
    let mut seen = HashSet::new();
    let lambdas = body.exprs.iter().filter_map(|e| match e.kind {
        ExprKind::Lambda { body, .. } => Some(body),
        _ => None,
    });
    let mut rest: Vec<ExprId> = lambdas.collect();
    while let Some(e) = rest.pop() {
        if !seen.insert(e) {
            continue;
        }
        let kind = &body.expr(e).kind;
        if let ExprKind::For { binding, iter: ForIter::Elements { access: ElemAccess::Copy, .. }, .. } = kind
            && let TyKind::Link { mutable: true, target } = typed.types.kind(body.local(*binding).ty)
        {
            out.push((*binding, *target));
        }
        rest.extend(kind.children().0);
    }
    out
}

/// The patterns of a `match` or a pattern condition whose scrutinee is not written with `&mut`.
struct PatternTest {
    scrutinee: ExprId,
    pats: Vec<PatId>,
}

/// A binding of a pattern: the pattern and its variable.
#[derive(Clone, Copy)]
struct Binding {
    pat: PatId,
    local: LocalId,
}

/// The pattern tests of `body` with in-place bindings by `&mut` link that the source does not ask for.
fn pattern_tests(body: &Body) -> Vec<PatternTest> {
    let test = |kind: &ExprKind| match kind {
        ExprKind::Match { scrutinee, arms } => {
            Some(PatternTest { scrutinee: *scrutinee, pats: arms.iter().map(|a| a.pat).collect() })
        }
        ExprKind::If { cond: Cond::Pattern { pat, expr }, .. } | ExprKind::While { cond: Cond::Pattern { pat, expr }, .. } => {
            Some(PatternTest { scrutinee: *expr, pats: vec![*pat] })
        }
        _ => None,
    };
    let tests = body.exprs.iter().filter_map(|e| test(&e.kind));
    tests.filter(|t| !written_mutable(body, t.scrutinee) && !exclusive_bindings(body, &t.pats).is_empty()).collect()
}

/// Whether the scrutinee `s` is written `&mut x` (also dereferenced by the type checker, for an optional), other than a
/// link the type checker inserted, which has the origin of its place.
fn written_mutable(body: &Body, s: ExprId) -> bool {
    match body.expr(s).kind {
        ExprKind::Link { mutable: true, place } => body.expr(s).origin != body.expr(place).origin,
        ExprKind::Deref(link) => written_mutable(body, link),
        _ => false,
    }
}

/// The in-place bindings by `&mut` link of the patterns `pats`.
fn exclusive_bindings(body: &Body, pats: &[PatId]) -> Vec<Binding> {
    let mut out = Vec::new();
    let mut rest = pats.to_vec();
    while let Some(pat) = rest.pop() {
        let mut kind = body.pat(pat).kind.clone();
        if let PatKind::Binding { local, mode: BindingMode::Link { mutable: true, in_place: true } } = kind {
            out.push(Binding { pat, local });
        }
        kind.visit_ids_mut(&mut |sub| rest.push(*sub));
    }
    out
}

/// The exclusive bindings of `tests` that are only read, with the types of the parts they bind.
fn only_read(program: &Program, typed: &Typed, body: &Body, tests: &[PatternTest]) -> Vec<(Binding, TyId)> {
    let bindings: Vec<Binding> = tests.iter().flat_map(|t| exclusive_bindings(body, &t.pats)).collect();
    if bindings.is_empty() {
        return Vec::new();
    }
    let tcx = TyCx::new(program, typed);
    let read = captures::targets_only_read(&tcx, body);
    let target = |b: &Binding| match tcx.kind(body.local(b.local).ty) {
        TyKind::Link { target, .. } => *target,
        _ => unreachable!("an in-place binding is a link"),
    };
    let shared = bindings.into_iter().filter(|b| read.contains(&b.local)).map(|b| (b, target(&b)));
    shared.filter(|(_, target)| !tcx.stores_mut_links(*target)).collect()
}

/// Makes the variable of `binding` a shared link, of type `link`.
fn share_binding(body: &mut Body, binding: Binding, link: TyId) {
    let mode = BindingMode::Link { mutable: false, in_place: true };
    body.pats[binding.pat.0 as usize].kind = PatKind::Binding { local: binding.local, mode };
    share_variable(body, binding.local, link);
}

/// Gives the variable `local` the type `link`.
fn share_variable(body: &mut Body, local: LocalId, link: TyId) {
    body.locals[local.0 as usize].ty = link;
    let uses = body.exprs.iter_mut().filter(|e| matches!(e.kind, ExprKind::Local(l) if l == local));
    uses.for_each(|e| e.ty = link);
}

/// Makes the link the type checker inserted for the scrutinee of `test` a shared one if no binding writes through it.
fn share_scrutinee(typed: &mut Typed, def: DefId, test: &PatternTest) {
    let ExprKind::Deref(link) = body(typed, def).expr(test.scrutinee).kind else { return };
    let ExprKind::Link { mutable: true, place } = body(typed, def).expr(link).kind else { return };
    if !exclusive_bindings(body(typed, def), &test.pats).is_empty() {
        return;
    }
    let ty = typed.types.link(false, body(typed, def).expr(place).ty);
    let expr = &mut body_mut(typed, def).exprs[link.0 as usize];
    (expr.kind, expr.ty) = (ExprKind::Link { mutable: false, place }, ty);
}
