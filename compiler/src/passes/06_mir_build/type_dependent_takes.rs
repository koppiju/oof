//! The warning for a move out of an optional in generic code that empties the place for some type arguments only
//! (book: `ownership/copy-move.md`, "Type parameters"): `x := this.slot` with `?Box[T] slot` takes the value of a move
//! type and leaves `none`, but copies the value of a copy type, which stays in the slot.
//!
//! It runs on the check instances (`generic_check`), lowered with type parameters as move types, where each such move is
//! a [`StatementKind::SetNone`]. Only places behind a link count, which the caller sees afterwards. There is no warning if
//! the body assigns to the place, since it does not rely on what the move leaves then.

use std::collections::HashSet;

use super::ty_cx::TyCx;
use crate::datastructures::ir::hir::{self, Cond, ExprKind};
use crate::datastructures::ir::mir::{Body, Local, Place, Projection, StatementKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::copying::Copying;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::generics::{GenericItems, GenericParam};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::type_checker::{Lint, allowed_at};
use crate::utils::diag::Diag;

/// The warnings for the lowered check instance `body` of `def`; `generic` holds the bounds of its type parameters.
pub(super) fn type_dependent_takes(tcx: &TyCx, generic: &GenericItems, def: DefId, body: &Body) -> Vec<Diag> {
    let module = tcx.def_module(def);
    let item = tcx.typed.generic_of.get(&def).copied().unwrap_or(def);
    let Some(generics) = generic.generics.get(&item) else { return Vec::new() };
    let statements = || body.blocks.iter().flat_map(|b| &b.statements);
    let assigned: Vec<Place> = statements()
        .filter_map(|s| match &s.kind {
            StatementKind::Assign(dest, _) => Some(comparable(tcx, body, dest)),
            _ => None,
        })
        .collect();
    let mut reported = HashSet::new();
    let mut found = Vec::new();
    for s in statements() {
        let StatementKind::SetNone(place) = &s.kind else { continue };
        let Some(ty) = tcx.place_ty_id(&body.locals, place) else { continue };
        let known = comparable(tcx, body, place);
        if tcx.last_link(&body.locals, place).is_none()
            || !tcx.typed.is_copy_assuming(ty, true)
            || assigned.iter().any(|a| is_written_by(tcx, body, &known, a))
        {
            continue;
        }
        let mut open = Vec::new();
        params_deciding(tcx, ty, &mut open);
        let open = open.iter().filter_map(|i| generics.params.get(*i as usize)).find(|p| !is_bound_to_copy(generic, p));
        let Some(param) = open else { continue };
        let at = s.origin.span;
        let desc = tcx.place_desc(&body.locals, place);
        let span = tcx.typed.body(def).map_or(at, |hir| written_place(tcx, module, hir, at, &desc));
        if !reported.insert(span) || allowed_at(tcx.program, module, span, Lint::TypeDependentMove) {
            continue;
        }
        let name = &param.name;
        let text = tcx.program.module(module).source.get(span.lo..span.hi).unwrap_or_default();
        let d = Diag::warning(module, span, format!("whether this empties `{text}` depends on the type argument for `{name}`"))
            .local_label(span, format!("the value is moved or copied, depending on `{name}`"))
            .note("moving the value of an optional out of its place leaves `none` there, but copying it leaves the value")
            .hint(format!("write `replace(&mut {text}, none)` to empty the place for every type argument"))
            .hint("link to the value (`&`) to leave it there for every type argument")
            .note(Lint::TypeDependentMove.allow_note());
        found.push(d);
    }
    found
}

/// The place `desc` that is emptied at `at`, as written: the expression at `at`, or the place matched by the pattern around it.
fn written_place(tcx: &TyCx, module: ModuleId, body: &hir::Body, at: Span, desc: &str) -> Span {
    let inside = |outer: Span| outer.lo <= at.lo && at.hi <= outer.hi;
    let matched = body.exprs.iter().filter(|e| inside(e.span)).filter_map(|e| match &e.kind {
        ExprKind::If { cond: Cond::Pattern { expr, .. }, .. }
        | ExprKind::While { cond: Cond::Pattern { expr, .. }, .. }
        | ExprKind::Match { scrutinee: expr, .. } => Some(body.expr(*expr).span),
        _ => None,
    });
    let source = &tcx.program.module(module).source;
    let is_place = |span: &Span| source.get(span.lo..span.hi).is_some_and(|text| without_indices(text) == without_indices(desc));
    std::iter::once(at).chain(matched).find(is_place).unwrap_or(at)
}

/// The place `place` without what its brackets contain: descriptions of places leave out the indices.
fn without_indices(place: &str) -> String {
    let mut depth = 0u32;
    let outside = place.chars().filter(|c| {
        if *c == ']' {
            depth = depth.saturating_sub(1);
        }
        let kept = depth == 0;
        depth += u32::from(*c == '[');
        kept
    });
    outside.collect()
}

/// `place` with all dereferences written out, and without telling indices apart: each use of `a[i]` has a temporary of its
/// own for `i`.
fn comparable(tcx: &TyCx, body: &Body, place: &Place) -> Place {
    let mut place = tcx.explicit_derefs(&body.locals, place);
    for step in &mut place.projection {
        if let Projection::Index(index) = step {
            *index = Local(0);
        }
    }
    place
}

/// Whether an assignment to `dest` writes `place`, not only a variable that holds a link on the way to it (`s = &mut a[i]`
/// before a use of `s.v`).
fn is_written_by(tcx: &TyCx, body: &Body, place: &Place, dest: &Place) -> bool {
    let is_link = |len: usize| {
        let holder = Place { projection: place.projection[..len].to_vec(), ..place.clone() };
        let ty = tcx.place_ty_id(&body.locals, &holder);
        ty.is_some_and(|t| matches!(tcx.kind(t), TyKind::Link { .. } | TyKind::Slice { .. } | TyKind::Raw { .. }))
    };
    let from = dest.projection.len();
    place.starts_with(dest) && !(from..place.projection.len()).any(|i| place.projection[i] == Projection::Deref && is_link(i))
}

/// Collects the indices of the type parameters that decide whether `ty` is a copy type.
fn params_deciding(tcx: &TyCx, ty: TyId, out: &mut Vec<u32>) {
    let copying = match tcx.kind(ty) {
        TyKind::Param { index, .. } => return out.push(*index),
        TyKind::Struct { .. } | TyKind::Enum { .. } => tcx.typed.copying(ty),
        kind => {
            return kind.components().into_iter().for_each(|t| params_deciding(tcx, t, out));
        }
    };
    // (a type that is declared `@copy` is copied for all type arguments)
    if let Some(Copying::Where(types) | Copying::Parts(types)) = copying {
        types.iter().for_each(|t| params_deciding(tcx, *t, out));
    }
}

/// Whether the bounds of `param` allow copy types only.
fn is_bound_to_copy(generic: &GenericItems, param: &GenericParam) -> bool {
    generic.lang.copy.is_some_and(|c| param.bounds.contains(&c)) || generic.lang.num.strongest(&param.bounds).is_some()
}
