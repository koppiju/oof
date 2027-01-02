//! Places as the lints see them: the way to a place from a variable ([`Path`]), and whether it can be changed
//! ([`Access`]).

use super::Lints;
use crate::datastructures::ir::hir::{self, Coercion, ExprId, ExprKind, LocalId, LocalKind};
use crate::datastructures::types::ty::TyKind;

/// A place as the way to it from a variable.
pub(super) struct Path {
    pub root: LocalId,
    pub steps: Vec<Step>,
}

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Step {
    Field(u32),
    /// an element, or the payload of an optional
    Inside,
    Deref,
}

impl Path {
    /// The way to the place `e`; `None` if it does not start at a variable (it is a global, or the result of a call).
    pub fn of(body: &hir::Body, mut e: ExprId) -> Option<Path> {
        let mut steps = Vec::new();
        let root = loop {
            let (base, step) = match &body.expr(e).kind {
                ExprKind::Local(l) => break *l,
                ExprKind::Field { base, index, .. } => (*base, Some(Step::Field(*index))),
                ExprKind::Index { base, .. } | ExprKind::Unwrap(base) => (*base, Some(Step::Inside)),
                ExprKind::Deref(base) => (*base, Some(Step::Deref)),
                ExprKind::Coerce { kind: Coercion::Reinterpret, expr } => (*expr, None),
                _ => return None,
            };
            steps.extend(step);
            e = base;
        };
        steps.reverse();
        Some(Path { root, steps })
    }

    /// Whether a write to the place `self` may change the value at `read`.
    pub fn may_change(&self, read: &Path, body: &hir::Body) -> bool {
        if self.root == read.root {
            return self.steps.iter().zip(&read.steps).all(|(a, b)| a == b);
        }
        let is_param = |l: LocalId| matches!(body.local(l).kind, LocalKind::Param | LocalKind::This);
        // a write to a variable reaches the place only through a link to the variable, which a parameter cannot be
        self.steps.contains(&Step::Deref) || read.steps.contains(&Step::Deref) && !is_param(read.root)
    }
}

/// Whether a place can be changed where it is named.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Access {
    Mutable,
    /// if this variable were declared `mut`
    Variable(LocalId),
    /// not at all: it is reached through a `&` link, or is no place of a variable
    ReadOnly,
}

impl Lints<'_> {
    pub(super) fn access(&self, body: &hir::Body, place: ExprId) -> Access {
        let read_only = |e: ExprId| self.access(body, e) == Access::ReadOnly;
        let kind = |e: ExprId| self.typed.types.kind(body.expr(e).ty);
        let through = |link: bool, e: ExprId| if link && !read_only(e) { Access::Mutable } else { Access::ReadOnly };
        match &body.expr(place).kind {
            ExprKind::Local(l) if body.local(*l).mutable => Access::Mutable,
            ExprKind::Local(l) => Access::Variable(*l),
            ExprKind::Static(def) if self.typed.mut_statics.contains(def) => Access::Mutable,
            ExprKind::Field { base, .. } | ExprKind::Unwrap(base) => self.access(body, *base),
            ExprKind::Coerce { kind: Coercion::Reinterpret, expr } => self.access(body, *expr),
            ExprKind::Index { base, .. } => match kind(*base) {
                TyKind::Slice { mutable, .. } => through(*mutable, *base),
                _ => self.access(body, *base),
            },
            ExprKind::Deref(base) => match kind(*base) {
                TyKind::Link { mutable, .. } => through(*mutable, *base),
                TyKind::Owner { mutable: true, .. } => self.access(body, *base),
                _ => Access::ReadOnly,
            },
            _ => Access::ReadOnly,
        }
    }
}

/// Whether `e` is a variable, a part of one, or what a link in one leads to.
pub(super) fn is_place(body: &hir::Body, e: ExprId) -> bool {
    match &body.expr(e).kind {
        ExprKind::Local(_) | ExprKind::Static(_) => true,
        ExprKind::Field { base, .. } | ExprKind::Index { base, .. } | ExprKind::Unwrap(base) | ExprKind::Deref(base) => {
            is_place(body, *base)
        }
        _ => false,
    }
}

/// The place `e` and the places its indices read; `None` if it is no place of a variable, or an index is more than places,
/// literals and arithmetic.
pub(super) fn places_read(body: &hir::Body, e: ExprId) -> Option<Vec<Path>> {
    let mut places = vec![Path::of(body, e)?];
    let mut way = e;
    while let Some(base) = match &body.expr(way).kind {
        ExprKind::Index { base, index } => {
            places.extend(places_in_index(body, *index)?);
            Some(*base)
        }
        ExprKind::Field { base, .. } | ExprKind::Unwrap(base) | ExprKind::Deref(base) => Some(*base),
        ExprKind::Coerce { kind: Coercion::Reinterpret, expr } => Some(*expr),
        _ => None,
    } {
        way = base;
    }
    Some(places)
}

/// The places read by the index `e`, see [`places_read`].
fn places_in_index(body: &hir::Body, e: ExprId) -> Option<Vec<Path>> {
    match &body.expr(e).kind {
        ExprKind::Lit(_) => Some(Vec::new()),
        ExprKind::Cast(e) | ExprKind::Coerce { expr: e, .. } => places_in_index(body, *e),
        ExprKind::Binary { lhs, rhs, .. } => {
            let mut places = places_in_index(body, *lhs)?;
            places.extend(places_in_index(body, *rhs)?);
            Some(places)
        }
        _ => places_read(body, e),
    }
}

/// `e` and all expressions in it, the guards of its arms included.
pub(super) fn subtree(body: &hir::Body, e: ExprId) -> Vec<ExprId> {
    let mut found = vec![e];
    let mut next = 0;
    while let Some(e) = found.get(next).copied() {
        found.extend(body.expr(e).kind.children().0);
        next += 1;
    }
    found
}
