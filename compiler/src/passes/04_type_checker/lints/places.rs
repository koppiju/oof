//! Places as the lints see them: whether a place can be changed where it is named ([`Access`]).

use super::Lints;
use crate::datastructures::ir::hir::{self, Coercion, ExprId, ExprKind, LocalId};
use crate::datastructures::types::ty::TyKind;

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
