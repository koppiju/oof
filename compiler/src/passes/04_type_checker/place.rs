//! Places and their mutability (see `docs/language-reference/src/expr/index.md#places-and-values`).

use super::Checker;
use crate::datastructures::ir::ast::DeclModifier;
use crate::datastructures::ir::hir::{ExprId, ExprKind, LocalKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyKind;
use crate::utils::diag::Label;

/// Mutability of a place expression.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum PlaceMut {
    Mutable,
    /// immutable, with the reason (completing "cannot assign to this place: ...")
    Immutable(String),
}

impl<'p> Checker<'p> {
    /// Reports `what` ("cannot assign to this place", ...) with the reason if the place `e` is immutable.
    pub(super) fn require_mutable_place(&mut self, e: ExprId, span: Span, what: &str) {
        if let Some(PlaceMut::Immutable(why)) = self.place_mut(e) {
            self.report_immutable(e, span, format!("{}: {}", what, why));
        }
    }

    /// Reports the error `msg` at `span` for a change of the immutable place `e`, naming what makes it immutable
    /// and how to make it mutable.
    pub(super) fn report_immutable(&mut self, e: ExprId, span: Span, msg: String) {
        let (label, hint) = self.immutability_source(e);
        let d = self.err(span, msg).with_label_opt(label).hint(hint);
        self.emit(d);
    }

    /// What makes the place `e` immutable (a label at it, if it has a location) and how to make it mutable.
    fn immutability_source(&mut self, e: ExprId) -> (Option<Label>, String) {
        match self.ex(e).kind.clone() {
            ExprKind::Local(l) => {
                let decl = self.b.local(l);
                let (name, span, kind) = (decl.name.clone(), decl.span, decl.kind);
                if kind == LocalKind::This {
                    return (None, "change the object through `this.field`, or call a `mut.` method".into());
                }
                let label = self.here(span, format!("`{name}` is declared here without `mut`"));
                (Some(label), format!("declare the variable `mut`: `mut {name}`"))
            }
            ExprKind::Static(d) => {
                let name = self.program.def(d).name.clone();
                let label = self.def_label(d, format!("`{name}` is declared here without `mut`"));
                (Some(label), format!("declare the global variable `mut`: `mut .. {name} = ..`"))
            }
            ExprKind::Deref(inner) => {
                let ity = self.ety(inner);
                match self.kind_of(ity) {
                    TyKind::Owner { .. } => self.immutability_source(inner),
                    _ => {
                        let ts = self.ty_str(ity);
                        let label = self.here(self.ex(inner).span, format!("this has the immutable type `{ts}`"));
                        (Some(label), "change the place through a mutable link (`&mut`)".into())
                    }
                }
            }
            ExprKind::Field { base, .. } | ExprKind::Unwrap(base) => self.immutability_source(base),
            ExprKind::Index { base, .. } => {
                let bty = self.ety(base);
                match self.kind_of(bty) {
                    TyKind::Slice { .. } => {
                        let ts = self.ty_str(bty);
                        let label = self.here(self.ex(base).span, format!("this has the immutable type `{ts}`"));
                        (Some(label), "change the elements through a mutable slice (`[]mut T`)".into())
                    }
                    _ => self.immutability_source(base),
                }
            }
            _ => (None, "change a mutable place instead".into()),
        }
    }

    /// The mutability of `e` if it is a place expression, `None` for value expressions.
    pub(super) fn place_mut(&mut self, e: ExprId) -> Option<PlaceMut> {
        match self.ex(e).kind.clone() {
            ExprKind::Local(l) => {
                let decl = self.b.local(l);
                Some(if decl.mutable {
                    PlaceMut::Mutable
                } else if decl.kind == LocalKind::This {
                    PlaceMut::Immutable("`this` cannot be reassigned".into())
                } else {
                    PlaceMut::Immutable(format!("`{}` is not declared `mut`", decl.name))
                })
            }
            ExprKind::Static(d) => {
                let is_mut = self.static_items.get(&d).is_some_and(|(_, _, s)| s.modifier != DeclModifier::None);
                Some(if is_mut {
                    PlaceMut::Mutable
                } else {
                    PlaceMut::Immutable(format!("the global variable `{}` is not mutable", self.program.def(d).name))
                })
            }
            ExprKind::Deref(inner) => {
                let ity = self.ety(inner);
                Some(match self.kind_of(ity) {
                    TyKind::Owner { .. } => match self.place_mut(inner) {
                        Some(PlaceMut::Immutable(why)) => {
                            PlaceMut::Immutable(format!("it is the target of an owner in an immutable place ({})", why))
                        }
                        _ => PlaceMut::Mutable,
                    },
                    TyKind::Link { mutable: true, .. } | TyKind::Raw { mutable: true, .. } => PlaceMut::Mutable,
                    TyKind::Link { mutable: false, .. } => {
                        let t = self.ty_str(ity);
                        PlaceMut::Immutable(format!("it is reached through the immutable link `{}`", t))
                    }
                    TyKind::Raw { mutable: false, .. } => {
                        let t = self.ty_str(ity);
                        PlaceMut::Immutable(format!("it is reached through the immutable raw pointer `{}`", t))
                    }
                    _ => PlaceMut::Mutable,
                })
            }
            ExprKind::Field { base, .. } | ExprKind::Unwrap(base) => self.place_mut(base),
            ExprKind::Index { base, .. } => {
                let bty = self.ety(base);
                match self.kind_of(bty) {
                    TyKind::Slice { mutable: true, .. } => Some(PlaceMut::Mutable),
                    TyKind::Slice { mutable: false, .. } => {
                        let t = self.ty_str(bty);
                        Some(PlaceMut::Immutable(format!("it is reached through the immutable slice `{}`", t)))
                    }
                    _ => self.place_mut(base),
                }
            }
            _ => None,
        }
    }

    /// Whether the place `e` is reached through a link (or raw pointer or slice), which determines the binding
    /// mode of patterns (see `docs/language-reference/src/expr/match.md#bindings`).
    pub(super) fn through_link(&mut self, e: ExprId) -> bool {
        match self.ex(e).kind.clone() {
            ExprKind::Deref(inner) => {
                let ity = self.ety(inner);
                match self.kind_of(ity) {
                    TyKind::Owner { .. } => self.through_link(inner),
                    _ => true,
                }
            }
            ExprKind::Field { base, .. } | ExprKind::Unwrap(base) => self.through_link(base),
            ExprKind::Index { base, .. } => {
                let bty = self.ety(base);
                match self.kind_of(bty) {
                    TyKind::Slice { .. } => true,
                    _ => self.through_link(base),
                }
            }
            _ => false,
        }
    }

    /// Whether a link to place `e` would point into the inline payload of an optional (D33, book:
    /// `hbc/address-stability.md`): the place is the payload `o!!`, or a field or array element inside it. (Payloads
    /// of enums are reached only by patterns, which never bind links to them.) Elements of growable arrays and
    /// slices lie in other storage, and fields reached through owners and links are behind a `Deref`.
    pub(super) fn points_into_inline_payload(&self, e: ExprId) -> bool {
        match &self.ex(e).kind {
            ExprKind::Unwrap(_) => true,
            ExprKind::Field { base, .. } => self.points_into_inline_payload(*base),
            ExprKind::Index { base, .. } => {
                let in_array = matches!(self.types.kind(self.ex(*base).ty), TyKind::Array { .. });
                in_array && self.points_into_inline_payload(*base)
            }
            _ => false,
        }
    }

    /// Whether the global `d` is shared-mutable (`static smu T x`).
    pub(super) fn is_smu_static(&self, d: DefId) -> bool {
        self.static_items.get(&d).is_some_and(|(_, _, s)| s.modifier == DeclModifier::Smu)
    }
}
