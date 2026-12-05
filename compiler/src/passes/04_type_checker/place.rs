//! Places and their mutability (see `docs/language-reference/src/expr/index.md#places-and-values`).

use super::Checker;
use crate::datastructures::ir::ast::DeclModifier;
use crate::datastructures::ir::hir::{ExprId, ExprKind, LocalKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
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
        let (labels, hint) = self.immutability_source(e);
        let d = labels.into_iter().fold(self.err(span, msg), |d, l| d.with_label(l)).hint(hint);
        self.emit(d);
    }

    /// What makes the place `e` immutable (labels at the responsible expressions and declarations) and how to make
    /// it mutable.
    fn immutability_source(&mut self, e: ExprId) -> (Vec<Label>, String) {
        match self.ex(e).kind.clone() {
            ExprKind::Local(l) => {
                let decl = self.b.local(l);
                let (name, span, kind) = (decl.name.clone(), decl.span, decl.kind);
                if kind == LocalKind::This {
                    return (vec![], "change the object through `this.field`, or call a `mut.` method".into());
                }
                let label = self.here(span, format!("`{name}` is declared here without `mut`"));
                (vec![label], format!("declare the variable `mut`: `mut {name}`"))
            }
            ExprKind::Static(d) => {
                let name = self.program.def(d).name.clone();
                let label = self.def_label(d, format!("`{name}` is declared here without `mut`"));
                (vec![label], format!("declare the global variable `mut`: `mut .. {name} = ..`"))
            }
            ExprKind::Deref(inner) => {
                let ity = self.ety(inner);
                match self.kind_of(ity) {
                    TyKind::Owner { .. } => match self.frozen(inner) {
                        Some(at) => self.frozen_source(at),
                        None => self.read_only_owner_source(inner, "change its target"),
                    },
                    _ => self.read_only_link_source(inner),
                }
            }
            ExprKind::Field { base, .. } | ExprKind::Unwrap(base) => self.immutability_source(base),
            ExprKind::Index { base, .. } => {
                let bty = self.ety(base);
                match self.kind_of(bty) {
                    TyKind::Slice { .. } => self.read_only_link_source(base),
                    _ => self.immutability_source(base),
                }
            }
            _ => (vec![], "change a mutable place instead".into()),
        }
    }

    /// The source of the frozenness of a place reached through the read-only owner, link or slice `at`.
    fn frozen_source(&mut self, at: ExprId) -> (Vec<Label>, String) {
        let ty = self.ety(at);
        match self.kind_of(ty) {
            TyKind::Owner { .. } => {
                self.read_only_owner_source(at, "change what it reaches (everything reached through `*T` is read-only)")
            }
            _ => self.read_only_link_source(at),
        }
    }

    /// Labels at the read-only owner `owner` and at its declaration (a variable or a field), with the hint to
    /// declare it `*mut T` in order to `purpose`.
    fn read_only_owner_source(&mut self, owner: ExprId, purpose: &str) -> (Vec<Label>, String) {
        let ty = self.ety(owner);
        let ts = self.ty_str(ty);
        let target = match self.kind_of(ty) {
            TyKind::Owner { target, .. } => self.ty_str(target),
            _ => ts.clone(),
        };
        let mut labels = vec![self.here(self.ex(owner).span, format!("this owner has the read-only type `{ts}`"))];
        // the declaration of the variable or field holding the owner (`o`, `o.f`, `o.f?!`)
        let mut holder = owner;
        while let ExprKind::Unwrap(inner) = self.ex(holder).kind {
            holder = inner;
        }
        match self.ex(holder).kind.clone() {
            ExprKind::Local(l) if self.b.local(l).kind != LocalKind::This => {
                let decl = self.b.local(l);
                labels.push(self.here(decl.span, format!("`{}` is declared here", decl.name)));
            }
            ExprKind::Field { field, .. } => {
                let name = self.program.def(field).name.clone();
                labels.push(self.def_label(field, format!("the field `{name}` is declared here")));
            }
            _ => {}
        }
        (labels, format!("give the owner the type `*mut {target}` to {purpose}"))
    }

    /// A label at the immutable link, raw pointer or slice `at`, with the hint to use a mutable one.
    fn read_only_link_source(&mut self, at: ExprId) -> (Vec<Label>, String) {
        let ty = self.ety(at);
        let ts = self.ty_str(ty);
        let label = self.here(self.ex(at).span, format!("this has the immutable type `{ts}`"));
        let hint = match self.kind_of(ty) {
            TyKind::Slice { .. } => "change the elements through a mutable slice (`[]mut T`)",
            _ => "change the place through a mutable link (`&mut`)",
        };
        (vec![label], hint.into())
    }

    /// The mutability of `e` if it is a place expression, `None` for value expressions. The mutability of a variable,
    /// field or element is that of the place holding it (`mut` declarations, the target of a mutable link); the
    /// target of an owner is mutable iff the owner has the type `*mut T` and is not itself frozen (see [`frozen`]).
    ///
    /// [`frozen`]: Checker::frozen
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
                    TyKind::Owner { .. } => self.owner_target_mut(inner),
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

    /// The mutability of the target of the owner `e` (a place or a value of an owner type): mutable iff `e` has the
    /// type `*mut T` and is not frozen. It does not depend on the mutability of the place holding the owner, which
    /// only decides whether the owner can be reassigned.
    pub(super) fn owner_target_mut(&mut self, e: ExprId) -> PlaceMut {
        let ty = self.ety(e);
        if let Some(at) = self.frozen(e) {
            let ts = self.ty_str(self.ety(at));
            let through = match self.kind_of(self.ety(at)) {
                TyKind::Owner { .. } => "the read-only owner",
                TyKind::Slice { .. } => "the immutable slice",
                TyKind::Raw { .. } => "the immutable raw pointer",
                _ => "the immutable link",
            };
            return PlaceMut::Immutable(format!("it is owned by a value reached through {through} `{ts}`"));
        }
        match self.kind_of(ty) {
            TyKind::Owner { mutable: false, target } if !matches!(self.kind_of(target), TyKind::Smu(_)) => {
                PlaceMut::Immutable(format!("it is the target of the read-only owner `{}`", self.ty_str(ty)))
            }
            _ => PlaceMut::Mutable,
        }
    }

    /// Whether the place `e` is *frozen*: reached through a read-only owner `*T`, an immutable link `&T`, an
    /// immutable slice `[]T` or an immutable raw pointer `#T`. The owners stored in a frozen place give read-only
    /// access to their targets even if they have the type `*mut U` (deep freeze). Mutable links (`&mut T`) and
    /// shared-mutable storage are not frozen by the place holding them. Returns the read-only owner or link
    /// expression closest to `e`.
    pub(super) fn frozen(&mut self, e: ExprId) -> Option<ExprId> {
        match self.ex(e).kind.clone() {
            ExprKind::Deref(inner) => {
                let ity = self.ety(inner);
                match self.kind_of(ity) {
                    TyKind::Owner { target, .. } if matches!(self.kind_of(target), TyKind::Smu(_)) => None,
                    TyKind::Owner { mutable: false, .. } => Some(inner),
                    TyKind::Owner { mutable: true, .. } => self.frozen(inner),
                    TyKind::Link { mutable: false, .. } | TyKind::Raw { mutable: false, .. } => Some(inner),
                    _ => None,
                }
            }
            ExprKind::Field { base, .. } | ExprKind::Unwrap(base) => self.frozen(base),
            ExprKind::Index { base, .. } => {
                let bty = self.ety(base);
                match self.kind_of(bty) {
                    TyKind::Slice { mutable: false, .. } => Some(base),
                    TyKind::Slice { mutable: true, .. } => None,
                    _ => self.frozen(base),
                }
            }
            _ => None,
        }
    }

    /// Whether the place `e` is frozen by a read-only owner `*T` (not only by an immutable link): parts moved out of
    /// it stay frozen.
    pub(super) fn frozen_by_owner(&mut self, e: ExprId) -> bool {
        self.frozen(e).is_some_and(|at| {
            let t = self.ety(at);
            matches!(self.kind_of(t), TyKind::Owner { .. })
        })
    }

    /// The type of a part of type `ty` (a field, element or payload) of the place `e`: if `e` is frozen by a
    /// read-only owner, the part is frozen too ([`Checker::freeze_ty`]).
    pub(super) fn part_ty(&mut self, e: ExprId, ty: TyId) -> TyId {
        match self.frozen_by_owner(e) {
            true => self.freeze_ty(ty),
            false => ty,
        }
    }

    /// The frozen form of `ty`: `*mut U` is `*U` and `?*mut U` is `?*U`. Other types are unchanged; if they store
    /// mutable owners inline (a struct with a `*mut U` field, `[*mut U]`), a value of them cannot be moved out of a
    /// frozen place (checked when moves are lowered), but each of their parts is frozen when it is accessed.
    pub(super) fn freeze_ty(&mut self, ty: TyId) -> TyId {
        match self.kind_of(ty) {
            TyKind::Owner { mutable: true, target } => self.types.owner(false, target),
            TyKind::Optional(inner) if matches!(self.kind_of(inner), TyKind::Owner { mutable: true, .. }) => {
                let inner = self.freeze_ty(inner);
                self.types.optional(inner)
            }
            _ => ty,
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
