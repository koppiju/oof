//! Places and their mutability (see `docs/language-reference/src/expr/index.md#places-and-values`).

use super::Checker;
use crate::datastructures::ir::ast::DeclModifier;
use crate::datastructures::ir::hir::{Coercion, ExprId, ExprKind, LocalKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::diag::Label;

/// Whether the kind is a mutable link or slice.
fn is_mutable_link(k: &TyKind) -> bool {
    matches!(k, TyKind::Link { mutable: true, .. } | TyKind::Slice { mutable: true, .. })
}

/// Mutability of a place expression.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum PlaceMut {
    Mutable,
    /// immutable, with the reason (completing "cannot assign to this place: ...")
    Immutable(String),
}

/// A change of a place that needs it to be mutable.
#[derive(Debug, Clone, Copy)]
pub(super) enum Change<'a> {
    /// an assignment (plain or compound) to the reported place, with the span of the whole assignment
    Assign(Span),
    /// any other change, described as "cannot lock this place mutably", ...
    Other(&'a str),
}

impl<'a> Change<'a> {
    /// What cannot be done ("cannot assign to this place", ...), completed by the reason.
    pub(super) fn what(self) -> &'a str {
        match self {
            Change::Assign(_) => "cannot assign to this place",
            Change::Other(what) => what,
        }
    }
}

impl<'p> Checker<'p> {
    /// Reports `what` ("cannot assign to this place", ...) with the reason if the place `e` is immutable.
    pub(super) fn require_mutable_place(&mut self, e: ExprId, span: Span, what: &str) {
        if !self.make_index_mutable(e) {
            return;
        }
        if let Some(PlaceMut::Immutable(why)) = self.place_mut(e) {
            self.report_immutable(e, span, Change::Other(what), &why);
        }
    }

    /// Reports the `change` at `span` of the immutable place `e` (immutable because `why`), naming what makes it
    /// immutable and how to make it mutable. A place reached through a read lock of shared storage is reported
    /// with the write locks that allow the change.
    pub(super) fn report_immutable(&mut self, e: ExprId, span: Span, change: Change<'_>, why: &str) {
        if self.report_read_locked(e, span, change) {
            return;
        }
        let (labels, hint) = self.immutability_source(e);
        let d = labels.into_iter().fold(self.err(span, format!("{}: {why}", change.what())), |d, l| d.with_label(l)).hint(hint);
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
                if let Some(taken_out) = self.taken_out_immutability(l) {
                    return taken_out;
                }
                let label = self.here(span, format!("`{name}` is declared here without `mut`"));
                (vec![label], format!("declare the variable `mut`: `mut {name}`"))
            }
            ExprKind::Static(d) => {
                let name = self.program.def(d).name.clone();
                let label = self.def_label(d, format!("`{name}` is declared here without `mut`"));
                (vec![label], self.change_global_hint(d))
            }
            ExprKind::Deref(inner) => {
                let ity = self.ety(inner);
                match self.kind_of(ity) {
                    TyKind::Owner { .. } => match self.frozen(inner) {
                        Some(at) => self.frozen_source(at),
                        None => self.read_only_owner_source(inner, "change its target"),
                    },
                    _ => self.link_source(inner),
                }
            }
            ExprKind::Field { base, .. } | ExprKind::Unwrap(base) | ExprKind::Coerce { kind: Coercion::Reinterpret, expr: base } => self.immutability_source(base),
            ExprKind::Index { base, .. } => {
                let bty = self.ety(base);
                match self.kind_of(bty) {
                    TyKind::Slice { .. } => self.link_source(base),
                    _ => self.immutability_source(base),
                }
            }
            _ => (vec![], "change a mutable place instead".into()),
        }
    }

    /// What makes the target of the link or slice `link` immutable: a link field read from a frozen place (labels at
    /// the field's declaration and at what freezes it), a mutable link read from a frozen place, or an immutable
    /// link.
    fn link_source(&mut self, link: ExprId) -> (Vec<Label>, String) {
        if let Some((field, at)) = self.frozen_link_field(link) {
            if let Some(d) = self.frozen_global(at) {
                return self.shared_global_source(d);
            }
            let name = self.program.def(field).name.clone();
            let ts = self.ty_str(self.ety(at));
            let decl = self.def_label(field, format!("the field `{name}` is declared here with a mutable link type"));
            let frozen = self.here(self.ex(at).span, format!("this freezes the value: it has the type `{ts}`"));
            let hint = "reach the value through a `*mut T` owner and mutable links (everything reached from a frozen \
                        value is read-only, also through its `&mut` fields)";
            return (vec![decl, frozen], hint.into());
        }
        if let Some(d) = self.binds_link_of_shared_global(link) {
            return self.shared_global_source(d);
        }
        let ty = self.ety(link);
        let mutable = is_mutable_link(&self.kind_of(ty));
        match self.frozen(link) {
            Some(at) if mutable => self.frozen_source(at),
            _ => self.read_only_link_source(link),
        }
    }

    /// The source of the frozenness of a place reached through the read-only owner, link or slice `at`.
    pub(super) fn frozen_source(&mut self, at: ExprId) -> (Vec<Label>, String) {
        if let Some(d) = self.frozen_global(at) {
            return self.shared_global_source(d);
        }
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
            ExprKind::Field { field: Some(field), .. } => {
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
                    TyKind::Link { mutable: true, .. } => self.frozen_link_mut(inner),
                    TyKind::Raw { own: true, .. } if self.frozen(inner).is_some() => PlaceMut::Immutable(
                        "it is reached through an owning raw pointer in a frozen place, which only reads".into(),
                    ),
                    TyKind::Raw { mutable: true, .. } => PlaceMut::Mutable,
                    TyKind::Link { mutable: false, .. } => match self.frozen_link_field(inner) {
                        Some((field, at)) => self.frozen_link_mut_reason(field, at),
                        None => {
                            let t = self.ty_str(ity);
                            PlaceMut::Immutable(format!("it is reached through the immutable link `{}`", t))
                        }
                    },
                    TyKind::Raw { mutable: false, .. } => {
                        let t = self.ty_str(ity);
                        PlaceMut::Immutable(format!("it is reached through the immutable raw pointer `{}`", t))
                    }
                    _ => PlaceMut::Mutable,
                })
            }
            ExprKind::Field { base, .. } | ExprKind::Unwrap(base) | ExprKind::Coerce { kind: Coercion::Reinterpret, expr: base } => self.place_mut(base),
            ExprKind::Index { base, .. } => {
                let bty = self.ety(base);
                match self.kind_of(bty) {
                    TyKind::Slice { mutable: true, .. } => Some(self.frozen_link_mut(base)),
                    TyKind::Slice { mutable: false, .. } => Some(match self.frozen_link_field(base) {
                        Some((field, at)) => self.frozen_link_mut_reason(field, at),
                        None => {
                            let t = self.ty_str(bty);
                            PlaceMut::Immutable(format!("it is reached through the immutable slice `{}`", t))
                        }
                    }),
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
            if let Some(d) = self.frozen_global(at) {
                return PlaceMut::Immutable(self.shared_global_reason(d));
            }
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
            TyKind::Owner { mutable: false, target } if !matches!(self.kind_of(target), TyKind::Sync { .. }) => {
                PlaceMut::Immutable(format!("it is the target of the read-only owner `{}`", self.ty_str(ty)))
            }
            _ => PlaceMut::Mutable,
        }
    }

    /// The mutability of the target of the mutable link or slice `link`: mutable unless `link` is read from a
    /// frozen place (deep freeze).
    fn frozen_link_mut(&mut self, link: ExprId) -> PlaceMut {
        match self.frozen(link) {
            Some(at) if let Some(d) = self.frozen_global(at) => PlaceMut::Immutable(self.shared_global_reason(d)),
            Some(_) => {
                let what = self.ty_str(self.ety(link));
                let why = format!("it is reached through the link `{what}`, which is read from a frozen value");
                PlaceMut::Immutable(why)
            }
            None => PlaceMut::Mutable,
        }
    }

    /// Why the target of a link read from the mutable link field `field` of a frozen value is immutable;
    /// `at` freezes the value.
    fn frozen_link_mut_reason(&mut self, field: DefId, at: ExprId) -> PlaceMut {
        if let Some(d) = self.frozen_global(at) {
            return PlaceMut::Immutable(self.shared_global_reason(d));
        }
        let name = self.program.def(field).name.clone();
        let why = format!("it is reached through the link field `{name}`, which only reads in a frozen value");
        PlaceMut::Immutable(why)
    }

    /// Whether `link` is a mutable link field read (as an immutable link) from a frozen place.
    pub(super) fn is_frozen_link_field(&mut self, link: ExprId) -> bool {
        self.frozen_link_field(link).is_some()
    }

    /// If `link` (a link or slice, possibly unwrapped from an optional) is a field declared with a mutable link type
    /// and read from a frozen place, the field and the read-only owner or link that freezes it.
    fn frozen_link_field(&mut self, link: ExprId) -> Option<(DefId, ExprId)> {
        let mut e = link;
        while let ExprKind::Unwrap(inner) = self.ex(e).kind {
            e = inner;
        }
        let ExprKind::Field { base, field: Some(field), index } = self.ex(e).kind else { return None };
        let TyKind::Struct { def, .. } = self.kind_of(self.ety(base)) else { return None };
        let declared = self.structs.get(&def)?.fields.get(index as usize)?.ty;
        let declared = match self.kind_of(declared) {
            TyKind::Optional(inner) => inner,
            _ => declared,
        };
        if !is_mutable_link(&self.kind_of(declared)) {
            return None;
        }
        self.frozen(base).map(|at| (field, at))
    }

    /// Whether the place `e` is *frozen*: reached through a read-only owner `*T`, an immutable link `&T`, an
    /// immutable slice `[]T` or an immutable raw pointer `#T`. Freezing is deep: the owners and the mutable links
    /// (and slices) stored in a frozen place give read-only access to their targets even if they have the type
    /// `*mut U` or `&mut U`. Only shared-mutable storage (written in `lock` blocks) and mutable raw pointers
    /// (`unsafe`) are not frozen by the place holding them. A global that is neither `@tls` nor `sync` freezes what is
    /// reached through it, too ([`Self::frozen_global`]). Returns the read-only owner or link expression, or the
    /// global, closest to `e`.
    pub(super) fn frozen(&mut self, e: ExprId) -> Option<ExprId> {
        match self.ex(e).kind.clone() {
            ExprKind::Deref(inner) => {
                let ity = self.ety(inner);
                match self.kind_of(ity) {
                    TyKind::Owner { target, .. } if matches!(self.kind_of(target), TyKind::Sync { .. }) => None,
                    TyKind::Owner { mutable: false, .. } => Some(inner),
                    TyKind::Link { target, .. } if matches!(self.kind_of(target), TyKind::Sync { .. }) => None,
                    TyKind::Owner { mutable: true, .. } | TyKind::Link { mutable: true, .. } => self.frozen(inner),
                    TyKind::Link { mutable: false, .. } | TyKind::Raw { mutable: false, .. } => Some(inner),
                    _ => None,
                }
            }
            ExprKind::Field { base, .. } | ExprKind::Unwrap(base) | ExprKind::Coerce { kind: Coercion::Reinterpret, expr: base } => self.frozen(base),
            ExprKind::Index { base, .. } => {
                let bty = self.ety(base);
                match self.kind_of(bty) {
                    TyKind::Slice { mutable: false, .. } => Some(base),
                    _ => self.frozen(base),
                }
            }
            ExprKind::Static(_) => self.frozen_global(e).map(|_| e),
            _ => None,
        }
    }

    /// Whether the place `e` is frozen by a read-only owner `*T` (not only by an immutable link): parts moved out of
    /// it stay frozen.
    pub(super) fn frozen_by_owner(&mut self, e: ExprId) -> bool {
        self.frozen(e).is_some_and(|at| self.is_read_only_owner(at))
    }

    /// Whether what freezes a place is the read-only owner `at` (nothing can be moved out of the others).
    fn is_read_only_owner(&mut self, at: ExprId) -> bool {
        self.frozen_global(at).is_none() && matches!(self.kind_of(self.ety(at)), TyKind::Owner { .. })
    }

    /// The type of a part of type `ty` (a field, element or payload) of the place `e`: if `e` is frozen, the
    /// mutable links in the part only read, and if it is frozen by a read-only owner, its owners too
    /// ([`Checker::freeze_ty`]).
    pub(super) fn part_ty(&mut self, e: ExprId, ty: TyId) -> TyId {
        match self.frozen(e) {
            Some(at) => {
                let by_owner = self.is_read_only_owner(at);
                self.freeze_ty(ty, by_owner)
            }
            None => ty,
        }
    }

    /// The type of a copied part of type `ty` of what the link or slice `link` leads to (or of the place `*link`): frozen
    /// if the link gives read access only (not `mutable`) or is itself frozen.
    pub(super) fn linked_part_ty(&mut self, link: ExprId, mutable: bool, ty: TyId) -> TyId {
        if mutable && self.frozen(link).is_none() { ty } else { self.freeze_ty(ty, false) }
    }

    /// The frozen form of `ty`: `&mut U` is `&U`, `[]mut U` is `[]U`, with `owners` also `*mut U` is `*U`, and the
    /// same inside an optional (`?&mut U` is `?&U`). Other types are unchanged; if they store mutable owners or
    /// links inline (a struct with a `*mut U` or `&mut U` field, `[*mut U]`), a value of them cannot be moved or
    /// copied out of a frozen place (checked when transfers are lowered), but each of their parts is frozen when it
    /// is accessed. Links to shared-mutable storage are not frozen.
    pub(super) fn freeze_ty(&mut self, ty: TyId, owners: bool) -> TyId {
        match self.kind_of(ty) {
            TyKind::Owner { mutable: true, target } if owners => self.types.owner(false, target),
            TyKind::Link { mutable: true, target } if !matches!(self.kind_of(target), TyKind::Sync { .. }) => {
                self.types.link(false, target)
            }
            TyKind::Slice { mutable: true, elem } => self.types.intern(TyKind::Slice { mutable: false, elem }),
            TyKind::Optional(inner) => {
                let frozen = self.freeze_ty(inner, owners);
                if frozen == inner { ty } else { self.types.optional(frozen) }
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
            ExprKind::Field { base, .. } | ExprKind::Unwrap(base) | ExprKind::Coerce { kind: Coercion::Reinterpret, expr: base } => self.through_link(base),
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

    /// Whether the place `e` lies in the inline payload of an optional, where a `lock` cannot be taken (links into it
    /// are judged after lowering, `passes::hbc::in_place`): the place is the payload `o!!`, or a field or array
    /// element inside it. (Payloads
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

    /// Whether the global `d` is shared-mutable (`static sync T x`).
    pub(super) fn is_sync_static(&self, d: DefId) -> bool {
        self.static_items.get(&d).is_some_and(|(_, _, s)| s.modifier == DeclModifier::Sync)
    }
}
