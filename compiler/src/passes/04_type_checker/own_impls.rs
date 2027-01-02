//! Impls that belong to a type by their header, whether or not their bounds hold: `impl Show for G[T: B1]` is the impl of
//! `Show` for `G[i32]` too, which does not implement `Show` if `i32` does not implement `B1`.
//!
//! An `ext` type inherits the impls of its representation, but never one of a trait that it has an impl of its own for
//! (D150): what a method, an operator, a loop or an f-string does would depend on a bound otherwise, silently.

use super::Checker;
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::ExprId;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::implements;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::diag::Diag;

/// An impl that belongs to a type by its header and does not hold for it.
struct UnmetImpl {
    /// its index among the trait impls
    index: usize,
    /// what is missing; `None` if the type has type parameters, on which it depends whether the impl belongs to it
    missing: Option<MissingBound>,
}

/// A bound of an impl that a type argument does not satisfy.
struct MissingBound {
    param: String,
    arg: TyId,
    bound: DefId,
}

impl<'p> Checker<'p> {
    /// Whether `ty`, or an instance of it if it has type parameters, may have an impl of `tr` of its own.
    pub(super) fn may_have_own_impl(&mut self, ty: TyId, tr: DefId) -> bool {
        implements::may_have_own_impl(self, ty, tr)
    }

    /// The indexes of the impls of the trait `tr`.
    fn impls_of(&self, tr: DefId) -> Vec<usize> {
        (0..self.trait_impls.len()).filter(|i| self.trait_impls[*i].trait_ == tr).collect()
    }

    fn header_matches(&mut self, index: usize, ty: TyId) -> bool {
        let (pattern, count) = (self.trait_impls[index].self_ty, self.trait_impls[index].generics.len());
        self.match_impl(pattern, ty, count).is_some()
    }

    pub(super) fn header_may_match(&mut self, index: usize, ty: TyId) -> bool {
        let ty = self.resolve(ty);
        self.may_overlap(self.trait_impls[index].self_ty, ty)
    }

    /// `v` dereferenced like [`Self::autoderef`] until `stop` accepts the type, but a value of an `ext` type that may
    /// have an impl of `tr` of its own is not viewed as its representation.
    pub(super) fn autoderef_to_own_impl(&mut self, mut v: ExprId, tr: Option<DefId>, stop: impl Fn(&TyKind) -> bool) -> ExprId {
        loop {
            v = self.autoderef(v, |k| stop(k) || matches!(k, TyKind::Ext { .. }));
            let ty = self.ety(v);
            let Some(repr) = self.ext_repr(ty) else { return v };
            if tr.is_some_and(|tr| self.may_have_own_impl(ty, tr)) {
                return v;
            }
            v = self.reinterpret(v, repr);
        }
    }

    /// The trait that has a method `name` which `ty` lacks although it has an impl of the trait of its own, because a
    /// bound of the impl does not hold: a trait in scope, or the bound of a method that the standard library declares for
    /// all types with it. The call is an error then: the method of the representation would be another one.
    pub(super) fn unmet_trait_with_method(&mut self, ty: TyId, name: &ast::Ident) -> Option<DefId> {
        if !matches!(self.kind_of(ty), TyKind::Struct { .. } | TyKind::Enum { .. } | TyKind::Ext { .. }) {
            return None;
        }
        let mut traits = self.traits_in_scope(name.span);
        traits.retain(|tr| {
            let member = self.trait_member(*tr, &name.name);
            member.is_some_and(|m| self.fns.get(&m).is_some_and(|s| s.receiver.is_some()))
        });
        for f in self.std_impl_fns_named(&name.name, true) {
            if self.is_blanket_impl_fn(f) {
                traits.extend(self.generics_of(f).params.iter().flat_map(|p| p.bounds.clone()));
            }
        }
        traits.into_iter().find(|tr| self.may_have_own_impl(ty, *tr) && !self.implements(ty, *tr))
    }

    /// The error that the method `name` of a value of type `ty` needs the trait `tr`, whose impl for `ty` does not hold.
    pub(super) fn unmet_trait_of_method(&mut self, d: Diag, ty: TyId, tr: DefId, name: &str) -> Diag {
        let tn = self.program.def(tr).name.clone();
        let d = d.note(format!("the method `{name}` belongs to the types that implement `{tn}`"));
        self.explain_unmet(d, ty, tr).unwrap_or_else(|d| d)
    }

    /// Adds to `d`, an error that `ty` does not implement `tr`, the impl that would be the one and its bound that is not
    /// satisfied. `Err(d)` unchanged if there is no such impl. The goals `explained` are not explained again.
    pub(super) fn explain_unmet_impl(
        &mut self,
        d: Diag,
        ty: TyId,
        tr: DefId,
        explained: &mut Vec<(TyId, DefId)>,
    ) -> Result<Diag, Diag> {
        let Some(unmet) = self.unmet_impl(ty, tr) else { return Err(d) };
        let imp = &self.trait_impls[unmet.index];
        let (def, header) = (imp.def, imp.self_ty);
        let (ts, hs, tn) = (self.ty_str(ty), self.ty_str(header), self.program.def(tr).name.clone());
        let d = d.with_label(self.def_label(def, format!("this is the impl of `{tn}` for `{hs}`")));
        let Some(MissingBound { param, arg, bound }) = unmet.missing else {
            return Ok(d
                .note(format!("whether the impl of `{tn}` for `{hs}` holds for `{ts}` depends on its type parameters"))
                .hint(format!("use a type for which `{tn}` is known to be implemented")));
        };
        let (a, b) = (self.ty_str(arg), self.program.def(bound).name.clone());
        let d = d.note(format!("the impl of `{tn}` for `{hs}` requires `{param}: {b}`, and `{param}` is `{a}` here, which does not implement `{b}`"));
        Ok(self.explain_unmet_goal(d, arg, bound, explained).unwrap_or_else(|d| {
            d.hint(match self.kind_of(arg) {
                TyKind::Param { name, .. } => format!("add the bound to the type parameter: `{name}: {b}`"),
                _ if self.is_marker(bound) => format!("use a type argument that implements `{b}`"),
                _ => format!("implement `{b}` for `{a}`, or use a type argument that implements it"),
            })
        }))
    }

    /// Whether only the language decides which types implement the trait `tr`.
    fn is_marker(&self, tr: DefId) -> bool {
        [self.lang.copy, self.lang.affine].contains(&Some(tr)) || self.lang.num.class_of(tr).is_some()
    }

    /// The impl of `tr` that belongs to `ty`, or to its representation if it has none of its own, if it does not hold.
    fn unmet_impl(&mut self, ty: TyId, tr: DefId) -> Option<UnmetImpl> {
        if self.implements(ty, tr) {
            return None;
        }
        let impls = self.impls_of(tr);
        if let Some(index) = impls.iter().copied().find(|i| self.header_matches(*i, ty)) {
            return Some(UnmetImpl { index, missing: Some(self.missing_bound(index, ty)?) });
        }
        if let Some(repr) = self.ext_repr(ty) {
            return match impls.into_iter().find(|i| self.header_may_match(*i, ty)) {
                Some(index) => Some(UnmetImpl { index, missing: None }),
                None => self.unmet_impl(repr, tr),
            };
        }
        None
    }

    /// The first bound of the impl `index`, whose header matches `ty`, that does not hold.
    fn missing_bound(&mut self, index: usize, ty: TyId) -> Option<MissingBound> {
        let (pattern, g) = (self.trait_impls[index].self_ty, self.trait_impls[index].generics.clone());
        let args = self.match_impl(pattern, ty, g.len())?;
        let bounds = g.params.iter().zip(args).filter_map(|(p, a)| Some((p, a?)));
        let mut bounds = bounds.flat_map(|(p, arg)| p.bounds.iter().map(move |b| (p, arg, *b)));
        let (p, arg, bound) = bounds.find(|(_, arg, bound)| !self.implements(*arg, *bound))?;
        Some(MissingBound { param: p.name.clone(), arg, bound })
    }
}
