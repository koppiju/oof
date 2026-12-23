//! `for` loops over iterators (D225, `docs/language-reference/src/expr/control-flow.md#iterators`): over a value of
//! a type that is not a range or a built-in sequence, a `for` loop uses the iterator traits of the prelude.
//!
//! - `for x in &c` / `for &x in c` calls `c.iter()` (`Iterable[T]`), `for x in &mut c` / `for &mut x in c` calls
//!   `c.iter_mut()` (`IterableMut[T]`); through a link `l` to a container, `for x in l` is `for x in &*l`;
//! - `for x in it` over an `Iterator[T]` moves the iterator into the loop, `for x in &mut it` iterates it in place;
//! - `for x in c` over an `IntoIterator[T]` consumes `c` through `C::into_iter(c)`.
//!
//! The loop ([`ForIter::Next`]) keeps the iterator in a hidden mutable local and calls `next` until it returns
//! `none`. An iterator of links into the container holds a link to it, an ordinary link for hybrid borrow checking.

use super::for_loops::ForParts;
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{BindingMode, ExprId, ExprKind, ForIter, LocalId, LocalKind, PatKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::type_checker::Checker;
use crate::utils::diag::Fix;

impl<'p> Checker<'p> {
    /// `for x in &c` / `for x in &mut c` (`mutable`) over the place `place` that is not an array or growable array:
    /// an `Iterable` (`IterableMut`) container, or, with `&mut`, an iterator iterated in place. `None` if the type
    /// is neither.
    pub(super) fn linked_user_iter(
        &mut self,
        place: ExprId,
        mutable: bool,
        span: Span,
        origin: ast::NodeId,
    ) -> Option<(ForIter, TyId)> {
        let place = self.autoderef(place, |k| !matches!(k, TyKind::Owner { .. } | TyKind::Link { .. }));
        let ty = self.ety_default(place);
        let lang = self.lang.iter;
        let (tr, member) = if mutable { (lang.iterable_mut, lang.iter_mut) } else { (lang.iterable, lang.iter) };
        if let (Some(tr), Some(member)) = (tr, member)
            && self.implements(ty, tr)
        {
            if mutable {
                self.require_mutable_place(place, span, "cannot iterate mutably over this place");
            }
            let this = self.link_to(place, ty, mutable);
            let init = self.trait_call(member, (ty, tr), vec![this], span, origin);
            let iter_ty = self.ety(init);
            return Some(self.iterator_loop(init, iter_ty, span, origin));
        }
        if mutable && lang.iterator.is_some_and(|it| self.implements(ty, it)) {
            self.require_mutable_place(place, span, "cannot iterate over this iterator in place");
            let init = self.link_to(place, ty, true);
            let state_ty = self.ety(init);
            return Some(self.iterator_loop(init, state_ty, span, origin));
        }
        None
    }

    /// `for x in v` where `v` is not a range or a built-in sequence: an iterator (moved into the loop), a container
    /// that is consumed (`IntoIterator`) or linked to (with a binder `&x` / `&mut x`, or through a link). `None` if
    /// the type supports none of these.
    pub(super) fn value_user_iter(&mut self, f: &ForParts, v: ExprId, origin: ast::NodeId) -> Option<(ForIter, TyId)> {
        let span = f.iter.span;
        let vt = self.ety_default(v);
        let link_binder = match f.binder {
            ast::ForBinder::Link { mutable, .. } => Some(mutable),
            ast::ForBinder::Value { .. } => None,
        };
        match self.kind_of(vt) {
            // through a link the elements can only be linked to
            TyKind::Link { target, .. } => {
                let place = self.deref_expr(v, target);
                return self.linked_user_iter(place, link_binder.unwrap_or(false), span, origin);
            }
            TyKind::Owner { target, .. } => {
                let place = self.deref_expr(v, target);
                return self.owned_user_iter(f, place, link_binder, origin);
            }
            _ => {}
        }
        self.owned_user_iter(f, v, link_binder, origin)
    }

    /// `for x in c` over the value or place `c` (not reached through a link); `link_binder` is the binder `&x`
    /// (`Some(false)`) or `&mut x` (`Some(true)`).
    fn owned_user_iter(
        &mut self,
        f: &ForParts,
        c: ExprId,
        link_binder: Option<bool>,
        origin: ast::NodeId,
    ) -> Option<(ForIter, TyId)> {
        let span = f.iter.span;
        if let Some(mutable) = link_binder {
            return self.linked_user_iter(c, mutable, span, origin);
        }
        let ty = self.ety_default(c);
        let lang = self.lang.iter;
        if lang.iterator.is_some_and(|it| self.implements(ty, it)) {
            return Some(self.iterator_loop(c, ty, span, origin));
        }
        if let (Some(tr), Some(member)) = (lang.into_iterator, lang.into_iter)
            && self.implements(ty, tr)
        {
            let init = self.trait_call(member, (ty, tr), vec![c], span, origin);
            let iter_ty = self.ety(init);
            return Some(self.iterator_loop(init, iter_ty, span, origin));
        }
        if lang.iterable.is_some_and(|it| self.implements(ty, it)) {
            self.report_unconsumable(f, ty);
            return Some((ForIter::Consume { seq: c }, self.common.error));
        }
        None
    }

    /// Reports `for x in c` over a container of type `ty` that can be linked to but not consumed.
    fn report_unconsumable(&mut self, f: &ForParts, ty: TyId) {
        let ts = self.ty_str(ty);
        let d = self
            .err(f.iter.span, format!("a `for` loop cannot consume a value of type `{}`", ts))
            .note(format!("`{ts}` implements `Iterable` (links to its elements) but not `IntoIterator`"))
            .fix(Fix::replace(
                "iterate over links to the elements: `for x in &c`",
                Span::new(f.iter.span.lo, f.iter.span.lo),
                "&",
            ));
        self.emit(d);
    }

    /// A call of the member `member` of the generic trait `tr` (`iter`, `iter_mut`, `into_iter`), implemented by
    /// `self_ty`, with the arguments `args`.
    pub(super) fn trait_call(
        &mut self,
        member: DefId,
        (self_ty, tr): (TyId, DefId),
        args: Vec<ExprId>,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let trait_args = self.single_impl_args(self_ty, tr, span).unwrap_or_default();
        self.trait_call_with(member, self_ty, trait_args, args, span, origin)
    }

    /// A call of the member `member` of a trait implemented by `self_ty` with the trait arguments `trait_args`,
    /// with the arguments `args`.
    pub(super) fn trait_call_with(
        &mut self,
        member: DefId,
        self_ty: TyId,
        trait_args: Vec<TyId>,
        args: Vec<ExprId>,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let mut ty_args = vec![self_ty];
        ty_args.extend(trait_args);
        let result = self.fns[&member].result;
        let result = self.types.subst(result, &ty_args);
        self.add_expr(ExprKind::Call { callee: member, ty_args, args }, result, span, origin)
    }

    /// The loop over the iterator `init` of type `state_ty`, an `Iterator[T]` or a mutable link to one: the values
    /// are the `T`s. The pattern binds no variable yet ([`Self::bind_next_pattern`]).
    fn iterator_loop(&mut self, init: ExprId, state_ty: TyId, span: Span, origin: ast::NodeId) -> (ForIter, TyId) {
        let iter_ty = match self.kind_of(state_ty) {
            TyKind::Link { target, .. } => target,
            _ => state_ty,
        };
        let (Some(iterator), Some(next_fn)) = (self.lang.iter.iterator, self.lang.iter.next) else {
            return (ForIter::Consume { seq: init }, self.common.error);
        };
        let Some(args) = self.single_impl_args(iter_ty, iterator, span).filter(|a| !a.is_empty()) else {
            return (ForIter::Consume { seq: init }, self.common.error);
        };
        let elem = args[0];
        let state = self.b.add_local("<iterator>", state_ty, true, LocalKind::Binding, span);
        let mut recv = self.local_expr(state, span, origin);
        if iter_ty != state_ty {
            recv = self.deref_expr(recv, iter_ty);
        }
        let this = self.link_to(recv, iter_ty, true);
        let next = self.trait_call_with(next_fn, iter_ty, args, vec![this], span, origin);
        let opt = self.ety(next);
        let inner = self.add_pat(PatKind::Wild, elem, span, origin);
        let pat = self.add_pat(PatKind::Some(inner), opt, span, origin);
        (ForIter::Next { state, init, next, pat }, elem)
    }

    /// Makes the pattern `some(_)` of the iterator loop `it` bind the loop's variable `binding`.
    pub(super) fn bind_next_pattern(&mut self, it: &ForIter, binding: LocalId) {
        let ForIter::Next { pat, .. } = it else { return };
        let PatKind::Some(inner) = self.b.pats[pat.0 as usize].kind else { return };
        self.b.pats[inner.0 as usize].kind = PatKind::Binding { local: binding, mode: BindingMode::Value };
    }
}
