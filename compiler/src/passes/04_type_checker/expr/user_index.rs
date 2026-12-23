//! Indexing of user types (D-2026-12-21h, `docs/language-reference/src/items/traits.md#indexing-traits`): on a value
//! of a type that is not a built-in sequence, `x[k]` is the element `*x.index(k)` of the generic trait
//! `Index[K, V]`, and `*x.index_mut(k)` of `IndexMut[K, V]` where the element is changed.
//!
//! The element is first checked as a read through `Index`. A use that needs a mutable place (an assignment, `&mut`,
//! a `mut.` receiver, ..) calls [`Checker::make_index_mutable`] before it checks the place: every user index on the
//! path to the changed place is rewritten into the `IndexMut` call, whose receiver must then be mutable itself
//! (`m[a][b] = v` changes `m[a]` through `index_mut` too). A type that implements only `IndexMut` is indexed through
//! it directly. The calls are ordinary calls of trait members that return links: hybrid borrow checking treats the
//! element like the target of any link returned by a method, with the same reported checks.

use super::Expect;
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{Coercion, ExprId, ExprKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::type_checker::Checker;

/// The trait an index of a user type goes through, with its member.
#[derive(Clone, Copy)]
struct IndexTrait {
    tr: DefId,
    member: DefId,
    /// `IndexMut`: the receiver is linked to mutably
    mutable: bool,
}

impl<'p> Checker<'p> {
    /// `x[k]` on the place `b` (dereferenced down to a value that is no link or owner) of a type that implements
    /// `Index` or `IndexMut`: the element `*x.index(k)` (`*x.index_mut(k)` if the type implements only
    /// `IndexMut`). `None` if the type implements neither, or is a built-in sequence.
    pub(super) fn user_index(
        &mut self,
        b: ExprId,
        index: &ast::Expr,
        span: Span,
        origin: ast::NodeId,
    ) -> Option<ExprId> {
        let ty = self.ety_default(b);
        let kind = self.kind_of(ty);
        if matches!(kind, TyKind::Error | TyKind::Param { .. }) || super::memory::is_sequence(&kind) {
            return None;
        }
        let via = self.index_trait_of(ty)?;
        let Some((key, args)) = self.index_key(ty, via.tr, index, span) else {
            return Some(self.error_expr(span, origin));
        };
        if via.mutable {
            self.require_mutable_place(b, span, "cannot index this place (its type implements only `IndexMut`)");
        }
        let this = self.link_to(b, ty, via.mutable);
        let elem = args.get(1).copied().unwrap_or(self.common.error);
        let call = self.trait_call_with(via.member, ty, args, vec![this, key], span, origin);
        if !via.mutable {
            self.b.index_calls.insert(call);
        }
        Some(self.add_expr(ExprKind::Deref(call), elem, span, origin))
    }

    /// The trait `x[k]` goes through for a value of type `ty`: `Index`, else `IndexMut`.
    fn index_trait_of(&mut self, ty: TyId) -> Option<IndexTrait> {
        let lang = self.lang.index;
        if let (Some(tr), Some(member)) = (lang.index, lang.index_fn)
            && self.implements(ty, tr)
        {
            return Some(IndexTrait { tr, member, mutable: false });
        }
        if let (Some(tr), Some(member)) = (lang.index_mut, lang.index_mut_fn)
            && self.implements(ty, tr)
        {
            return Some(IndexTrait { tr, member, mutable: true });
        }
        None
    }

    /// The key `k` of `x[k]` and the arguments `[K, V]` of the impl of `tr` for `ty` it goes through. With one impl,
    /// the key converts to its `K`; with several, the impl is the one whose `K` is the type of the key. `None` (after
    /// an error) if the key selects no impl or several.
    fn index_key(&mut self, ty: TyId, tr: DefId, index: &ast::Expr, span: Span) -> Option<(ExprId, Vec<TyId>)> {
        let all = self.covering_impls(ty, tr);
        if let [(_, args)] = all.as_slice() {
            let key = self.check_coerce(index, args[0]);
            return Some((key, args.clone()));
        }
        let key = self.check_expr(index, Expect::None);
        let kt = self.ety(key);
        let fitting: Vec<&Vec<TyId>> =
            all.iter().map(|(_, a)| a).filter(|a| self.eq_infer(kt, a[0], false).is_some()).collect();
        if let [args] = fitting.as_slice() {
            let args = (*args).clone();
            return Some((self.coerce(key, args[0]), args));
        }
        self.report_index_key(ty, tr, &all, kt, index.span, span);
        None
    }

    /// Reports the key of type `kt` (at `at`, in `x[k]` at `span`) that selects none or several of the impls `all`
    /// of the indexing trait `tr` for `ty`.
    fn report_index_key(&mut self, ty: TyId, tr: DefId, all: &[(DefId, Vec<TyId>)], kt: TyId, at: Span, span: Span) {
        let (ts, tn) = (self.ty_str(ty), self.program.def(tr).name.clone());
        let keys: Vec<String> = all.iter().map(|(_, a)| format!("`{}`", self.ty_str(a[0]))).collect();
        let keys = keys.join(", ");
        let kt = self.resolve(kt);
        let msg = match self.kind_of(kt) {
            // an untyped literal or a variable of one: several key types may fit
            TyKind::IntVar(_) | TyKind::FloatVar(_) => {
                format!("cannot tell which key type this index of `{ts}` has: it may be one of {keys}")
            }
            _ => format!("`{ts}` cannot be indexed with a key of type `{}`", self.ty_str(kt)),
        };
        let mut d = self
            .err(at, msg)
            .local_label(span, format!("`{ts}` implements `{tn}` for the key types {keys}; the key's type selects the impl"))
            .note("with several impls, `x[k]` takes the impl whose key type is the type of `k`, without converting it")
            .hint("give the key the type of one of the impls (with a suffix or `as`, e.g. `x[i as usize]`)");
        for (def, a) in all {
            let implemented = self.trait_str(tr, a);
            d = d.with_label(self.def_label(*def, format!("`{ts}` implements `{implemented}` here")));
        }
        self.emit(d);
    }

    /// Before the place `e` is changed: turns every read through `Index` on the path to `e` into the call of
    /// `IndexMut`, whose receiver must be mutable in turn. Returns `false` if it reported an error (a type
    /// without `IndexMut`), so that the caller does not report the same place again.
    pub(in crate::passes::type_checker) fn make_index_mutable(&mut self, e: ExprId) -> bool {
        match self.ex(e).kind.clone() {
            ExprKind::Field { base, .. }
            | ExprKind::Unwrap(base)
            | ExprKind::Coerce { kind: Coercion::Reinterpret, expr: base } => self.make_index_mutable(base),
            // the elements of a slice are not part of the place holding it
            ExprKind::Index { base, .. } if !matches!(self.kind_of(self.ety(base)), TyKind::Slice { .. }) => {
                self.make_index_mutable(base)
            }
            ExprKind::Deref(call) if self.is_index_call(call) => self.upgrade_index_call(call),
            _ => true,
        }
    }

    /// `&x[k]` (`&mut x[k]` if `mutable`) where `place` is the element `*x.index(k)` (`*x.index_mut(k)`): the link
    /// the call returns rather than a new link to its target (one link, one site in the report). The call no longer
    /// stands for a place, so a later change cannot turn it into `index_mut`.
    pub(super) fn index_call_link(&mut self, place: ExprId, mutable: bool) -> Option<ExprId> {
        let ExprKind::Deref(call) = self.ex(place).kind else { return None };
        let ExprKind::Call { callee, .. } = self.ex(call).kind else { return None };
        let lang = self.lang.index;
        let wanted = if mutable { lang.index_mut_fn } else { lang.index_fn };
        if Some(callee) != wanted {
            return None;
        }
        self.b.index_calls.remove(&call);
        Some(call)
    }

    /// Whether `e` is a call of `Index::index` that stands for `x[k]` (not one written as `x.index(k)`, whose link
    /// stays immutable).
    fn is_index_call(&self, e: ExprId) -> bool {
        self.b.index_calls.contains(&e)
    }

    /// Rewrites the call `x.index(k)` into `x.index_mut(k)` with a mutable link to `x`, and requires `x` to be a
    /// mutable place. Reports a type without the matching `IndexMut` impl and returns `false` then.
    fn upgrade_index_call(&mut self, call: ExprId) -> bool {
        let ExprKind::Call { ty_args, args, .. } = self.ex(call).kind.clone() else { return true };
        let (Some(tr), Some(member)) = (self.lang.index.index_mut, self.lang.index.index_mut_fn) else { return true };
        let [self_ty, key_ty, elem_ty, ..] = ty_args[..] else { return true };
        let Some(&this) = args.first() else { return true };
        let ExprKind::Link { place, .. } = self.ex(this).kind else { return true };
        let impls = self.covering_impls(self_ty, tr);
        let impl_args = impls.into_iter().map(|(_, a)| a).find(|a| self.same_args(a, &[key_ty, elem_ty]));
        let Some(impl_args) = impl_args else {
            self.report_missing_index_mut(call, self_ty, &ty_args[1..]);
            return false;
        };
        let link = self.types.link(true, self_ty);
        let this_expr = &mut self.b.exprs[this.0 as usize];
        this_expr.kind = ExprKind::Link { mutable: true, place };
        this_expr.ty = link;
        let mut all_args = vec![self_ty];
        all_args.extend(impl_args);
        let result = self.types.subst(self.fns[&member].result, &all_args);
        let call_expr = &mut self.b.exprs[call.0 as usize];
        call_expr.kind = ExprKind::Call { callee: member, ty_args: all_args, args };
        call_expr.ty = result;
        self.b.index_calls.remove(&call);
        let span = self.ex(place).span;
        self.require_mutable_place(place, span, "cannot change an element of this place");
        true
    }

    /// Reports the change of `x[k]` (the call `call` of `index`) where `self_ty` implements `Index[K, V]` (`args`)
    /// but not `IndexMut[K, V]`.
    fn report_missing_index_mut(&mut self, call: ExprId, self_ty: TyId, args: &[TyId]) {
        let Some(index) = self.lang.index.index else { return };
        let span = self.ex(call).span;
        let (ts, read) = (self.ty_str(self_ty), self.trait_str(index, args));
        let write = read.replacen("Index", "IndexMut", 1);
        let (ks, vs) = (self.ty_str(args[0]), self.ty_str(args[1]));
        let mut d = self
            .err(span, format!("cannot change this element: `{ts}` implements `{read}` but not `{write}`"))
            .local_label(span, format!("this element is changed here, which needs `{write}`"))
            .note(format!(
                "`x[k]` reads through `{read}`; assigning to it, `&mut x[k]` and `mut.` methods need `{write}`"
            ))
            .hint(format!(
                "implement it: `impl {write} for {ts} {{ &mut {vs} mut.index_mut({ks} key) {{ .. }} }}`, or change the \
                 element through a method of `{ts}`"
            ));
        let impls = self.covering_impls(self_ty, index);
        if let Some((def, _)) = impls.iter().find(|(_, a)| self.same_args(a, args)).or(impls.first()) {
            d = d.with_label(self.def_label(*def, format!("`{ts}` implements `{read}` here")));
        }
        self.emit(d);
    }
}
