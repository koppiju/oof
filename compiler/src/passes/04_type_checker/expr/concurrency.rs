//! `lock` and `context` blocks (`docs/language-reference/src/concurrency.md`).

use super::Expect;
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{self, ExprId, ExprKind, Intrinsic, LocalKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::type_checker::Checker;
use crate::passes::type_checker::place::PlaceMut;

/// Whether `name` is one of the associated functions that consume a promise: `Promise::join`, `Promise::cancel`.
pub(super) fn is_promise_fn(name: &str) -> bool {
    matches!(name, "join" | "cancel")
}

impl<'p> Checker<'p> {
    /// `lock p as v, mut q as w { .. }` (`docs/language-reference/src/concurrency.md#lock-blocks`): the targets are places
    /// (the only places where `smu` variables may be named); in the body, each binding stands for its place.
    pub(super) fn check_lock(
        &mut self,
        targets: &[ast::LockTarget],
        body: &ast::Block,
        ex: Expect,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let places: Vec<(ExprId, bool)> = targets.iter().map(|t| self.check_lock_target(t)).collect();
        self.b.push_scope();
        let mut out = Vec::new();
        for (t, (p, smu)) in targets.iter().zip(places) {
            let pt = self.ety_default(p);
            // the binding of a shared-mutable target links to its contents
            let pt = match self.kind_of(pt) {
                TyKind::Smu(inner) => inner,
                _ => pt,
            };
            let ty = self.types.link(t.mutable, pt);
            let l = self.b.add_local(&t.binding.name, ty, false, LocalKind::Binding, t.binding.span);
            self.b.info_mut(l).lock_alias = true;
            self.declare_local(&t.binding.name, l, t.binding.span);
            out.push(hir::LockTarget { binding: l, mutable: t.mutable, place: p, smu });
        }
        let body = self.check_block(body, ex);
        self.b.pop_scope();
        let ty = self.ety(body);
        self.add_expr(ExprKind::Lock { targets: out, body }, ty, span, origin)
    }

    /// The place of a `lock` target and whether it is shared-mutable storage. A mutable lock needs a mutable place
    /// or shared-mutable storage.
    fn check_lock_target(&mut self, t: &ast::LockTarget) -> (ExprId, bool) {
        let saved = self.b.allow_smu;
        self.b.allow_smu = true;
        let p = self.check_expr(&t.place, Expect::None);
        self.b.allow_smu = saved;
        let smu = self.is_smu_place(p);
        match self.place_mut(p) {
            None => {
                let pt = self.ety(p);
                if !self.is_error_or_never(pt) {
                    self.error_because(
                        t.place.span,
                        "the target of a `lock` must be a place",
                        "a `lock` block locks storage that exists before and after it",
                        "lock a variable, a field, or the target of a link",
                    );
                }
            }
            Some(PlaceMut::Immutable(why)) if t.mutable && !smu => {
                self.report_immutable(p, t.place.span, format!("cannot lock this place mutably: {}", why));
            }
            _ => {}
        }
        if !smu && self.is_inside_smu(p) {
            self.error_because(
                t.place.span,
                "a part of shared-mutable storage cannot be locked on its own",
                "the lock belongs to the whole shared-mutable variable",
                "lock the whole variable and access the part through the binding",
            );
        }
        if self.points_into_inline_payload(p) {
            self.error_because(
                t.place.span,
                "a lock cannot be taken on the inline payload of an optional",
                "the payload of `?T` lives inside the optional and goes away when it is set to `none`",
                "store the payload behind an owner (`?*T`)",
            );
        }
        (p, smu)
    }

    /// Whether the place `e` is (a whole) shared-mutable storage: a `smu` variable or global, or the target of a
    /// link or owner of type `&smu T` / `*smu T`.
    pub(super) fn is_smu_place(&mut self, e: ExprId) -> bool {
        match self.ex(e).kind.clone() {
            ExprKind::Local(l) => self.b.local(l).smu,
            ExprKind::Static(d) => self.is_smu_static(d),
            _ => {
                let t = self.ety(e);
                matches!(self.kind_of(t), TyKind::Smu(_))
            }
        }
    }

    /// Whether the place `e` lies inside shared-mutable storage without being all of it (a field of a `smu`
    /// variable).
    fn is_inside_smu(&mut self, e: ExprId) -> bool {
        match self.ex(e).kind.clone() {
            ExprKind::Field { base, .. } | ExprKind::Index { base, .. } | ExprKind::Unwrap(base) => {
                self.is_smu_place(base) || self.is_inside_smu(base)
            }
            _ => false,
        }
    }

    /// `context { .. }` (`docs/language-reference/src/concurrency.md#context-blocks`): runs the block concurrently and has
    /// the type `Promise[T]` of its value. Loops and the unsafe context of the enclosing code do not extend
    /// into it.
    pub(super) fn check_context(&mut self, body: &ast::Block, ex: Expect, span: Span, origin: ast::NodeId) -> ExprId {
        let inner_ex = self.expect_component(ex, |k| match k {
            TyKind::Promise(t) => Some(t),
            _ => None,
        });
        let loops = std::mem::take(&mut self.b.loops);
        let unsafe_depth = std::mem::replace(&mut self.b.unsafe_depth, 0);
        self.b.context_depth += 1;
        let v = self.check_block(body, inner_ex);
        self.b.context_depth -= 1;
        self.b.loops = loops;
        self.b.unsafe_depth = unsafe_depth;
        let t = self.ety_default(v);
        let t = if t == self.common.never { self.common.unit } else { t };
        let ty = self.types.intern(TyKind::Promise(t));
        self.add_expr(ExprKind::Context(v), ty, span, origin)
    }

    /// `Promise::join(p)` (waits for the context and yields its value) and `Promise::cancel(p)` (requests
    /// cancellation, waits for the context and discards its value): the only ways to consume a promise
    /// (`docs/language-reference/src/concurrency.md#context-blocks`). They are associated functions taking the promise by value,
    /// since methods never consume their receiver.
    pub(super) fn call_promise_fn(
        &mut self,
        name: &ast::Ident,
        args: &[ast::Arg],
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        if !is_promise_fn(&name.name) {
            self.error_because(
                name.span,
                format!("no associated function `{}` on `Promise`", name.name),
                "a promise is consumed by `Promise::join` or `Promise::cancel`",
                "call `p->join()` to wait for the value, or `p->cancel()`",
            );
            return self.reject_call(args, span, origin);
        }
        let [ast::Arg { name: None, value }] = args else {
            self.error_hint(
                span,
                format!("`Promise::{}` takes exactly one positional argument: the promise", name.name),
                format!("write `Promise::{}(p)`", name.name),
            );
            return self.reject_call(args, span, origin);
        };
        let p = self.check_expr(value, Expect::None);
        let pt = self.ety_default(p);
        match self.kind_of(pt) {
            TyKind::Promise(inner) => self.promise_intrinsic(&name.name, p, inner, span, origin),
            TyKind::Error => self.error_expr(span, origin),
            _ => {
                let ts = self.ty_str(pt);
                let msg = format!("mismatched types: expected a promise `Promise[T]`, found `{}`", ts);
                let d = self
                    .err(value.span, msg)
                    .note("`Promise::join` and `Promise::cancel` take the promise of a `context` block")
                    .hint("pass the value of a `context { .. }` expression");
                self.reject(d, origin)
            }
        }
    }

    /// `Promise::join(p)` or `Promise::cancel(p)` (`name`, one of [`is_promise_fn`]) of the checked promise `p`
    /// with the value type `inner`; also written `p->join()` (D101).
    pub(super) fn promise_intrinsic(
        &mut self,
        name: &str,
        p: ExprId,
        inner: TyId,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let kind = if name == "cancel" { Intrinsic::Cancel } else { Intrinsic::Join };
        let ty = if kind == Intrinsic::Cancel { self.common.unit } else { inner };
        self.add_expr(ExprKind::Intrinsic { kind, args: vec![p] }, ty, span, origin)
    }

    /// `context::cancelled()`: whether cancellation of the running context has been requested (cooperative
    /// cancellation, `docs/language-reference/src/concurrency.md#context-blocks`); always `false` outside of contexts.
    pub(super) fn call_context_fn(
        &mut self,
        name: &ast::Ident,
        args: &[ast::Arg],
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        if name.name != "cancelled" {
            self.error_because(
                name.span,
                format!("no function `{}` in `context`", name.name),
                "`context::cancelled()` tells a context whether it has been cancelled",
                "call `context::cancelled()`",
            );
            return self.reject_call(args, span, origin);
        }
        if !args.is_empty() {
            self.error_hint(span, "`context::cancelled` takes no arguments", "write `context::cancelled()`");
            return self.reject_call(args, span, origin);
        }
        let ty = self.common.bool;
        self.add_expr(ExprKind::Intrinsic { kind: Intrinsic::Cancelled, args: vec![] }, ty, span, origin)
    }
}
