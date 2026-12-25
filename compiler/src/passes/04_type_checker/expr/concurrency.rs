//! `lock` blocks, spawning (`thread::spawn`, `executor.spawn`) and futures (`docs/language-reference/src/concurrency.md`).

use super::Expect;
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{self, Executor, ExprId, ExprKind, Intrinsic, LocalKind};
use crate::datastructures::types::def::DefId;
use crate::passes::resolver::Binding;
use crate::utils::diag::Fix;
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::{TyId, TyKind};

/// The module of threads and executors (D232).
const STD_THREAD: &str = "std.thread";
use crate::passes::type_checker::Checker;
use crate::passes::type_checker::place::PlaceMut;

/// Whether `name` is one of the associated functions that consume a future: `Future::join`, `Future::cancel`.
pub(super) fn is_future_fn(name: &str) -> bool {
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
            let hint = "store the payload behind an owner (`?*T`)";
            self.report_inline_payload(t.place.span, "a lock cannot be taken on", hint);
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

    /// `thread::spawn { .. }` / `executor.spawn { .. }` (D232, `docs/language-reference/src/concurrency.md#spawning-threads`):
    /// runs the block concurrently (on a new thread, or on one of the executor's) and has the type `Future[T]` of its
    /// value. Loops and the unsafe context of the enclosing code do not extend into it.
    pub(super) fn check_spawn(
        &mut self,
        executor: Option<&ast::Expr>,
        keyword: Span,
        body: &ast::Block,
        ex: Expect,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let executor = match executor {
            Some(e) => self.check_executor(e, keyword, origin),
            None => {
                self.require_std_thread(Span::new(span.lo, keyword.hi));
                None
            }
        };
        let inner_ex = self.expect_component(ex, |k| match k {
            TyKind::Future(t) => Some(t),
            _ => None,
        });
        let loops = std::mem::take(&mut self.b.loops);
        let unsafe_depth = std::mem::replace(&mut self.b.unsafe_depth, 0);
        self.b.context_depth += 1;
        let v = self.check_block_with(body, inner_ex, true);
        self.b.context_depth -= 1;
        self.b.loops = loops;
        self.b.unsafe_depth = unsafe_depth;
        let t = self.ety_default(v);
        let t = if t == self.common.never { self.common.unit } else { t };
        let ty = self.types.intern(TyKind::Future(t));
        self.add_expr(ExprKind::Context { body: v, executor }, ty, span, origin)
    }

    /// Whether the name `thread` of the current module is the module `std.thread`.
    pub(super) fn names_std_thread(&self) -> bool {
        matches!(self.program.lookup(self.module, "thread"),
            Some(Binding::Module(m)) if self.program.module(m).name == STD_THREAD)
    }

    /// Reports `thread::spawn` (at `span`) in a module that does not import `std.thread`, with the fix.
    fn require_std_thread(&mut self, span: Span) {
        if self.names_std_thread() {
            return;
        }
        let d = self
            .err(span, "cannot find the module `thread`: it is not imported")
            .local_label(span, "`thread::spawn` starts a thread of the module `std.thread`")
            .note("`thread::spawn`, `thread::serial()` and `thread::pool(n)` belong to `std.thread`, which a `use` item imports")
            .fix(Fix::replace("import the module: `use std.thread`", Span::new(0, 0), "use std.thread\n"));
        self.emit(d);
    }

    /// The executor `e` of `e.spawn { .. }` (`keyword`: the span of `spawn`): a `std.thread::Serial` or `Pool`, or a
    /// link to one. Returns the expression reading its runtime handle; `None` after reporting another type.
    fn check_executor(&mut self, e: &ast::Expr, keyword: Span, origin: ast::NodeId) -> Option<Executor> {
        let v = self.check_expr(e, Expect::None);
        let ty = self.ety_default(v);
        let (place, target) = match self.kind_of(ty) {
            TyKind::Link { target, .. } => (self.add_expr(ExprKind::Deref(v), target, e.span, origin), target),
            _ => (v, ty),
        };
        let found = match self.kind_of(target) {
            TyKind::Struct { def, .. } => self.executor_kind(def).map(|serial| (def, serial)),
            _ => None,
        };
        let Some((def, serial)) = found else {
            if !self.is_error_or_never(ty) {
                let ts = self.ty_str(ty);
                let d = self
                    .err(keyword, format!("`spawn` after `.` needs an executor, found `{ts}`"))
                    .local_label(e.span, format!("this has type `{ts}`"))
                    .note("`e.spawn { .. }` runs the block on the threads of the executor `e`: a `thread::serial()` or a `thread::pool(n)`")
                    .hint("spawn a thread of its own with `thread::spawn { .. }`, or create an executor first");
                self.emit(d);
            }
            return None;
        };
        let (field, raw) = self.structs.get(&def).and_then(|s| s.fields.first()).map(|f| (f.def, f.ty))?;
        let handle = self.add_expr(ExprKind::Field { base: place, field: Some(field), index: 0 }, raw, e.span, origin);
        Some(Executor { handle, serial })
    }

    /// Whether the struct `def` is an executor of `std.thread`: `Some(true)` for `Serial`, `Some(false)` for `Pool`.
    fn executor_kind(&self, def: DefId) -> Option<bool> {
        let d = self.program.def(def);
        if self.program.module(d.module).name != STD_THREAD {
            return None;
        }
        match d.name.as_str() {
            "Serial" => Some(true),
            "Pool" => Some(false),
            _ => None,
        }
    }

    /// `Future::join(p)` (waits for the context and yields its value) and `Future::cancel(p)` (requests
    /// cancellation, waits for the context and discards its value): the only ways to consume a future
    /// (`docs/language-reference/src/concurrency.md#futures`). They are associated functions taking the future by value,
    /// since methods never consume their receiver.
    pub(super) fn call_future_fn(
        &mut self,
        name: &ast::Ident,
        args: &[ast::Arg],
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        if !is_future_fn(&name.name) {
            self.error_because(
                name.span,
                format!("no associated function `{}` on `Future`", name.name),
                "a future is consumed by `Future::join` or `Future::cancel`",
                "call `p->join()` to wait for the value, or `p->cancel()`",
            );
            return self.reject_call(args, span, origin);
        }
        let [ast::Arg { name: None, value }] = args else {
            self.error_hint(
                span,
                format!("`Future::{}` takes exactly one positional argument: the future", name.name),
                format!("write `Future::{}(p)`", name.name),
            );
            return self.reject_call(args, span, origin);
        };
        let p = self.check_expr(value, Expect::None);
        let pt = self.ety_default(p);
        match self.kind_of(pt) {
            TyKind::Future(inner) => self.future_intrinsic(&name.name, p, inner, span, origin),
            TyKind::Error => self.error_expr(span, origin),
            _ => {
                let ts = self.ty_str(pt);
                let msg = format!("mismatched types: expected a future `Future[T]`, found `{}`", ts);
                let d = self
                    .err(value.span, msg)
                    .note("`Future::join` and `Future::cancel` take the future of a `context` block")
                    .hint("pass the value of a `thread::spawn { .. }` expression");
                self.reject(d, origin)
            }
        }
    }

    /// `Future::join(p)` or `Future::cancel(p)` (`name`, one of [`is_future_fn`]) of the checked future `p`
    /// with the value type `inner`; also written `p->join()` (D101).
    pub(super) fn future_intrinsic(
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

    /// `thread::cancelled()`: whether cancellation of the running task has been requested (cooperative
    /// cancellation, `docs/language-reference/src/concurrency.md#cancellation`); always `false` outside of spawned
    /// code. `module` is the first segment of the path, `context` for the retired `thread::cancelled()` (reported
    /// with the fix).
    pub(super) fn call_cancelled(
        &mut self,
        module: &ast::Ident,
        name: &ast::Ident,
        args: &[ast::Arg],
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        if module.name == "context" {
            let d = self
                .err(module.span, "`thread::cancelled()` is now `thread::cancelled()`")
                .note("`context` blocks are replaced by `thread::spawn { .. }` (D232)")
                .fix(Fix::replace("write `thread`", module.span, "thread"));
            self.emit(d);
        }
        if name.name != "cancelled" {
            self.error_because(
                name.span,
                format!("no function `{}` in `context`", name.name),
                "`thread::cancelled()` tells a task whether it has been cancelled",
                "call `thread::cancelled()`",
            );
            return self.reject_call(args, span, origin);
        }
        if !args.is_empty() {
            self.error_hint(span, "`thread::cancelled` takes no arguments", "write `thread::cancelled()`");
            return self.reject_call(args, span, origin);
        }
        let ty = self.common.bool;
        self.add_expr(ExprKind::Intrinsic { kind: Intrinsic::Cancelled, args: vec![] }, ty, span, origin)
    }
}
