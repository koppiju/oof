//! `lock` blocks, spawning (`thread::spawn`, `executor.spawn`) and futures (`docs/language-reference/src/concurrency.md`).

use super::Expect;
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{self, Executor, ExprId, ExprKind, Intrinsic, LocalKind};
use crate::passes::resolver::Binding;
use crate::utils::diag::Fix;
use crate::utils::items::{STD_THREAD, thread_executor};
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::{TyId, TyKind};

use crate::passes::type_checker::Checker;
use crate::passes::type_checker::place::{Change, PlaceMut};
use super::inner_locks::{HeldBinding, HeldBlock, HeldKind, InnerTarget, normalized};

/// Whether `name` is one of the associated functions that consume a future: `Future::join`, `Future::cancel`.
pub(super) fn is_future_fn(name: &str) -> bool {
    matches!(name, "join" | "cancel")
}

impl<'p> Checker<'p> {
    /// `lock p as v, mut q as w { .. }` (`docs/language-reference/src/concurrency.md#lock-blocks`): the targets are places
    /// (the only places where `sync` variables may be named); in the body, each binding stands for its place.
    pub(super) fn check_lock(
        &mut self,
        targets: &[ast::LockTarget],
        body: &ast::Block,
        ex: Expect,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let places: Vec<(ExprId, bool, Option<InnerTarget>)> =
            targets.iter().map(|t| self.check_lock_target(t)).collect();
        let spans: Vec<(ExprId, Span, Option<hir::LocalId>)> = places
            .iter()
            .zip(targets)
            .map(|((p, _, inner), t)| (*p, t.place.span, inner.as_ref().map(|i| i.base)))
            .collect();
        self.check_inner_block(&spans);
        self.b.push_scope();
        let mut out = Vec::new();
        let mut held = HeldBlock { header: self.lock_header(targets, span), bindings: Vec::new() };
        for (t, (p, sync, inner)) in targets.iter().zip(places) {
            let pt = self.ety_default(p);
            // the binding of a shared-mutable target links to its contents
            let pt = match self.kind_of(pt) {
                TyKind::Sync { inner, .. } => inner,
                _ => pt,
            };
            let ty = self.types.link(t.mutable, pt);
            let l = self.b.add_local(&t.binding.name, ty, false, LocalKind::Binding, t.binding.span);
            self.b.info_mut(l).lock_alias = true;
            self.declare_local(&t.binding.name, l, t.binding.span);
            let kind = match (&inner, sync) {
                (Some(i), _) => HeldKind::Inner { root: i.root, base: i.base },
                (None, true) if t.mutable => HeldKind::SyncWrite,
                (None, true) => HeldKind::SyncRead,
                (None, false) => HeldKind::View,
            };
            let text = self.source_text(t.place.span);
            held.bindings.push(HeldBinding { local: l, kind, place: p, text, mutable: t.mutable, frame: None });
            let inner = inner.map(|i| i.base);
            out.push(hir::LockTarget { binding: l, mutable: t.mutable, place: p, sync, inner, frame: None });
        }
        self.b.held_locks.push(held);
        let body = self.check_block(body, ex);
        let held = self.b.held_locks.pop().expect("the held block");
        for (t, h) in out.iter_mut().zip(&held.bindings) {
            t.frame = h.frame;
            match h.kind {
                HeldKind::Inner { root, .. } if h.frame.is_some() && !t.mutable => {
                    self.b.inner_frames.push((root, h.local))
                }
                HeldKind::SyncRead if h.frame == Some(true) => {
                    let mut frames = vec![h.local];
                    frames.extend(self.b.inner_frames.iter().filter(|(r, _)| *r == h.local).map(|(_, l)| *l));
                    self.check_frame_uses(body, &frames);
                }
                _ => {}
            }
        }
        if self.b.held_locks.is_empty() {
            self.b.inner_frames.clear();
        }
        self.check_distinct_targets(targets, &out);
        self.b.pop_scope();
        let ty = self.ety(body);
        self.add_expr(ExprKind::Lock { targets: out, body }, ty, span, origin)
    }

    /// Two targets of a `lock` block on shared-mutable storage must not name the same storage, unless the block
    /// only reads it through both: the storage is locked once, and a binding that writes it (directly or through
    /// inner locks) must be the only way to it inside the block. Targets that may be the same storage only at run
    /// time (through links) are checked there (`mir::RtOpKind::CheckDistinctLocks`).
    fn check_distinct_targets(&mut self, targets: &[ast::LockTarget], checked: &[hir::LockTarget]) {
        let writes = |t: &hir::LockTarget| t.mutable || t.frame.is_some();
        let named: Vec<(usize, String)> = (0..checked.len())
            .filter(|i| checked[*i].sync && self.names_storage(checked[*i].place))
            .map(|i| (i, normalized(&self.source_text(targets[i].place.span))))
            .collect();
        for (k, (j, text)) in named.iter().enumerate() {
            let written = |i: usize| writes(&checked[i]) || writes(&checked[*j]);
            let Some((i, _)) = named[..k].iter().find(|(i, other)| other == text && written(*i)) else { continue };
            let (first, second) = (&targets[*i], &targets[*j]);
            let d = self
                .err(second.place.span, format!("`{text}` is locked twice by this `lock` block, which may write it"))
                .local_label(first.place.span, format!("`{text}` is locked here as `{}`", first.binding.name))
                .local_label(second.place.span, format!("and here again as `{}`", second.binding.name))
                .note(format!(
                    "a `lock` block locks each storage once: `{}` and `{}` would be two bindings to the same storage, \
                     and writes through one would change what the other one reads",
                    first.binding.name, second.binding.name
                ))
                .hint(format!("lock `{text}` once and use one binding for it"));
            self.emit(d);
            return;
        }
    }

    /// Whether the place expression `e` names its storage by variables, fields and dereferences alone: two such
    /// expressions with the same text are the same storage.
    fn names_storage(&self, e: ExprId) -> bool {
        match &self.ex(e).kind {
            ExprKind::Local(_) | ExprKind::Static(_) => true,
            ExprKind::Deref(base) | ExprKind::Field { base, .. } => self.names_storage(*base),
            _ => false,
        }
    }

    /// The header `lock a as x, ..` of a `lock` block at `span` with the `targets`.
    fn lock_header(&self, targets: &[ast::LockTarget], span: Span) -> Span {
        let end = targets.iter().map(|t| t.binding.span.hi).max().unwrap_or(span.lo);
        Span::new(span.lo, end.max(span.lo))
    }

    /// The place of a `lock` target and whether it is shared-mutable storage. A mutable lock needs a mutable place
    /// or shared-mutable storage.
    fn check_lock_target(&mut self, t: &ast::LockTarget) -> (ExprId, bool, Option<InnerTarget>) {
        let saved = self.b.allow_sync;
        self.b.allow_sync = true;
        let p = self.check_expr(&t.place, Expect::None);
        self.b.allow_sync = saved;
        let p = self.sync_link_target(p);
        let sync = self.is_sync_place(p);
        let inner = if sync { None } else { self.inner_target(p) };
        if let Some(i) = &inner {
            self.check_inner_target(i, p, t.place.span, t.mutable);
            self.check_inner_part(i, p, t.place.span);
            if t.mutable {
                self.check_inner_write(i, p, t.place.span);
            }
        }
        // `lock m[k] as mut v` changes the element through `IndexMut` (false: that was reported)
        let indexed = !t.mutable || sync || inner.is_some() || self.make_index_mutable(p);
        match self.place_mut(p) {
            // an inner lock writes its place under its own lock (D142)
            _ if inner.is_some() || !indexed => {}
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
            Some(PlaceMut::Immutable(why)) if t.mutable && !sync => {
                self.report_immutable(p, t.place.span, Change::Other("cannot lock this place mutably"), &why);
            }
            _ if t.mutable && sync => {
                if let Some(read_only) = self.read_only_sync(p) {
                    self.report_read_only_sync(read_only, t.place.span, "cannot lock this place for writing");
                }
            }
            _ => {}
        }
        if !sync && self.is_inside_sync(p) {
            self.error_because(
                t.place.span,
                "a part of `sync` storage cannot be locked on its own",
                "the lock belongs to the whole `sync` variable",
                "lock the whole variable and access the part through the binding",
            );
        }
        if self.points_into_inline_payload(p) {
            let hint = "store the payload behind an owner (`?*T`)";
            self.report_inline_payload(t.place.span, "a lock cannot be taken on", hint);
        }
        (p, sync, inner)
    }

    /// The storage a `lock` target locks (D-2026-12-22b): the target of a link to shared storage (`&sync T`,
    /// `&mut sync T`, held by a variable or a field) rather than the link itself, so `lock l` is `lock *l`. A link
    /// variable is local to its task: locking it would exclude nothing.
    fn sync_link_target(&mut self, p: ExprId) -> ExprId {
        let t = self.ety(p);
        match self.kind_of(t) {
            TyKind::Link { target, .. } if matches!(self.kind_of(target), TyKind::Sync { .. }) => {
                self.deref_expr(p, target)
            }
            _ => p,
        }
    }

    /// Whether the place `e` is (a whole) shared-mutable storage: a `sync` variable or global, or the target of a
    /// link or owner of type `&sync T` / `*sync T`.
    pub(super) fn is_sync_place(&mut self, e: ExprId) -> bool {
        match self.ex(e).kind.clone() {
            ExprKind::Local(l) => self.b.local(l).sync,
            ExprKind::Static(d) => self.is_sync_static(d),
            _ => {
                let t = self.ety(e);
                matches!(self.kind_of(t), TyKind::Sync { .. })
            }
        }
    }

    /// `&x` / `&mut x` of the shared storage `place` (D244): `&sync T` lends it for read locks, `&mut sync T` also for
    /// write locks, which needs writable storage. The link itself is read-only: the capability is part of the target
    /// type (`TyKind::Sync`), so that no analysis takes a link to shared storage for an exclusive `&mut`. Where a
    /// `&mut sync T` is expected, `&x` is an error with the fix `&mut x`: writes stay visible at the call.
    pub(super) fn link_to_sync(
        &mut self,
        place: ExprId,
        mutable: bool,
        ex: Expect,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let t = self.ety_default(place);
        let inner = match self.kind_of(t) {
            TyKind::Sync { inner, .. } => inner,
            _ => t,
        };
        let expects_writable = ex.ty().is_some_and(|e| match self.kind_of(e) {
            TyKind::Link { target, .. } => matches!(self.kind_of(target), TyKind::Sync { writable: true, .. }),
            _ => false,
        });
        if mutable {
            if let Some(read_only) = self.read_only_sync(place) {
                self.report_read_only_sync(read_only, span, "cannot lend this shared storage for writing");
            }
        } else if expects_writable {
            let text = self.source_text(self.ex(place).span);
            let d = self
                .err(span, "this link lends the shared storage for reading only, but `&mut sync` is expected")
                .note("a function that writes shared storage takes `&mut sync T`, so that the call shows the write")
                .fix(Fix::replace(format!("lend it for writing: `&mut {text}`"), Span::new(span.lo + 1, span.lo + 1), "mut "));
            self.emit(d);
        }
        let target = self.types.intern(TyKind::Sync { writable: mutable || expects_writable, inner });
        let ty = self.types.link(false, target);
        self.add_expr(ExprKind::Link { mutable: false, place }, ty, span, origin)
    }

    /// If the shared storage `place` is read-only (reached through `&sync T` or `*sync T`), the link or owner that
    /// makes it so. Shared variables and globals are always writable.
    pub(super) fn read_only_sync(&mut self, place: ExprId) -> Option<ExprId> {
        let ExprKind::Deref(via) = self.ex(place).kind else { return None };
        let t = self.ety(place);
        matches!(self.kind_of(t), TyKind::Sync { writable: false, .. }).then_some(via)
    }

    /// Reports `msg` at `span` for a write access to shared storage through the read-only link or owner `via`, with
    /// the fix to make the parameter holding it writable (`&mut sync T`, `*mut sync T`).
    pub(super) fn report_read_only_sync(&mut self, via: ExprId, span: Span, msg: &str) {
        let ts = self.ty_str(self.ety(via));
        let mut d = self
            .err(span, format!("{msg}: it is reached through the read-only `{ts}`"))
            .local_label(self.ex(via).span, format!("this has the type `{ts}`, which only reads"))
            .note("`&sync T` lends shared storage for read locks (`lock x as v`); writing it needs `&mut sync T`");
        let param = match self.ex(via).kind {
            ExprKind::Local(l) => self.b.info(l).declared_ty.map(|ty| (l, ty)),
            _ => None,
        };
        let written = param.map(|(_, ty)| self.source_text(ty));
        match (param, written) {
            (Some((l, ty)), Some(text)) if text.starts_with('&') || text.starts_with('*') => {
                let name = self.b.local(l).name.clone();
                let writable = format!("{}mut {}", &text[..1], text[1..].trim_start());
                d = d
                    .local_label(ty, format!("the parameter `{name}` is declared here"))
                    .fix(Fix::replace(format!("take a writable link: `{writable} {name}`"), Span::new(ty.lo + 1, ty.lo + 1), "mut "));
            }
            _ => d = d.hint("reach the storage through a `&mut sync T` link or a `*mut sync T` owner"),
        }
        self.emit(d);
    }

    /// Whether the place `e` lies inside shared-mutable storage without being all of it (a field of a `sync`
    /// variable).
    fn is_inside_sync(&mut self, e: ExprId) -> bool {
        match self.ex(e).kind.clone() {
            ExprKind::Field { base, .. } | ExprKind::Index { base, .. } | ExprKind::Unwrap(base) => {
                self.is_sync_place(base) || self.is_inside_sync(base)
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
        // a task holds none of the locks of the code that starts it
        let held = std::mem::take(&mut self.b.held_locks);
        self.b.context_depth += 1;
        let v = self.check_block_with(body, inner_ex, true);
        self.b.context_depth -= 1;
        self.b.held_locks = held;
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
            TyKind::Struct { def, .. } => thread_executor(self.program, def).map(|serial| (def, serial)),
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
                    .note("`Future::join` and `Future::cancel` take the future of a spawned task")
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
                .err(module.span, format!("`context::{0}()` is now `thread::{0}()`", name.name))
                .note("`context` blocks are replaced by `thread::spawn { .. }`")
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
