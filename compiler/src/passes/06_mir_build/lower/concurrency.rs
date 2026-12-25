//! Concurrency (`docs/language-reference/src/concurrency.md`): `lock` blocks, context starts, joins and cancellation.
//!
//! - A `lock` block registers a held view on every ordinary target (`a`) and acquires the reader-writer locks of all
//!   shared-mutable targets together (`K`), after the lock-order check `D` (a thread acquires locks only in the lock
//!   order, D45/D142). The views and locks are released at the exit of the block's scope.
//! - A context start ([`hir::ExprKind::Spawn`]) passes the captured locals to the lifted function: copies, moves, or
//!   links (`&x`, `&mut x`, `&sync x`). The start registers the context's view on every local passed by link for
//!   reading or writing (`a`, released when the future is joined) and checks the isolation (`T`) of the values the
//!   context may reach through them; both sites are part of the call ([`Spawn`]).
//! - `Future::join` / `Future::cancel` wait for the context, after the deadlock check `D`; the value of a cancelled
//!   context is destroyed at the end of the statement.

use super::Builder;
use super::scopes::{HeldView, ScopeKind};
use crate::datastructures::instrumentation::{ViewHolder, distinct_locks_operation};
use crate::datastructures::ir::hir::{self, Capture, CaptureMode, Executor, ExprId, Intrinsic, LockTarget};
use crate::datastructures::ir::mir::{
    Callee, LockMode, Operand, Place, Projection, RtKind, RtOpKind, Rvalue, Spawn, SpawnArg, TaskThread,
};
use super::inner_locks::InnerFrame;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};

impl Builder<'_, '_> {
    /// `lock` block: views on ordinary targets, locks on shared-mutable ones (see the module documentation); binds
    /// a link to every target.
    pub(super) fn lock_into(&mut self, dest: &Place, targets: &[LockTarget], body: ExprId) {
        let depth = self.push_scope(ScopeKind::Block);
        // D141: everything about the block is located at its header `lock a as x, b as y`
        let header = self.lock_header(targets);
        if let Some(frame) = self.table_frame(targets) {
            self.inner_lock_into(depth, frame, targets, header);
            self.expr_into(dest, body);
            self.pop_scope();
            return;
        }
        let written: Vec<ExprId> = targets.iter().map(|t| t.place).collect();
        let places: Vec<(Place, &LockTarget)> = self
            .places_together(&written, |this| targets.iter().map(|t| (this.lock_target(t, header), t)).collect());
        let locks: Vec<(Place, LockMode)> =
            places.iter().filter(|(_, t)| t.sync).map(|(p, t)| (p.clone(), lock_mode(t))).collect();
        let mut acquisition = None;
        if !locks.is_empty() {
            let names: Vec<String> = locks.iter().map(|(p, _)| format!("`{}`", self.locked_desc(p))).collect();
            let targets = locks.iter().map(|(p, _)| p.clone()).collect();
            let names = names.join(", ");
            self.at_span(header, |b| b.distinct_locks_check(&locks));
            let desc = format!("lock order check: the lock of {names} must follow the locks the thread holds");
            self.at_span(header, |b| b.rt(RtKind::DeadlockCheck, RtOpKind::CheckLockOrder { targets }, desc));
            let desc = format!("blocking: acquire the lock of {names} (may wait for another thread)");
            let id = self.explicit_rt(RtKind::LockAcquire, RtOpKind::AcquireLocks { targets: locks.clone() }, desc, header);
            self.scopes[depth].locks = locks;
            acquisition = Some(id);
        }
        for (p, t) in places {
            let l = self.declare(t.binding);
            let link = Rvalue::Link { mutable: t.mutable, place: p.clone() };
            self.at_span(header, |b| b.assign(Place::local(l), link));
            let mut registration = None;
            if !t.sync {
                let target = self.desc(&p);
                // the binding stays on the locked storage, a link on the way to it may be changed in the block
                let place = if self.may_be_relinked(&p) { Place::local(l).project(Projection::Deref) } else { p.clone() };
                let desc = format!("held view: register a view of `{target}`");
                let enter = RtOpKind::EnterView { place: place.clone(), mutable: t.mutable, holder: ViewHolder::Lock };
                let id = self.explicit_rt(RtKind::ViewRegistration, enter, desc, header);
                registration = Some(id);
                let held = format!("this `lock` block holds a view of `{target}` until it ends");
                self.sites.add_related(id, header, held);
                let mutable = t.mutable;
                let view = HeldView { place, written: p.clone(), of: target, mutable, span: header, arm: false };
                self.scopes[depth].views.push(view);
            }
            self.lock_bindings.insert(l);
            if t.sync {
                self.body.sync_bindings.insert(l, p.clone());
            }
            if let Some(frame) = acquisition.filter(|_| t.sync && lock_mode(t) == LockMode::Frame) {
                self.frames.insert(l, InnerFrame { root: Place::local(l).project(Projection::Deref), depth: 0, frame });
            }
            if let Some(id) = registration {
                self.body.lenders.insert(l, id);
            }
            if t.mutable {
                self.carry_condition(l, &p);
            }
        }
        self.expr_into(dest, body);
        self.pop_scope();
    }

    /// The place of the target `t` of a `lock` block. For shared-mutable storage it stays the same storage until the
    /// block ends, whatever the block (or a later target) does to the way there: the block releases the lock that it
    /// acquired. A new link to it, held by the scope of the block, replaces a way that may change.
    fn lock_target(&mut self, t: &LockTarget, header: Span) -> Place {
        let written = self.place(t.place);
        if !t.sync {
            return written;
        }
        let place = self.at_span(header, |b| b.saved_root(&written, t.mutable));
        if place != written {
            self.body.lock_links.insert(place.local, written);
        }
        place
    }

    /// The text of the locked place `p` as the program writes it ([`Self::lock_target`] may have replaced it).
    fn locked_desc(&self, p: &Place) -> String {
        self.desc(self.body.as_locked(p))
    }

    /// Whether `p` may be other storage when it is evaluated again: it is reached through a link, an owner or an
    /// array that can be changed, i.e. not only through the link in a temporary or in an immutable variable (the
    /// owner in such a variable can be moved out).
    pub(super) fn may_be_relinked(&self, p: &Place) -> bool {
        let p = self.tcx.explicit_derefs(&self.body.locals, p);
        let base = Place { projection: Vec::new(), ..p.clone() };
        let fixed_link = matches!(self.place_kind(&base), Some(TyKind::Link { .. }))
            && (self.in_temporary(&p) || p.global.is_none() && !self.body.local(p.local).mutable);
        p.projection.iter().skip(fixed_link.into()).any(|q| matches!(q, Projection::Deref))
    }

    /// The check `A` that the targets of a `lock` block on shared-mutable storage (`locks`) that may be the same
    /// storage are not, where one of the two is not only read: the runtime locks a root named twice once, so the
    /// two bindings would alias, one of them for writing. Storage named directly (a variable, or a field of one)
    /// differs from other storage named directly, and from storage of another type.
    fn distinct_locks_check(&mut self, locks: &[(Place, LockMode)]) {
        let named = |p: &Place| p.projection.iter().all(|x| matches!(x, Projection::Field(_)));
        let mut pairs = Vec::new();
        for (i, (p, mode)) in locks.iter().enumerate() {
            for (q, other) in &locks[..i] {
                let read_only = *mode == LockMode::Read && *other == LockMode::Read;
                let differ = named(p) && named(q) && p != q;
                if !read_only && !differ && self.shared_ty(p) == self.shared_ty(q) {
                    pairs.push((q.clone(), p.clone()));
                }
            }
        }
        if pairs.is_empty() {
            return;
        }
        let pair = |(a, b): &(Place, Place)| format!("`{}` and `{}`", self.locked_desc(a), self.locked_desc(b));
        let names: Vec<String> = pairs.iter().map(pair).collect();
        let desc = format!("access check: {}", distinct_locks_operation(&names));
        self.rt(RtKind::AccessCheck, RtOpKind::CheckDistinctLocks { pairs }, desc);
    }

    /// The type of the value in the shared-mutable storage at `p` (a `sync` variable, or the target of a link or
    /// owner of shared-mutable storage).
    fn shared_ty(&self, p: &Place) -> TyId {
        let ty = self.place_ty_id(p);
        match self.kind(ty) {
            TyKind::Sync { inner, .. } => *inner,
            _ => ty,
        }
    }

    /// The header `lock a as x, ..` of a `lock` block with the `targets`: from the keyword to the last binding.
    fn lock_header(&self, targets: &[LockTarget]) -> Span {
        let end = targets.iter().map(|t| self.hir.local(t.binding).span.hi).max().unwrap_or(self.origin.span.lo);
        Span::new(self.origin.span.lo, end.max(self.origin.span.lo))
    }

    /// The deadlock check `D` before a join or cancel (`what` names it).
    fn deadlock_check(&mut self, what: &str) {
        let desc = format!("deadlock check: `{what}` may wait");
        self.rt(RtKind::DeadlockCheck, RtOpKind::CheckNoLocksHeld, desc);
    }

    /// `Future::join(p)` / `Future::cancel(p)`: the deadlock check, then the wait. The value of a cancelled context
    /// goes to a temporary of the statement (destroyed at its end).
    pub(super) fn join_into(&mut self, dest: &Place, kind: Intrinsic, future: ExprId) {
        let p = self.operand(future);
        let what = if kind == Intrinsic::Cancel { "Future::cancel" } else { "Future::join" };
        self.deadlock_check(what);
        let callee = Callee::Intrinsic { kind, site: None };
        if kind == Intrinsic::Cancel {
            let value = match self.kind(self.ty(future)) {
                TyKind::Future(t) => *t,
                _ => self.tcx.typed.common.unit,
            };
            let t = Place::local(self.temp(value));
            self.emit_call(&t, callee, vec![p]);
        } else {
            self.emit_call(dest, callee, vec![p]);
        }
    }

    /// A context start: the arguments of the lifted function `func` and the sites of the start (see the module
    /// documentation).
    pub(super) fn spawn_into(&mut self, dest: &Place, func: DefId, captures: &[Capture], executor: Option<Executor>) {
        let params: Vec<TyId> = self.tcx.typed.fns[&func].params.iter().map(|p| p.ty).collect();
        let mut ops = Vec::new();
        let mut args = Vec::new();
        for (c, param_ty) in captures.iter().zip(params) {
            let place = self.local_place(c.local);
            let name = self.desc(&place);
            let ty = self.hir.local(c.local).ty;
            let op = match c.mode {
                // a copied link (to shared-mutable storage) is counted: the context may outlive the call that
                // starts it, so the copy goes through a temporary, whose store retains it (`l`), and the context
                // releases it as its parameter
                CaptureMode::Copy if self.tcx.has_link(ty) => {
                    let t = Place::local(self.temp(ty));
                    self.assign(t.clone(), Rvalue::Use(Operand::Copy(place)));
                    Operand::Move(t)
                }
                CaptureMode::Copy => Operand::Copy(place),
                CaptureMode::Move => self.move_or_copy(place, ty),
                CaptureMode::Read | CaptureMode::Write | CaptureMode::Sync => {
                    let t = Place::local(self.temp(param_ty));
                    self.assign(t.clone(), Rvalue::Link { mutable: c.mode == CaptureMode::Write, place });
                    Operand::Move(t)
                }
            };
            ops.push(op);
            let view = c.mode.holds_view().then(|| {
                let kind = if c.mode == CaptureMode::Write { "an exclusive" } else { "a shared" };
                let desc = format!("task view: {kind} view of `{name}` while the task runs");
                self.site(RtKind::ViewRegistration, desc)
            });
            let isolation = (c.mode != CaptureMode::Copy && c.mode != CaptureMode::Sync && self.may_reach_others(ty))
                .then(|| {
                    let desc = format!("isolation check: the task uses `{name}`");
                    self.site(RtKind::IsolationCheck, desc)
                });
            args.push(SpawnArg { mode: c.mode, view, isolation });
        }
        // the executor's handle is the last argument of the call (`Spawn::thread`)
        let thread = match executor {
            None => TaskThread::Own,
            Some(e) => {
                ops.push(self.operand(e.handle));
                if e.serial { TaskThread::Serial } else { TaskThread::Pool }
            }
        };
        self.emit_call(dest, Callee::Spawn(Box::new(Spawn { func, args, thread })), ops);
    }

    /// Whether a value of the type may be connected by links with other storage: it owns heap objects (which links
    /// may point into) or stores links.
    fn may_reach_others(&self, ty: TyId) -> bool {
        self.tcx.reaches(ty, true, &|k| {
            matches!(k, TyKind::Owner { .. } | TyKind::Buffer(_) | TyKind::Link { .. } | TyKind::Slice { .. })
        })
    }
}

/// The places on which a context holds views while it runs: the locals it uses by link for reading or writing.
pub(crate) fn view_captures(e: &hir::ExprKind) -> impl Iterator<Item = &Capture> {
    let captures: &[Capture] = match e {
        hir::ExprKind::Spawn { captures, .. } => captures,
        _ => &[],
    };
    captures.iter().filter(|c| c.mode.holds_view())
}

/// The mode in which the `lock` target `t` on shared-mutable storage holds its root's lock: a read lock whose inner
/// locks write is a frame (D142).
pub(super) fn lock_mode(t: &LockTarget) -> LockMode {
    match (t.mutable, t.frame) {
        (false, Some(true)) => LockMode::Frame,
        (mutable, _) => LockMode::of(mutable),
    }
}
