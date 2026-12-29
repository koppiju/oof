//! Inner locks (D142, `docs/language-reference/src/concurrency.md#hierarchical-locks`): a `lock` block on places
//! inside a shared-mutable root, nested in a frame lock on the root (`lock root as frame f`).
//!
//! The block takes its locks in the side table of the root (runtime `oofrt_inner_*`). Each target is reached from
//! the binding it is named through by projections; where a projection reads the place it starts from — the length
//! and elements of a growable array, the target of an owner, the payload of an optional — the block first takes an
//! intention mark on that place ([`RtOpKind::InnerMark`]), so that no other thread can change it until the block
//! ends. Then it acquires all targets together ([`RtOpKind::InnerLock`]) and binds them; the scope's exit releases
//! the marks and locks ([`StatementKind::ReleaseInner`]).
//!
//! Index expressions are evaluated before the first mark: the block holds marks only while it reads the places
//! on the way to its targets. A place is identified in the table by its address range and its *depth* (the number
//! of projections from the root, with every implicit dereference made explicit), which tells a place from the
//! first field inside it that has the same range.
//!
//! Under a read or write lock of the root nothing can conflict (no inner lock in a read lock writes), and the inner
//! `lock` blocks are held views like on other storage.
//!
//! [`StatementKind::ReleaseInner`]: crate::datastructures::ir::mir::StatementKind::ReleaseInner

use std::collections::HashMap;

use super::Builder;
use crate::datastructures::ir::hir::{ExprId, ExprKind, LocalId, LockTarget};
use crate::datastructures::ir::mir::{
    InnerMode, InnerTarget, InstrId, Local, Operand, Place, Projection, RtKind, RtOpKind, Rvalue, StatementKind,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::TyKind;

/// A binding of a `lock` block through which inner locks are taken in the side table of a root.
#[derive(Debug, Clone)]
pub(crate) struct InnerFrame {
    /// the root (the target of the binding of the root's lock)
    pub root: Place,
    /// the depth of the binding's place in the root's ownership tree
    pub depth: u32,
    /// the acquisition of the root's frame lock
    pub frame: InstrId,
    /// what must come before the binding's place in the lock order when locks are taken inside of it
    pub beside: Beside,
}

/// The other targets of the block of an [`InnerFrame`] whose order the program text doesn't show (`hir::HeldBeside`).
#[derive(Debug, Clone)]
pub(crate) enum Beside {
    /// other roots
    Roots(Vec<Place>),
    /// other places of the same storage, with the indices in which each differs from the binding's
    Elements(Vec<(Place, Option<(Operand, Operand)>)>),
}

impl Builder<'_, '_> {
    /// The frame of the inner lock targets of a block, if they are taken in the side table of a root (their base
    /// is a binding under a frame lock).
    pub(super) fn table_frame(&self, targets: &[LockTarget]) -> Option<InnerFrame> {
        let base = targets.iter().find_map(|t| t.inner)?;
        self.locals.get(&base).and_then(|l| self.frames.get(l)).cloned()
    }

    /// The acquisition of the inner locks of a block in the scope `depth` (see the module documentation).
    pub(super) fn inner_lock_into(&mut self, depth: usize, frame: InnerFrame, targets: &[LockTarget], header: Span) {
        self.inner_order_check(&frame, targets, header);
        let mut indices = HashMap::new();
        // the indices of each target, from its base outwards
        let mut on_path = Vec::new();
        for t in targets {
            let mut path = Vec::new();
            self.evaluate_indices(t.place, &mut indices, &mut path);
            on_path.push(path);
        }
        let writes = targets.iter().any(|t| t.mutable || t.frame == Some(true));
        let mut marked: Vec<Place> = Vec::new();
        let mut acquired = Vec::new();
        let mut places = Vec::new();
        for t in targets {
            let place = self.at_span(header, |b| b.inner_place(t.place, &indices, &mut marked, writes, &frame));
            let mode = match (t.mutable, t.frame) {
                (true, _) => InnerMode::Write,
                (false, Some(w)) => InnerMode::Intention(w),
                (false, None) => InnerMode::Read,
            };
            acquired.push(InnerTarget { place: place.clone(), depth: self.inner_depth(&place, &frame), mode });
            places.push(place);
        }
        let names: Vec<String> = places.iter().map(|p| format!("`{}`", self.desc(p))).collect();
        let desc = format!("blocking: acquire the inner lock of {} (may wait for another thread)", names.join(", "));
        let op = RtOpKind::InnerLock { root: frame.root.clone(), targets: acquired, frame: frame.frame };
        self.explicit_rt(RtKind::LockAcquire, op, desc, header);
        self.scopes[depth].inner = Some((frame.root.clone(), frame.frame, places.clone()));
        for (t, p) in targets.iter().zip(places) {
            let l = self.declare(t.binding);
            self.lock_bindings.insert(l);
            // links derived from the binding must not outlive the block (`hbc::lock_links`)
            self.body.sync_bindings.insert(l, p.clone());
            let depth = self.inner_depth(&p, &frame);
            let beside = Beside::Elements(Vec::new());
            self.frames.insert(l, InnerFrame { root: frame.root.clone(), depth, frame: frame.frame, beside });
            self.at_span(header, |b| b.assign(Place::local(l), Rvalue::Link { mutable: t.mutable, place: p }));
        }
        for (opened, t) in targets.iter().enumerate().filter(|(_, t)| !t.beside.is_empty()) {
            let index = |target: usize, n: usize| Operand::Copy(Place::local(on_path[target][n]));
            let beside = t.beside.iter().map(|b| {
                let indices = b.index.map(|n| (index(b.target, n), index(opened, n)));
                (self.locked_through(targets[b.target].binding), indices)
            });
            let beside = Beside::Elements(beside.collect());
            self.set_beside(t.binding, beside);
        }
    }

    /// The place that the binding `l` of a `lock` block names.
    fn locked_through(&self, l: LocalId) -> Place {
        Place::local(self.locals[&l]).project(Projection::Deref)
    }

    /// Records what the frame binding `l` must come after when locks are taken inside of it.
    fn set_beside(&mut self, l: LocalId, beside: Beside) {
        let l = self.locals[&l];
        if let Some(f) = self.frames.get_mut(&l) {
            f.beside = beside;
        }
    }

    /// Records the other roots of a block on several roots for each of its frames.
    pub(super) fn record_roots_beside(&mut self, targets: &[LockTarget]) {
        for t in targets.iter().filter(|t| !t.beside.is_empty()) {
            let roots = t.beside.iter().map(|b| self.locked_through(targets[b.target].binding)).collect();
            self.set_beside(t.binding, Beside::Roots(roots));
        }
    }

    /// The deadlock checks `D` before a block takes locks inside the binding of `frame`: what the thread holds beside it
    /// comes before it.
    fn inner_order_check(&mut self, frame: &InnerFrame, targets: &[LockTarget], header: Span) {
        let Some(base) = targets.iter().find_map(|t| t.inner) else { return };
        let opened = self.locked_through(base);
        let name = |this: &Self, p: &Place| {
            let locked = this.body.sync_bindings.get(&p.local).cloned().unwrap_or_else(|| p.clone());
            format!("`{}`", this.locked_desc(&locked))
        };
        let desc = |this: &Self, beside: &[&Place]| {
            let beside: Vec<String> = beside.iter().map(|p| name(this, p)).collect();
            format!("lock order check: {}, which is locked further, must follow {}", name(this, &opened), beside.join(", "))
        };
        match &frame.beside {
            Beside::Roots(roots) if roots.is_empty() => {}
            Beside::Roots(roots) => {
                let desc = desc(self, &roots.iter().collect::<Vec<_>>());
                let op = RtOpKind::CheckOpenedRoot { opened: opened.clone(), beside: roots.clone() };
                self.at_span(header, |b| b.rt(RtKind::DeadlockCheck, op, desc));
            }
            Beside::Elements(places) => {
                for (beside, indices) in places {
                    let desc = desc(self, &[beside]);
                    let op =
                        RtOpKind::CheckOpenedElement { opened: opened.clone(), beside: beside.clone(), indices: indices.clone() };
                    self.at_span(header, |b| b.rt(RtKind::DeadlockCheck, op, desc));
                }
            }
        }
    }

    /// Evaluates the index expressions on the way to the place `e` into temporaries, outermost first, which are
    /// added to `path` as well.
    fn evaluate_indices(&mut self, e: ExprId, out: &mut HashMap<ExprId, Local>, path: &mut Vec<Local>) {
        match self.hir.expr(e).kind.clone() {
            ExprKind::Field { base, .. } | ExprKind::Unwrap(base) | ExprKind::Deref(base) => {
                self.evaluate_indices(base, out, path)
            }
            ExprKind::Index { base, index } => {
                self.evaluate_indices(base, out, path);
                let i = self.temp(self.tcx.typed.common.usize);
                self.expr_into(&Place::local(i), index);
                out.insert(index, i);
                path.push(i);
            }
            _ => {}
        }
    }

    /// The place of the inner lock target `e`, marking every place it reads on the way first (see the module
    /// documentation).
    fn inner_place(
        &mut self,
        e: ExprId,
        indices: &HashMap<ExprId, Local>,
        marked: &mut Vec<Place>,
        writes: bool,
        frame: &InnerFrame,
    ) -> Place {
        match self.hir.expr(e).kind.clone() {
            ExprKind::Field { base, index, .. } => {
                self.inner_place(base, indices, marked, writes, frame).project(Projection::Field(index))
            }
            ExprKind::Deref(x) => {
                if let ExprKind::Local(l) = self.hir.expr(x).kind {
                    return self.local_place(l).project(Projection::Deref);
                }
                let p = self.inner_place(x, indices, marked, writes, frame);
                self.inner_mark(&p, marked, writes, frame);
                p.project(Projection::Deref)
            }
            ExprKind::Unwrap(x) => {
                let p = self.inner_place(x, indices, marked, writes, frame);
                self.inner_mark(&p, marked, writes, frame);
                self.unwrap_place(p)
            }
            ExprKind::Index { base, index } => {
                let b = self.inner_place(base, indices, marked, writes, frame);
                if !matches!(self.place_kind(&b), Some(TyKind::Array { .. })) {
                    self.inner_mark(&b, marked, writes, frame);
                }
                let i = indices[&index];
                let len = self.temp(self.tcx.typed.common.usize);
                self.push(StatementKind::Assign(Place::local(len), Rvalue::Len(b.clone())));
                let desc = format!("bounds check: index into `{}`", self.desc(&b));
                self.bounds_check(i, len, desc);
                b.project(Projection::Index(i))
            }
            _ => self.place(e),
        }
    }

    /// The intention mark on the place `p`, which the block reads on the way to a target (once per block).
    fn inner_mark(&mut self, p: &Place, marked: &mut Vec<Place>, write: bool, frame: &InnerFrame) {
        if marked.contains(p) {
            return;
        }
        marked.push(p.clone());
        let depth = self.inner_depth(p, frame);
        let what = self.desc(p);
        let desc = format!("blocking: mark `{what}` on the way to an inner lock (may wait for another thread)");
        let op = RtOpKind::InnerMark { root: frame.root.clone(), place: p.clone(), depth, write, frame: frame.frame };
        let span = self.origin.span;
        self.explicit_rt(RtKind::LockAcquire, op, desc, span);
    }

    /// The depth of the place `p`, reached through the binding of a frame at the depth `frame.depth`, in the
    /// ownership tree of the root: the projections after the binding's dereference, implicit ones made explicit.
    fn inner_depth(&self, p: &Place, frame: &InnerFrame) -> u32 {
        let explicit = self.tcx.explicit_derefs(&self.body.locals, p);
        let base = self.frames.get(&p.local).map_or(frame.depth, |f| f.depth);
        base + explicit.projection.len().saturating_sub(1) as u32
    }
}
