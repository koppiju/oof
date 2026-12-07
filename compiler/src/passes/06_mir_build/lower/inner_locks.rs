//! Inner locks (D142, `docs/language-reference/src/concurrency.md#hierarchical-locks`): a `lock` block on places
//! inside a shared-mutable root, nested in a frame lock on the root (a read lock whose inner locks write).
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
//! Under a root lock that is not a frame (no inner lock in it writes) or a write lock, nothing can conflict and the
//! inner `lock` blocks are held views like on other storage.
//!
//! [`StatementKind::ReleaseInner`]: crate::datastructures::ir::mir::StatementKind::ReleaseInner

use std::collections::HashMap;

use super::Builder;
use crate::datastructures::ir::hir::{ExprId, ExprKind, LockTarget};
use crate::datastructures::ir::mir::{
    InnerMode, InnerTarget, InstrId, Local, Place, Projection, RtKind, RtOpKind, Rvalue, StatementKind,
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
        let mut indices = HashMap::new();
        for t in targets {
            self.evaluate_indices(t.place, &mut indices);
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
            self.frames.insert(l, InnerFrame { root: frame.root.clone(), depth, frame: frame.frame });
            if t.mutable {
                self.carry_condition(l, &p);
            }
            self.at_span(header, |b| b.assign(Place::local(l), Rvalue::Link { mutable: t.mutable, place: p }));
        }
    }

    /// Evaluates the index expressions on the way to the place `e` into temporaries, outermost first.
    fn evaluate_indices(&mut self, e: ExprId, out: &mut HashMap<ExprId, Local>) {
        match self.hir.expr(e).kind.clone() {
            ExprKind::Field { base, .. } | ExprKind::Unwrap(base) | ExprKind::Deref(base) => {
                self.evaluate_indices(base, out)
            }
            ExprKind::Index { base, index } => {
                self.evaluate_indices(base, out);
                let i = self.temp(self.tcx.typed.common.usize);
                self.expr_into(&Place::local(i), index);
                out.insert(index, i);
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
