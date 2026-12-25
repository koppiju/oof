//! The locals of a body that have one value: what a link in a local leads to is known only if nothing else can have
//! stored another link into it.

use crate::datastructures::ir::mir::{Body, Local, Place, Rvalue, StatementKind, TerminatorKind};
use crate::datastructures::span::Span;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};

/// The locals that are assigned exactly once, as a whole, and nowhere else written, with the value they are assigned.
/// The result of a call is an assignment too, and so is each branch of `if c { &mut a } else { f() }`, which all store
/// into one temporary. A local whose address is taken may change through the link. A single assignment in a loop stores a
/// new value in every round, computed in the same way.
pub(crate) struct SingleAssignments<'b> {
    values: FxHashMap<Local, (&'b Rvalue, Span)>,
    /// the locals that are written otherwise, or may be
    varying: FxHashSet<Local>,
}

impl<'b> SingleAssignments<'b> {
    pub(crate) fn new(body: &'b Body) -> SingleAssignments<'b> {
        let mut out = SingleAssignments { values: FxHashMap::default(), varying: body.addressed_locals() };
        // the parameters have the value the caller passes: an assignment is a second one
        let mut written: FxHashSet<Local> = body.args().collect();
        for block in &body.blocks {
            for s in &block.statements {
                match &s.kind {
                    StatementKind::Assign(dest, value) => {
                        out.write(dest, Some((value, s.origin.span)), &mut written);
                    }
                    StatementKind::SetNone(dest) => out.write(dest, None, &mut written),
                    _ => {}
                }
            }
            if let TerminatorKind::Call { destination, .. } = &block.terminator.kind {
                out.write(destination, None, &mut written);
            }
        }
        out
    }

    /// Records a write of `dest`: of `value` if it is known. `written`: the locals written before.
    fn write(&mut self, dest: &Place, value: Option<(&'b Rvalue, Span)>, written: &mut FxHashSet<Local>) {
        if dest.global.is_some() || dest.has_explicit_deref() {
            return;
        }
        let first = written.insert(dest.local);
        match value.filter(|_| first && dest.projection.is_empty()) {
            Some(value) => _ = self.values.insert(dest.local, value),
            None => _ = self.varying.insert(dest.local),
        }
    }

    /// The value of the single assignment of `l`, with its location.
    pub(crate) fn assignment(&self, l: Local) -> Option<(&'b Rvalue, Span)> {
        if self.varying.contains(&l) { None } else { self.values.get(&l).copied() }
    }

    /// The place that the link in `l` leads to, and whether the link is mutable, if its single assignment makes it.
    pub(crate) fn link(&self, l: Local) -> Option<(&'b Place, bool)> {
        match self.assignment(l)? {
            (Rvalue::Link { place, mutable }, _) => Some((place, *mutable)),
            _ => None,
        }
    }

    /// Whether `l` may be written other than by the assignment that [`Self::assignment`] gives; for a parameter,
    /// whether it is written at all.
    pub(crate) fn varies(&self, l: Local) -> bool {
        self.varying.contains(&l)
    }
}
