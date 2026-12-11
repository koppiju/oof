//! Releases after the retains that follow them: the last step of hybrid borrow checking orders the count updates of
//! a block so that no link is released before the count updates directly after it.
//!
//! A link held in a local ends after its last use (`mir_build::last_use`). Where that use copies the link into
//! another place, the end comes between the copy and the count of the copy:
//!
//! ```text
//! _7 = copy _5;  DestroyGroup([_5]);  retain(_7);  call work(move _7)
//! ```
//!
//! In one thread this is harmless: no check runs between the release and the retain. With a root that other threads
//! may check (a `sync` object whose owner another task holds), the moment in which the target is uncounted is a
//! window for the lifetime check of the other thread: it could find the count zero and destroy the object that the
//! copy still links to. So every run of such ends and count updates is reordered, the retains (and exposures) first.
//!
//! *Soundness.* The reordered statements are count updates and destructions of values that only hold links (their
//! destruction releases those links and does nothing else). A retain reads only the link of its own place, which is
//! not one of the ended locals (a local ends after its last use), so it retains the same link before and after the
//! reordering; and between the first and the last statement of a run no observer of counts runs. Moving a release
//! later only makes a count higher meanwhile. The step runs after all analyses, so it changes no verdict.

use crate::datastructures::ir::mir::{Body, RtOpKind, Statement, StatementKind};
use crate::datastructures::types::def::DefId;
use crate::passes::mir_build::TyCx;
use crate::utils::fx_hash::FxHashMap;

/// Orders the count updates of every block of `bodies` (see the module documentation).
pub(crate) fn release_after_retains(tcx: &TyCx, bodies: &mut FxHashMap<DefId, Body>) {
    for body in bodies.values_mut() {
        let locals = &body.locals;
        // the destruction of locals that only hold links: it releases them and does nothing else
        let releases_links = |st: &Statement| match &st.kind {
            StatementKind::DestroyGroup { places, partial, check: None } => {
                partial.is_empty()
                    && places.iter().all(|p| {
                        p.whole_local().is_some_and(|l| tcx.destroys_only_links(locals[l.0 as usize].ty))
                    })
            }
            _ => false,
        };
        for bb in &mut body.blocks {
            reorder_runs(&mut bb.statements, &releases_links);
        }
    }
}

/// Puts the count updates of every run of count updates and ends (`is_end`) in `statements` before the ends of the
/// run, keeping the order among the count updates and among the ends.
fn reorder_runs(statements: &mut [Statement], is_end: &dyn Fn(&Statement) -> bool) {
    let mut start = 0;
    while start < statements.len() {
        let len = statements[start..].iter().take_while(|st| is_end(st) || is_count_update(st)).count();
        if len == 0 {
            start += 1;
            continue;
        }
        // a stable partition: the count updates first
        statements[start..start + len].sort_by_key(|st| !is_count_update(st));
        start += len;
    }
}

/// Whether the statement retains a link or records an exposed one (an update that only raises counts).
fn is_count_update(st: &Statement) -> bool {
    matches!(&st.kind, StatementKind::Rt(op) if op.test.is_none()
        && matches!(op.kind, RtOpKind::Retain { .. } | RtOpKind::Expose { .. }))
}
