//! The views of `lock` blocks and arms that a body holds at a point: which registrations are open. Two arms that match the
//! same place one after another have registrations of their own.

use crate::datastructures::ir::mir::{InstrId, Place, RtOpKind, Statement, StatementKind};

/// A view of a `lock` block or an arm that the body holds: its registration and what its release names.
#[derive(Debug, Clone, PartialEq)]
pub(crate) struct OpenView {
    pub id: InstrId,
    pub place: Place,
    pub mutable: bool,
}

/// Updates the views `open` that the body holds before the statement `s` to those after it. A release ends the
/// innermost view of its place.
pub(crate) fn step_views(s: &Statement, open: &mut Vec<OpenView>) {
    let StatementKind::Rt(op) = &s.kind else { return };
    match &op.kind {
        RtOpKind::EnterView { place, mutable, .. } => {
            open.push(OpenView { id: op.id, place: place.clone(), mutable: *mutable });
        }
        RtOpKind::ExitView { place, mutable, .. } => {
            if let Some(i) = open.iter().rposition(|v| v.place == *place && v.mutable == *mutable) {
                open.remove(i);
            }
        }
        _ => {}
    }
}
