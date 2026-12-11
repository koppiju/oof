//! *Readers only*: the isolation check (`T`) of a context start that lends a local for reading, where only other
//! readers of the same local may link into what it owns.
//!
//! The runtime check of such a start does not count the links of running tasks that hold a shared view on the
//! value (`oofrt_iso_finish`, `oofrt_is_read_by_tasks`). If the region analysis finds that every holder that may
//! link into the objects the local owns is a future holder labelled with the local's own region
//! (`Regions::only_lent`), and no context start that may run before this one lends the local other than for
//! reading ([`Writers`]), every such link was created by a context that reads the local and ends before its future
//! is joined (`LinkFlow::lend`, a context bounded by its join). When the check runs, either one of those contexts
//! has not been joined yet: then it holds a shared view on the local, and the check does not count links from
//! outside; or all of them have been joined, and no link into the objects exists. Either way the count part of the
//! check passes; the other part, links stored in the value, is judged by its type as before.
//!
//! A writer is excluded because the future of a context that writes the local is labelled like that of a reader:
//! while it runs, its links would be counted.

use std::collections::{BTreeSet, HashMap};

use crate::datastructures::ir::hir::CaptureMode;
use crate::datastructures::ir::mir::{Body, Callee, Local, Operand, Rvalue, StatementKind, TerminatorKind};
use super::super::dataflow::reachable_from;
use super::super::types::TypeRel;

/// The context starts of a body that lend a local other than for reading (by a mutable link, as `sync` storage, or
/// moved), by the block they end.
pub(super) struct Writers {
    /// `None` if an argument of such a start does not show which local it lends: then any local may be written
    starts: Option<Vec<(usize, BTreeSet<Local>)>>,
    /// per start of `starts`, the blocks reachable from its end
    reach: HashMap<usize, Vec<bool>>,
}

impl Writers {
    pub(super) fn of(rel: &TypeRel, body: &Body) -> Writers {
        let mut starts = Some(Vec::new());
        for (b, bb) in body.blocks.iter().enumerate() {
            if let TerminatorKind::Call { callee: Callee::Spawn(s), args, .. } = &bb.terminator.kind {
                let written = s.args.iter().zip(args).filter(|(a, _)| a.mode != CaptureMode::Read);
                let lent: Option<Vec<Vec<Local>>> = written.map(|(_, op)| lent_locals(rel, body, op)).collect();
                let lent: Option<BTreeSet<Local>> = lent.map(|v| v.into_iter().flatten().collect());
                match (lent, starts.as_mut()) {
                    (Some(l), Some(out)) if !l.is_empty() => out.push((b, l)),
                    (Some(_), _) => {}
                    (None, _) => starts = None,
                }
            }
        }
        let reach = reachable_from(body, starts.iter().flatten().map(|(b, _)| *b));
        Writers { starts, reach }
    }

    /// Whether a start that lends `x` other than for reading may run before the start that ends block `at` (or is
    /// that start).
    pub(super) fn may_precede(&self, x: Local, at: usize) -> bool {
        let Some(starts) = &self.starts else { return true };
        starts.iter().any(|(w, lent)| lent.contains(&x) && (*w == at || self.reach[w][at]))
    }
}

/// The locals whose storage the argument `op` of a context start gives the context: a variable that holds no link
/// itself, the base locals of every place a temporary argument is assigned a link to. `None` where this does not
/// show (a variable holding a link, a temporary assigned anything else).
fn lent_locals(rel: &TypeRel, body: &Body, op: &Operand) -> Option<Vec<Local>> {
    let t = op.place()?.whole_local()?;
    if body.local(t).name.is_some() {
        return (!rel.is_linkish(body.local(t).ty)).then(|| vec![t]);
    }
    let assigned = body.blocks.iter().flat_map(|bb| &bb.statements).filter_map(|st| match &st.kind {
        StatementKind::Assign(d, rv) if d.local == t => Some(rv),
        _ => None,
    });
    assigned
        .map(|rv| match rv {
            Rvalue::Link { place, .. } if place.global.is_none() => Some(place.local),
            _ => None,
        })
        .collect()
}
