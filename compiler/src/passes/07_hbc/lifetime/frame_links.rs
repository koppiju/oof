//! Which variables of a body may be linked at a point: the question of an analysis that wants to know a variable's
//! value from what the body does to it by name (the window check of `object_invariants`).
//!
//! **Rule.** A variable whose own storage a link, a slice or a raw pointer was taken of counts as linked at a point
//! unless every link value that may exist there is known to lead elsewhere. The link-flow analysis ([`LinkFlow`])
//! knows them all: a link value is in a holder or carrier of the body, whose set of targets names the variable
//! wherever the link may lead there (however it was copied: as the value of a block, a payload, a part of a tuple or
//! an array, the result of a call, a capture, a link lent to a task that was not joined yet), or it has escaped, and
//! the variable counts as linked from then on.
//!
//! *Soundness.* The storage of a variable changes by a statement that names the variable, or through a link into it. A
//! link into it is made by a statement of the body that names the variable. By the invariant of the analysis
//! each copy of it that is still in the body's holders and carriers has the variable among its targets, and every way
//! out of them is an [`Event::Escape`] that names it too. So where no holder has the variable among its targets and no
//! escape that names it lies on a way there, nothing but the body's own statements can change it. The analysis takes
//! some raw pointers for no access to their target, because of what is done with them ([`contained_pointers`]). Here
//! they count: an atomic operation or a foreign function may write through one.
//!
//! [`contained_pointers`]: super::link_flow

use std::collections::{BTreeMap, BTreeSet};

use super::link_flow::{Event, LinkFlow, Location, Pts, Tgt};
use crate::datastructures::ir::mir::{Body, Local, StatementKind};
use crate::passes::hbc::dataflow::{forward, same_on_all_edges};
use crate::passes::hbc::summaries::Summaries;
use crate::passes::hbc::types::TypeRel;

/// What an analysis asks about a body.
pub(crate) struct Asked<'a> {
    /// whether it asks about the variable
    pub variable: &'a dyn Fn(Local) -> bool,
    /// whether it asks which variables may be linked before the statement
    pub before: &'a dyn Fn(&StatementKind) -> bool,
}

/// The variables of a body that may be linked, by point.
#[derive(Debug, Clone, Default)]
pub(crate) struct FrameLinks {
    /// where every block starts
    at_block: Vec<BTreeSet<Local>>,
    /// before the statements that were asked about
    before: BTreeMap<Location, BTreeSet<Local>>,
}

impl FrameLinks {
    /// The variables of `body` among those `asked` about that may be linked where each block starts and before each
    /// statement asked about.
    pub(crate) fn of(rel: &TypeRel, body: &Body, summaries: &Summaries, asked: &Asked) -> FrameLinks {
        let flow = LinkFlow::new(rel, body, summaries).following_addresses();
        let addressed: BTreeSet<Local> = flow.addressed().iter().copied().filter(|l| (asked.variable)(*l)).collect();
        if addressed.is_empty() {
            return FrameLinks::everywhere(body, asked, &addressed);
        }
        let states = flow.solve();
        let escaped = escaped_before(&flow, &states);
        let linked = |s: &Pts, escaped: &BTreeSet<Local>| -> BTreeSet<Local> {
            let held = flow.linked_frames(s);
            addressed.iter().copied().filter(|l| escaped.contains(l) || held.contains(l)).collect()
        };
        // (a block that no path reaches keeps the answer that says nothing about it)
        let mut out = FrameLinks::everywhere(body, asked, &addressed);
        for (b, (state, escaped)) in states.into_iter().zip(escaped).enumerate() {
            let (Some(mut state), Some(mut escaped)) = (state, escaped) else { continue };
            out.at_block[b] = linked(&state, &escaped);
            for (k, st) in body.blocks[b].statements.iter().enumerate() {
                if let Some(before) = out.before.get_mut(&(b, k)) {
                    *before = linked(&state, &escaped);
                }
                flow.statement(&mut state, &st.kind, &mut |e| note_escape(&mut escaped, &e));
            }
        }
        out
    }

    /// The answer that is `linked` at every point of `body` that is `asked` about.
    fn everywhere(body: &Body, asked: &Asked, linked: &BTreeSet<Local>) -> FrameLinks {
        let mut out = FrameLinks { at_block: vec![linked.clone(); body.blocks.len()], before: BTreeMap::new() };
        for (b, bb) in body.blocks.iter().enumerate() {
            let points = bb.statements.iter().enumerate().filter(|(_, st)| (asked.before)(&st.kind));
            out.before.extend(points.map(|(k, _)| ((b, k), linked.clone())));
        }
        out
    }

    /// The variables that may be linked where block `b` starts.
    pub(crate) fn at_block(&self, b: usize) -> &BTreeSet<Local> {
        &self.at_block[b]
    }

    /// The variables that may be linked before a statement that was asked about.
    pub(crate) fn before(&self, at: Location) -> Option<&BTreeSet<Local>> {
        self.before.get(&at)
    }
}

/// For every block that is reached, the variables a link to which may have escaped before it starts.
fn escaped_before(flow: &LinkFlow, states: &[Option<Pts>]) -> Vec<Option<BTreeSet<Local>>> {
    let within: Vec<BTreeSet<Local>> = states
        .iter()
        .enumerate()
        .map(|(b, s)| {
            let mut escaped = BTreeSet::new();
            if let Some(mut s) = s.clone() {
                flow.block(b, &mut s, &mut |e| note_escape(&mut escaped, &e));
            }
            escaped
        })
        .collect();
    let join = |acc: &mut BTreeSet<Local>, new: &BTreeSet<Local>| {
        let before = acc.len();
        acc.extend(new);
        acc.len() != before
    };
    let transfer = |b: usize, before: &BTreeSet<Local>| {
        same_on_all_edges(flow.body, b, Some(before.union(&within[b]).copied().collect()))
    };
    forward(flow.body, BTreeSet::new(), &join, &transfer)
}

/// Adds the variables that the event says a link to escapes.
fn note_escape(escaped: &mut BTreeSet<Local>, e: &Event) {
    if let Event::Escape(targets, _) = e {
        escaped.extend(targets.iter().filter_map(|t| match t {
            Tgt::Local(l) => Some(*l),
            _ => None,
        }));
    }
}
