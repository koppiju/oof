//! The entries of the termination inference (`report::termination`): the loops and recursions of a body that are
//! not proven to end, its other sites (calls through pointers, of `@diverges` functions, waits for locks), its waits
//! for input, and the calls of functions outside of the call tree that are not proven to halt.

use super::super::tree::CallTree;
use super::{Context, Entry, Group};
use crate::datastructures::ir::mir::{Callee, TerminatorKind};
use crate::datastructures::types::def::DefId;
use crate::utils::items::item_path;

/// The entries of `f`.
pub(super) fn of_function(cx: &Context, tree: &CallTree, f: DefId) -> Vec<Entry> {
    let mut out = Vec::new();
    for site in cx.termination.own(f) {
        let callee = site.callee.map(|g| item_path(cx.program, g));
        let (what, why, hint) = site.explained(callee.as_deref());
        let (group, kind) = match site.waits_for_input() {
            true => (Group::Input, "input"),
            false => (Group::Halting, "halting"),
        };
        out.push(Entry { why: Some(why.into()), ..Entry::new(group, kind, f, site.span, what).with_hint(hint) });
    }
    for bb in &cx.bodies[&f].blocks {
        let TerminatorKind::Call { callee: Callee::Fn(g), .. } = &bb.terminator.kind else { continue };
        if tree.contains(*g) || !cx.bodies.contains_key(g) || cx.termination.proven(*g) {
            continue;
        }
        let what = format!("calls `{}`, which is not proven to halt", item_path(cx.program, *g));
        let hint = "`oofc build --report=termination` shows why";
        out.push(Entry::new(Group::Halting, "callee", f, bb.terminator.origin.span, what).with_hint(hint));
    }
    out
}
