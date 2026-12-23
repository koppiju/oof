//! The entries of the calls of a body into functions outside of the call tree (the library's, or every callee with
//! `--own`): what the callee may do, by the summaries of the capabilities over the whole program. Inside the tree,
//! the callee's own entries say it.

use super::super::tree::{CallTree, is_library};
use super::{Context, Entry, Group};
use crate::datastructures::ir::mir::{Callee, TerminatorKind};
use crate::datastructures::types::def::DefId;
use crate::passes::report::capabilities::sites::At;
use crate::utils::items::item_path;

/// The entries of the calls of `f` that leave the call tree.
pub(super) fn of_function(cx: &Context, tree: &CallTree, f: DefId) -> Vec<Entry> {
    let mut out = Vec::new();
    for (block, bb) in cx.bodies[&f].blocks.iter().enumerate() {
        let TerminatorKind::Call { callee: Callee::Fn(g), .. } = &bb.terminator.kind else { continue };
        if tree.contains(*g) || !cx.bodies.contains_key(g) {
            continue;
        }
        let name = item_path(cx.program, *g);
        let span = bb.terminator.origin.span;
        let at = Some(At { block, statement: None });
        let hint = match is_library(cx.program, *g) {
            true => format!("`{name}` is a library function: its documentation says when it panics or waits"),
            false => format!("`oofc check-fn` on `{name}` (or without `--own`) lists what can go wrong inside"),
        };
        if cx.may_panic.contains_key(g) {
            let what = format!("calls `{name}`, which may panic");
            out.push(Entry { at, ..Entry::new(Group::Panics, "callee", f, span, what).with_hint(hint.clone()) });
        }
        if cx.may_wait.contains_key(g) {
            let what = format!("calls `{name}`, which may wait for another thread");
            out.push(Entry::new(Group::Waits, "callee", f, span, what).with_hint(hint));
        }
    }
    out
}
