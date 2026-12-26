//! What the thread of a started task runs: the one place that says so, for every analysis that follows a context start
//! ([`Callee::Spawn`](crate::datastructures::ir::mir::Callee::Spawn)) into the started code.
//!
//! The runtime wraps the function of a task in the hooks of its thread (`oofrt_thread_hooks`): first the initializers of
//! the `@tls` globals, at the end the destructors of the values these globals hold then. It runs all of them for every
//! task, whether the task names the globals or not, also for the tasks of an executor, and before the join of the task
//! returns. They run beside the starting thread and beside other tasks just like the body of the task.
//!
//! What the task owns itself (the values moved into it and its locals) is destroyed in its body, where the analyses see
//! the destructions; its result belongs to the code that joins it.

use std::collections::BTreeSet;

use super::types::TypeRel;
use crate::datastructures::types::def::DefId;

/// The functions that the thread of every task runs besides the task: the initializers of all `@tls` globals (each is
/// the body with the key of its global) and the destructors of their values.
pub(crate) fn around_tasks(rel: &TypeRel) -> BTreeSet<DefId> {
    rel.tcx.typed.tls_statics.iter().flat_map(|g| around_tasks_for(rel, *g)).collect()
}

/// The part of [`around_tasks`] that is due to the `@tls` global `g`: its initializer (the body with the key `g`) and the
/// destructors of its value.
pub(crate) fn around_tasks_for(rel: &TypeRel, g: DefId) -> BTreeSet<DefId> {
    rel.destructors(rel.tcx.static_ty(g)).into_iter().chain([g]).collect()
}

/// The functions that the thread of a task runs when the context `func` is started: `func` itself and what runs
/// [around](around_tasks) it. These are the entry points; what they call is up to the caller.
pub(crate) fn task_code(rel: &TypeRel, func: DefId) -> BTreeSet<DefId> {
    let mut out = around_tasks(rel);
    out.insert(func);
    out
}
