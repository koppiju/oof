//! What starts running without a call in the program: the one place that says so, for every analysis that follows the
//! calls of the program from its beginning.
//!
//! - `main`, or the functions the test driver runs (`@test`);
//! - the initializers of the globals (each is the body with the key of its global): before `main`, those of the `@tls`
//!   globals again on the thread of every task;
//! - the destructors of the values the globals hold, after `main` and at the end of every thread;
//! - the functions of the tasks, on their threads (`Typed::contexts`);
//! - the entry hooks, and what C code calls: the exported functions and those behind a pointer that stayed one
//!   ([`TypeRel::called_indirectly`]);
//! - every `pub` function: code that is not there yet may call it.

use std::collections::BTreeSet;

use super::types::TypeRel;
use crate::datastructures::ir::mir::Body;
use crate::datastructures::types::def::DefId;
use crate::utils::fx_hash::FxHashMap;

/// Whether `d` is the `main` function of the program.
pub(crate) fn is_main(rel: &TypeRel, d: DefId) -> bool {
    let program = rel.tcx.program;
    program.def(d).name == "main" && program.def(d).module == program.root
}

/// The functions and initializers that start running without a call by name in the program. `None` if it has no `main`
/// (a library that is checked without its users: every function may be called).
pub(crate) fn entry_points(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> Option<BTreeSet<DefId>> {
    let (program, typed) = (rel.tcx.program, rel.tcx.typed);
    if !bodies.keys().any(|d| is_main(rel, *d)) {
        return None;
    }
    let mut out: BTreeSet<DefId> = rel.called_indirectly(bodies).into_iter().collect();
    out.extend(bodies.keys().filter(|d| is_main(rel, **d) || program.def(**d).is_pub));
    out.extend(typed.tests.iter().chain(typed.contexts.keys()).chain(typed.statics.keys()));
    out.extend(typed.fns.iter().filter(|(_, sig)| sig.entry_hook).map(|(f, _)| *f));
    let globals = typed.statics.values().flat_map(|(ty, _)| rel.destructors(*ty));
    out.extend(globals);
    out.retain(|d| bodies.contains_key(d));
    Some(out)
}
