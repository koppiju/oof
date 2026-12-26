//! What a call of a function without a body may run: the one place that says so.
//!
//! Foreign code runs functions of the program only during a foreign call, on the thread of the call, and only through
//! function pointers it was given (`unsafe.md`, obligation 11). It knows nothing of the types of the program, so such
//! a call may run every function of [`TypeRel::called_indirectly`], like a call through a pointer that is not known.

use super::types::TypeRel;
use crate::datastructures::types::def::DefId;

/// The functions declared by the library that may call back: `exit` runs the handlers registered with `atexit`. (That
/// the others do not is checked by hand; `library_externs_that_may_call_back` in `tests/liboof.rs` lists them.)
const CALLING_BACK: [&str; 1] = ["exit"];

/// Whether `f` is a foreign function that may call functions of the program. A `@noescape` function promises not to, and
/// of those the library declares only [`CALLING_BACK`] do.
pub(crate) fn may_call_back(rel: &TypeRel, f: DefId) -> bool {
    let quiet_in_library = || {
        let def = rel.tcx.program.def(f);
        rel.tcx.program.module(def.module).is_library() && !CALLING_BACK.contains(&def.name.as_str())
    };
    rel.tcx.typed.fns.get(&f).is_some_and(|sig| sig.is_extern && !sig.noescape) && !quiet_in_library()
}
