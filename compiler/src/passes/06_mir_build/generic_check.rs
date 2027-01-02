//! Checking generic items at their definition: the errors of MIR construction that do not depend on the type
//! arguments are found on the check instances of the generic items
//! ([`monomorphization::check_instances`](crate::passes::monomorphization::check_instances)), whose type parameters
//! are left as [`TyKind::Param`](crate::datastructures::types::ty::TyKind::Param) types. So a generic item no code
//! instantiates is checked too, and its errors name the generic types (`Vector[T]`, `#own T`); the driver reports
//! each of them once, in place of the copies its instances report.
//!
//! A type parameter stands for any type, so an error found on a check instance is only reported if it does not
//! depend on what the parameters are:
//!
//! - *linearity* (values that must be consumed): a type parameter counts as a move type that may be destroyed
//!   implicitly, so only the types that are linear for every type argument are reported (`#own T`, `Future[T]`,
//!   structs with an explicit destructor); whether a value of type `T` must be consumed is left to the instances;
//! - *all other errors* (moves out of places, uses of moved or uninitialized places, the destructor rules for
//!   `self`, moves of fields a destructor reads): the bodies are checked twice, with the type parameters counted as
//!   move types and as copy types, and an error is reported only if both find it. An error that depends on whether
//!   `T` is copied (using a `T` twice, moving it out of a link) appears with move types only and is left to the
//!   instances, where the type argument decides; this also covers parameters bounded by `Copy`, whose bound a check
//!   instance does not see. The second pass only runs if the first finds an error, so programs without errors pay
//!   for one pass. Internal errors (constructs the lowering cannot handle on a type parameter) are never reported.
//!
//! Not checked here: the rule that a destructor whose values may be linked cannot unpack `self` (it depends on the
//! links the whole program creates), the errors of context lifting, and the static errors of hybrid borrow checking
//! (pass 7, which needs concrete layouts): the instances still report those.

use std::collections::HashSet;

use super::type_dependent_takes::type_dependent_takes;
use super::{Lowered, TyCx, elaborate, lift, lower, lower_all};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::ModuleId;
use crate::datastructures::types::generics::GenericItems;
use crate::datastructures::types::sigs::Typed;
use crate::passes::resolver::Program;
use crate::utils::cancel;
use crate::utils::diag::Diag;

/// The errors of the check instances of generic items (`program` and `typed` from `check_instances`) that hold for
/// every type argument (see the module documentation).
///
/// `generic`: the generic items they are made from. The result also contains the warnings of `type_dependent_takes`.
pub fn check_generic(program: &mut Program, typed: &mut Typed, generic: &GenericItems) -> Vec<Diag> {
    lift(program, typed);
    let tcx = TyCx::new(program, typed);
    let (lowered, errors) = lower_all(&tcx);
    let warnings: Vec<Diag> =
        lowered.iter().flat_map(|l| type_dependent_takes(&tcx, generic, l.def, &l.body)).collect();
    let Found { mut linearity, transfers } = check(&tcx, lowered, errors);
    if !transfers.is_empty() {
        let tcx = TyCx::new(program, typed).assuming_copy_params();
        let (lowered, errors) = lower_all(&tcx);
        let with_copies = check(&tcx, lowered, errors);
        let with_copies: HashSet<Key> = with_copies.transfers.iter().map(key).collect();
        linearity.extend(transfers.into_iter().filter(|d| with_copies.contains(&key(d))));
    }
    linearity.extend(warnings);
    linearity
}

/// The errors found on the check instances under one assumption about the type parameters.
struct Found {
    /// implicit destructions of linear values
    linearity: Vec<Diag>,
    /// all other errors of lowering and drop elaboration, internal errors excluded
    transfers: Vec<Diag>,
}

/// Elaborates the lowered bodies of `tcx.typed`, adding their errors to those of lowering (`transfers`).
fn check(tcx: &TyCx, lowered: Vec<Lowered>, mut transfers: Vec<Diag>) -> Found {
    transfers.extend(lower::moved_fields_read_by_destructors(tcx, lowered.iter().map(|l| (l.module, &l.body))));
    let unpacked = lower::structs_unpacked_by_destructor(tcx, lowered.iter().map(|l| &l.body));
    let mut linearity = Vec::new();
    for Lowered { module, mut body, mut sites, .. } in lowered {
        cancel::checkpoint();
        let elaborated = elaborate::elaborate(tcx, &unpacked, &mut body, &mut sites, module);
        transfers.extend(elaborated.diags);
        linearity.extend(elaborated.linearity);
    }
    transfers.retain(|d| !d.msg.starts_with("internal error"));
    Found { linearity, transfers }
}

/// Identifies an error across the two checks: its location and message.
type Key = (ModuleId, Span, String);

fn key(d: &Diag) -> Key {
    (d.module, d.span, d.msg.clone())
}
