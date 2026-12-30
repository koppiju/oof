//! What values of a type give access to, by type alone: the frozen-variant duty compares writes with frozen enums by
//! type first ([`super`]), and judges the results of callees it does not know by the types of what they are given.

use std::collections::BTreeSet;

use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{Body, Callee, Operand, Place};
use crate::passes::hbc::lifetime::PinnedResults;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::FnSig;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::hbc::targets::address_taken;
use crate::passes::hbc::types::TypeRel;
use crate::utils::fx_hash::FxHashMap;

/// The types of the values a value of type `t` gives access to: its own, those stored in it, in the heap storage it
/// owns and behind the links, slices and raw pointers in it (transitively). `None` if a type on the way
/// hides what it gives access to: a type parameter or an external type. A function value gives access to nothing: it
/// is a plain pointer, since a closure never becomes a value (`passes::mir_build::closures`).
pub(super) fn reachable(rel: &TypeRel, t: TyId) -> Option<BTreeSet<TyId>> {
    let (seen, hidden) = walk(rel, t);
    (!hidden).then_some(seen)
}

/// The walk of [`reachable`], past the types that hide what they give access to (and whether it met one).
fn walk(rel: &TypeRel, t: TyId) -> (BTreeSet<TyId>, bool) {
    let mut hidden = false;
    let mut seen = BTreeSet::new();
    let mut work = vec![t];
    while let Some(t) = work.pop() {
        if !seen.insert(t) {
            continue;
        }
        match rel.kind(t) {
            TyKind::Unit
            | TyKind::Bool
            | TyKind::Char
            | TyKind::Int(_)
            | TyKind::Float(_)
            | TyKind::EnumSet(_)
            | TyKind::Never
            | TyKind::ConstValue(_)
            | TyKind::ConstExpr { .. }
            | TyKind::IntVar(_)
            | TyKind::FloatVar(_)
            | TyKind::Fn(_) => {}
            TyKind::Struct { .. }
            | TyKind::Enum { .. }
            | TyKind::Array { .. }
            | TyKind::Optional(_)
            | TyKind::Result { .. }
            | TyKind::Sync { .. } => work.extend(rel.tcx.children(t, false)),
            TyKind::Tuple(items) => work.extend(items.iter().copied()),
            TyKind::Owner { target, .. }
            | TyKind::Buffer(target)
            | TyKind::Future(target)
            | TyKind::Link { target, .. }
            | TyKind::Slice { elem: target, .. }
            | TyKind::Raw { target, .. } => work.push(*target),
            TyKind::Param { .. } | TyKind::Ext { .. } | TyKind::Error => hidden = true,
        }
    }
    (seen, hidden)
}

/// Whether a value of type `t` has variants with payloads: an enum, an optional or a result.
fn has_payload(rel: &TypeRel, t: TyId) -> bool {
    match rel.kind(t) {
        TyKind::Enum { .. } | TyKind::Optional(_) | TyKind::Result { .. } => true,
        TyKind::Unit
        | TyKind::Bool
        | TyKind::Char
        | TyKind::Int(_)
        | TyKind::Float(_)
        | TyKind::Struct { .. }
        | TyKind::Ext { .. }
        | TyKind::EnumSet(_)
        | TyKind::Array { .. }
        | TyKind::Tuple(_)
        | TyKind::Owner { .. }
        | TyKind::Buffer(_)
        | TyKind::Link { .. }
        | TyKind::Slice { .. }
        | TyKind::Raw { .. }
        | TyKind::Fn(_)
        | TyKind::Future(_)
        | TyKind::Sync { .. }
        | TyKind::Param { .. }
        | TyKind::ConstValue(_)
        | TyKind::ConstExpr { .. }
        | TyKind::Never
        | TyKind::IntVar(_)
        | TyKind::FloatVar(_)
        | TyKind::Error => false,
    }
}

/// The enum, optional and result types of every value the program may hold: those reachable from the types of the
/// locals of all bodies (what a value whose contents a type hides may be).
pub(super) fn enum_universe(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> BTreeSet<TyId> {
    let mut types: BTreeSet<TyId> = BTreeSet::new();
    for l in bodies.values().flat_map(|b| &b.locals) {
        if types.insert(l.ty) {
            types.extend(walk(rel, l.ty).0);
        }
    }
    types.into_iter().filter(|t| has_payload(rel, *t)).collect()
}

/// The types of the values a call gives its callee access to through its arguments (`None`: not known).
///
/// These are all a result may link into: a function cannot return a link into the payload of an enum that is not
/// reached through a parameter, such as a global (the check of its own body rejects it), and a function value captures
/// nothing ([`arguments_show_results`]).
fn given(rel: &TypeRel, body: &Body, args: &[Operand]) -> Option<BTreeSet<TyId>> {
    let mut out = BTreeSet::new();
    for p in args.iter().filter_map(Operand::place) {
        let ty = rel.place_ty(&body.locals, p)?;
        out.extend(reachable(rel, ty)?);
    }
    Some(out)
}

/// How the result of a call may link into the inline payload of an enum the call gives access to (in pin mode).
pub(crate) enum ResultPin {
    /// by the summary of the function ([`crate::passes::hbc::lifetime::PinnedResults`])
    Summary(DefId),
    /// by the types of what the call gives access to ([`unknown_result_pins`])
    Unknown,
    /// never
    Never,
}

/// How the result of a call of `callee` may pin, with the functions that have summaries in `pinned`.
pub(crate) fn result_pin(callee: &Callee, pinned: &PinnedResults) -> ResultPin {
    match callee {
        Callee::Fn(f) if pinned.by_fn.contains_key(f) => ResultPin::Summary(*f),
        // a function value, a function without a body
        Callee::Fn(_) | Callee::Indirect(_) => ResultPin::Unknown,
        // (the future: the task's result pins where it is joined)
        Callee::Spawn(_) => ResultPin::Never,
        Callee::Intrinsic { kind, .. } => match kind {
            // the task's result: it may link into what the task was given
            Intrinsic::Join => ResultPin::Unknown,
            // values moved out (the old value, the popped element) or no links at all: none links into a payload
            // of what the call is given
            Intrinsic::Println
            | Intrinsic::Print
            | Intrinsic::Replace
            | Intrinsic::Ignore
            | Intrinsic::Swap
            | Intrinsic::Len
            | Intrinsic::Push
            | Intrinsic::Pop
            | Intrinsic::Reserve
            | Intrinsic::Cancel
            | Intrinsic::Cancelled
            | Intrinsic::Unlinked
            | Intrinsic::Owns
            | Intrinsic::Unviewed
            | Intrinsic::Unlocked
            // (lowering replaces it by statements)
            | Intrinsic::InPlace(_)
            // (raw pointers and numbers, no links)
            | Intrinsic::Cix(_) => ResultPin::Never,
        },
    }
}

/// Whether a link to a value of one of the types `targets` (`None`: any type) may point into the inline payload of
/// a value of type `e`.
fn payload_holds(rel: &TypeRel, e: TyId, targets: &Option<BTreeSet<TyId>>) -> bool {
    has_payload(rel, e) && targets.as_ref().is_none_or(|ts| ts.iter().any(|t| *t != e && rel.inline_in(*t, e)))
}

/// The types of the links the result of a call stored at `destination` may carry (`None`: any type).
fn result_targets(rel: &TypeRel, body: &Body, destination: &Place) -> Option<BTreeSet<TyId>> {
    rel.carried_link_targets(rel.place_ty(&body.locals, destination)?)
}

/// Whether the arguments of a call through a function value tell what its result may link into, as [`given`] takes for
/// granted. So every function whose address is taken must have the parameters of its type and no others (a function
/// value captures nothing), and the types of its parameters must show the enums its summary names.
///
/// Only the enums of all parameters together are compared, because `given` joins the types of all arguments, and the call
/// freezes all of them behind each argument. A summary may name an enum behind another parameter than the one whose type
/// shows it: a result that links behind `a` or `b` depends on the enums of both.
pub(super) fn arguments_show_results(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>, pinned: &PinnedResults) -> bool {
    address_taken(bodies).iter().all(|f| {
        let (Some(body), Some(sig)) = (bodies.get(f), rel.tcx.typed.fns.get(f)) else { return true };
        let named = || pinned.by_fn[f].iter().flatten();
        body.arg_count == sig.params.len() && shown_by(rel, sig).is_none_or(|types| named().all(|e| types.contains(e)))
    })
}

/// The types of the values that the parameters of a function with the signature `sig` give access to (`None`: a type
/// hides some).
fn shown_by(rel: &TypeRel, sig: &FnSig) -> Option<BTreeSet<TyId>> {
    let shown: Option<Vec<BTreeSet<TyId>>> = sig.params.iter().map(|p| reachable(rel, p.ty)).collect();
    Some(shown?.into_iter().flatten().collect())
}

/// Whether the callee may have been given access to more than the arguments of the call show: a task where it is joined,
/// and a function value if function values are not judged by the arguments ([`PinnedResults::arguments_show_results`]).
pub(super) fn given_more_than_arguments(callee: &Callee, pinned: &PinnedResults) -> bool {
    match callee {
        Callee::Intrinsic { kind, .. } => *kind == Intrinsic::Join,
        Callee::Indirect(_) => !pinned.arguments_show_results,
        Callee::Fn(_) | Callee::Spawn(_) => false,
    }
}

/// Whether the result of a call whose callee is not known (a function value, a function without a body, the task
/// a future is joined with) may link into the inline payload of an enum the call gives access to: if
/// [`unknown_result_enums`] finds one.
pub(crate) fn unknown_result_pins(
    rel: &TypeRel,
    body: &Body,
    callee: &Callee,
    args: &[Operand],
    destination: &Place,
    pinned: &PinnedResults,
) -> bool {
    !unknown_result_enums(rel, body, callee, args, destination, pinned).is_empty()
}

/// The enum types whose variants the result of a call whose callee is not known may depend on: those reachable from
/// what it is given (all of the universe of `pinned` if that is not known, as for a task's result) whose payloads may
/// hold a target of the result inline. A result whose type carries no link to such a type (an owner of a new object
/// with links to other types only, say) depends on none.
pub(super) fn unknown_result_enums(
    rel: &TypeRel,
    body: &Body,
    callee: &Callee,
    args: &[Operand],
    destination: &Place,
    pinned: &PinnedResults,
) -> BTreeSet<TyId> {
    let targets = result_targets(rel, body, destination);
    if targets.as_ref().is_some_and(BTreeSet::is_empty) {
        return BTreeSet::new();
    }
    let told = if given_more_than_arguments(callee, pinned) { None } else { given(rel, body, args) };
    let reached = told.unwrap_or_else(|| pinned.universe.clone());
    reached.into_iter().filter(|e| payload_holds(rel, *e, &targets)).collect()
}
