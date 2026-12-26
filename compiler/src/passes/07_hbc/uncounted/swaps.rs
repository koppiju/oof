//! Swaps of two elements of one link container (`swap(&mut order[j - 1], &mut order[j])`, sorting an array of
//! links): see "Link containers" in the module documentation of `uncounted`.
//!
//! The two links to element slots exist only to name the slots: each is made once, as a link to an element of a
//! container, and the body uses it for nothing but the `swap` (besides its own counting and its end). The swap
//! exchanges the two values within the container, so their contributions stay in it: the container still holds
//! values of its class only, and they still leave only by `pop`. Such link creations are therefore no misuse of the
//! container.

use std::collections::{HashMap, HashSet};

use super::Containers;
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Body, Callee, Local, Operand, Place, Projection, RtOpKind, Rvalue, StatementKind, TerminatorKind,
};
use crate::passes::hbc::lifetime::rt_places;

/// The link variables that only name the two element slots of one container for a `swap` (module documentation).
/// Every `swap` a slot link is given to must exchange it with another slot link into the same container: one swap
/// with anything else (a slot of another array, a local) would move a value into or out of the container.
pub(super) fn swapped_slots(body: &Body, containers: &Containers) -> HashSet<Local> {
    let slots = slot_links(body, containers);
    let mut swapped = HashSet::new();
    let mut other = HashSet::new();
    for bb in &body.blocks {
        let TerminatorKind::Call { callee: Callee::Intrinsic { kind: Intrinsic::Swap, .. }, args, .. } =
            &bb.terminator.kind
        else {
            continue;
        };
        let named: Vec<Local> = args.iter().filter_map(whole_local).filter(|l| slots.contains_key(l)).collect();
        let within = match args.as_slice() {
            [a, b] => match (whole_local(a), whole_local(b)) {
                (Some(a), Some(b)) => a != b && slots.get(&a).is_some_and(|c| slots.get(&b) == Some(c)),
                _ => false,
            },
            _ => false,
        };
        if within { &mut swapped } else { &mut other }.extend(named);
    }
    swapped.retain(|l| !other.contains(l) && only_named_for_the_swap(body, *l));
    swapped
}

/// The link variables assigned exactly once, by a link to an element slot `c[i]` of a container `c`, with `c`.
fn slot_links(body: &Body, containers: &Containers) -> HashMap<Local, Local> {
    let mut assigned: HashMap<Local, usize> = HashMap::new();
    let mut slots = HashMap::new();
    for st in body.blocks.iter().flat_map(|bb| &bb.statements) {
        let StatementKind::Assign(dest, rv) = &st.kind else { continue };
        let Some(l) = dest.whole_local() else { continue };
        *assigned.entry(l).or_default() += 1;
        if let Rvalue::Link { place, .. } = rv
            && place.global.is_none()
            && containers.contains_key(&place.local)
            && matches!(place.projection.as_slice(), [Projection::Index(_) | Projection::ConstIndex(_)])
        {
            slots.insert(l, place.local);
        }
    }
    slots.retain(|l, _| assigned[l] == 1);
    slots
}

/// The whole local an operand reads.
fn whole_local(o: &Operand) -> Option<Local> {
    o.place().and_then(Place::whole_local)
}

/// Whether the body mentions the slot link `h` only where it is made, counted, ended and given to a `swap` (which
/// [`swapped_slots`] checks exchanges it with a slot of the same container).
fn only_named_for_the_swap(body: &Body, h: Local) -> bool {
    let names = |p: &Place| p.global.is_none() && p.uses_local(h);
    let reads = |o: &Operand| o.place().is_some_and(names);
    let whole = |p: &Place| p.whole_local() == Some(h);
    let statements = body.blocks.iter().flat_map(|bb| &bb.statements).all(|st| match &st.kind {
        StatementKind::Assign(dest, rv) => {
            let made = whole(dest) && matches!(rv, Rvalue::Link { .. });
            let mentioned = names(dest) || rv.operands().into_iter().any(reads) || rv.place().is_some_and(names);
            made || !mentioned
        }
        StatementKind::StorageLive(_)
        | StatementKind::StorageDead(_)
        | StatementKind::Nop
        | StatementKind::OverwriteEnd(_) => true,
        StatementKind::DestroyGroup { places, partial, .. } => {
            places.iter().all(|p| !names(p) || (whole(p) && partial.is_empty()))
        }
        StatementKind::Rt(op) => match &op.kind {
            RtOpKind::Retain { link } | RtOpKind::Release { link } => !names(link) || whole(link),
            RtOpKind::Expose { link, pointer } => !names(link) && !names(pointer),
            RtOpKind::CheckBounds { index: a, len: b } | RtOpKind::CheckMeasure { new: a, old: b } => {
                !reads(a) && !reads(b)
            }
            RtOpKind::FailAssumption { cond, .. } | RtOpKind::FailPrecondition { cond, .. } => *cond != h,
            kind => !rt_places(kind).into_iter().any(names) && op.test.as_ref().is_none_or(|t| !names(t)),
        },
        StatementKind::SetNone(p) | StatementKind::Drop(p) | StatementKind::EmptyObligation(p) => !names(p),
        StatementKind::CondObligation(c) => !c.places().into_iter().any(names),
        StatementKind::ReleaseLocks { targets } => !targets.iter().any(|(p, _)| names(p)),
        StatementKind::ReleaseInner { root, places, .. } => !names(root) && !places.iter().any(names),
    });
    let terminators = body.blocks.iter().all(|bb| match &bb.terminator.kind {
        TerminatorKind::Call { callee, args, destination, .. } => {
            let swap = matches!(callee, Callee::Intrinsic { kind: Intrinsic::Swap, .. });
            let indirect = matches!(callee, Callee::Indirect(o) if reads(o));
            let arg_ok = |o: &Operand| !reads(o) || (swap && whole_local(o) == Some(h));
            !indirect && !names(destination) && args.iter().all(arg_ok)
        }
        TerminatorKind::If { cond: o, .. }
        | TerminatorKind::Switch { value: o, .. }
        | TerminatorKind::PanicError { error: o, .. } => !reads(o),
        TerminatorKind::Goto(_) | TerminatorKind::Return | TerminatorKind::Panic(_) | TerminatorKind::Unreachable => {
            true
        }
    });
    statements && terminators
}
