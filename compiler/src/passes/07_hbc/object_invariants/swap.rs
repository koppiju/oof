//! `swap` on two slots. `swap(a, b)` with `a, b: &mut P`, `P` a pointer or an optional pointer to a struct, exchanges
//! the contents of the two slots the links point to and runs no other code. The inference *follows* such a call:
//! [`super::scan`] treats it as a write through each link, and the window check executes it as a statement
//! (`Exec::swap` in [`super::window`]) instead of ending the window before it.
//!
//! A swap is not the four moves `x = move *a; y = move *b; *a = y; *b = x`: both links may point to one slot
//! (`swap(&mut v[i], &mut v[j])` with `i == j`), and then nothing happens, where the second move would find an
//! empty slot. So the call is not rewritten as `replace` is ([`super::lower`]); the window decides from where the
//! two slots lie.
//!
//! One function says which calls are followed ([`followed`]), from the types of the arguments and from what their
//! links were taken of. The scan, the window check and the question whether a body has to be executed at all
//! ([`Candidates::swaps_slots`](super::Candidates)) all ask it, so that none of them relies on another one
//! following a call it does not.

use super::pointee;
use super::scan::Links;
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{Callee, Local, LocalDecl, Operand, TerminatorKind};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::hbc::types::TypeRel;

/// The local an argument of `swap` is, and the type of the slot it links to, if that is a pointer or an optional
/// pointer to a struct.
fn slot_link(rel: &TypeRel, locals: &[LocalDecl], arg: &Operand) -> Option<(Local, TyId)> {
    let link = arg.place()?.whole_local()?;
    match rel.kind(locals[link.0 as usize].ty) {
        TyKind::Link { target, mutable: true, .. } if pointee(rel, *target).is_some() => Some((link, *target)),
        _ => None,
    }
}

/// The type of the slots that `swap(args)` exchanges, if the call is followed: both arguments are locals that hold
/// links to slots of one type. A link that was taken of an element is followed only where the window check knows
/// elements, in arrays of owners (`[*mut T]`); a swap of other elements keeps the treatment of an intrinsic that
/// is not followed.
pub(super) fn followed(rel: &TypeRel, locals: &[LocalDecl], links: &Links, args: &[Operand]) -> Option<TyId> {
    let [a, b] = args else { return None };
    let ((a, slot), (b, other)) = (slot_link(rel, locals, a)?, slot_link(rel, locals, b)?);
    let of_element = links.elements.contains(&a) || links.elements.contains(&b);
    let owner = matches!(rel.kind(slot), TyKind::Owner { .. });
    (slot == other && (owner || !of_element)).then_some(slot)
}

/// The arguments of the call if the terminator is a `swap`.
pub(super) fn swap_args(t: &TerminatorKind) -> Option<&[Operand]> {
    match t {
        TerminatorKind::Call { callee: Callee::Intrinsic { kind: Intrinsic::Swap, .. }, args, .. } => Some(args),
        _ => None,
    }
}
