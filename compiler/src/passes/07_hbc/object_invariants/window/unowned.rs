//! Which variables hold a value of their own, one that no object owns.
//!
//! What a variable holds has no owner above it, and the proofs for destructions rest on that: no link that only an owner
//! may store ([`Candidate::Owned`]) can lead into it. That is true of a value that was made here or moved here. It is not
//! true of a *copy*, whose original still lies where it was. So a variable counts only if everything that fills it is
//! known to make a value or to move one ([`Window::holds_own_value`]).
//!
//! The copies there are:
//! - The receiver of a destructor that a destruction runs, on an error path too: the value still lies in the variable,
//!   field or element that is destroyed, below the objects that own it.
//! - What is read through a raw pointer or by an operation on raw memory: the storage keeps its bits.
//!
//! All other values are moved: the old value of an assignment, the parts of a value taken apart, the elements of an array
//! a loop consumes, the results of `replace` and of calls, arguments. The storage they leave is written again, or never
//! read, before anything else can reach it.

use super::*;
use crate::datastructures::ir::hir::Intrinsic;

impl Window<'_> {
    /// Whether what the variable holds at the start of a window is owned by no object.
    pub(super) fn holds_own_value(&self, l: Local) -> bool {
        self.own_values.get_or_init(|| own_values(self.rel, self.body)).contains(&l)
    }
}

/// The variables of the body that are only filled with values made or moved there.
fn own_values(rel: &TypeRel, body: &Body) -> BTreeSet<Local> {
    let mut own: BTreeSet<Local> = (0..body.locals.len()).map(|i| Local(i as u32)).collect();
    let owners = rel.tcx.destructor_owners();
    if owners.implicit_destructor_owner(body.owner).is_some() || owners.on_error_owner(body.owner).is_some() {
        own.remove(&Local(1));
    }
    for bb in &body.blocks {
        for st in &bb.statements {
            if let StatementKind::Assign(dest, value) = &st.kind
                && !gives_own_value(rel, body, value)
            {
                own.remove(&dest.local);
            }
        }
        if let TerminatorKind::Call { callee: Callee::Intrinsic { kind: Intrinsic::Cix(_), .. }, destination, .. } = &bb.terminator.kind {
            own.remove(&destination.local);
        }
    }
    own
}

/// Whether the value was made by the statement or moved out of storage that gives it up.
fn gives_own_value(rel: &TypeRel, body: &Body, value: &Rvalue) -> bool {
    let kept_behind = |o: &Operand| o.place().is_some_and(|p| goes_through_raw_pointer(rel, body, p));
    match value {
        Rvalue::Use(_) | Rvalue::Some(_) | Rvalue::New(_) | Rvalue::Aggregate(..) | Rvalue::Repeat(..) | Rvalue::Failure(..) => {
            !value.operands().into_iter().any(kept_behind)
        }
        Rvalue::NewBuffer => true,
        // (a cast may turn a raw pointer into an owner)
        Rvalue::Cast(..) => false,
        // numbers, and links, slices and addresses, which own nothing
        Rvalue::Link { .. }
        | Rvalue::RawAddr { .. }
        | Rvalue::SliceOf { .. }
        | Rvalue::Unary(..)
        | Rvalue::Binary(..)
        | Rvalue::UncheckedBinary(..)
        | Rvalue::Overflows(..)
        | Rvalue::Len(_)
        | Rvalue::IsSome(_)
        | Rvalue::Discriminant(_)
        | Rvalue::SizeOf(_) => true,
    }
}

/// Whether some step on the way to the place starts at a raw pointer (a field access dereferences it implicitly).
fn goes_through_raw_pointer(rel: &TypeRel, body: &Body, p: &Place) -> bool {
    (0..p.projection.len()).any(|k| {
        let base = Place { projection: p.projection[..k].to_vec(), ..p.clone() };
        // (the way through a variant of an enum has no type of its own)
        rel.place_ty(&body.locals, &base).is_some_and(|t| matches!(rel.kind(t), TyKind::Raw { .. }))
    })
}
