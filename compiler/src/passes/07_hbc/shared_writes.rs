//! Functions that may write through shared links.
//!
//! A shared link (`&T`) or slice (`[]T`) does not let safe code change its target. Unsafe code can: it may cast a
//! shared link to a raw pointer and that to a `#mut` pointer, and write through it, as std's `Atomic` does to store
//! into a value that every thread reaches only by shared links. The analyses that keep facts about a local across
//! the calls its shared links are given to (conditions, integer ranges, loop versioning, the recursion bounds of the
//! stack plan, the in-place obligation) ask whether such a write may happen while a function runs
//! ([`SharedWrites`]).
//!
//! **Rule.** A function is a *writer* if
//!
//! - its body turns read access into write access: it casts a value that cannot write (a shared link or slice, a `#T`
//!   pointer, an integer other than a constant) to a `#mut` pointer (`p as #mut T`), or takes a `#mut` raw address of a
//!   place reached through a shared link, slice or `#T` pointer ([`gains_write_access`]); or
//! - some function of the program does that, and the body lets a pointer go where this analysis does not follow it:
//!   it casts a link or slice to a raw pointer (which may be stored, sent to another thread and cast there), calls
//!   through a function pointer, or destroys a value whose destructors are not known ([`escapes`]); or
//! - it calls a writer, starts a context that runs one, or destroys a value one of whose destructors is one.
//!
//! In a writer, every local that a link or slice is taken of may change through it ([`SharedWrites::writable`]); in
//! any other function only those that a `mut` link, a `mut` slice or a raw address is taken of
//! ([`Body::writable_through_links`]).
//!
//! *Soundness.* A link to a local of `f` exists only while `f` runs, and only code that `f` runs can use it: its
//! callees, the destructors it runs and the contexts it starts. `sync` storage, the only storage other threads
//! share, cannot hold links. That code writes through a shared link only after a cast or raw address that gains
//! write access, in its own body or after the link went somewhere this analysis does not follow (as a raw pointer,
//! or to an unknown function); both make `f` a writer. Foreign functions are trusted not to write through a `#T`
//! pointer (the contract of a `#T` parameter), and no intrinsic writes through a shared link.
//!
//! The rule is per function, not per link: a writer counts every linked local as writable, also those whose links
//! reach none of the casts. Programs without such casts (std's `Atomic` is the usual one) are unaffected.

use super::summaries::callees;
use super::types::TypeRel;
use crate::datastructures::ir::mir::{
    Body, Callee, Const, Local, Operand, Place, Projection, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyKind;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};

/// The functions that may write through shared links while they run (see the module documentation).
#[derive(Debug, Clone, Default)]
pub(crate) struct SharedWrites {
    /// the writers
    writers: FxHashSet<DefId>,
    /// whether some function of the program gains write access from a value that cannot write
    any: bool,
}

impl SharedWrites {
    /// The writers among the functions with `bodies`: the fixpoint of the rule over the call graph.
    pub fn of_program(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> SharedWrites {
        let any = bodies.values().any(|b| gains_write_access(rel, b));
        let mut writers: FxHashSet<DefId> = bodies
            .iter()
            .filter(|(_, b)| gains_write_access(rel, b) || (any && escapes(rel, b)))
            .map(|(d, _)| *d)
            .collect();
        let edges: Vec<(DefId, Vec<DefId>)> = bodies.iter().map(|(d, b)| (*d, called(rel, b))).collect();
        loop {
            let before = writers.len();
            for (caller, called) in &edges {
                if !writers.contains(caller) && called.iter().any(|f| writers.contains(f)) {
                    writers.insert(*caller);
                }
            }
            if writers.len() == before {
                return SharedWrites { writers, any };
            }
        }
    }

    /// Whether a shared link may be written through while `f` runs.
    pub fn may_write(&self, f: DefId) -> bool {
        self.writers.contains(&f)
    }

    /// Whether the call `callee` may write through the shared links it is given: a writer, a context running one,
    /// or an unknown function (through a pointer) in a program that gains write access somewhere.
    pub fn call_may_write(&self, callee: &Callee) -> bool {
        match callee {
            Callee::Fn(f) => self.may_write(*f),
            Callee::Spawn(s) => self.may_write(s.func),
            Callee::Indirect(_) => self.any,
            Callee::Intrinsic { .. } => false,
        }
    }

    /// The locals of `body` that may change through links without an assignment naming them: in a writer, every
    /// local a link, slice or raw address is taken of; otherwise those of [`Body::writable_through_links`].
    pub fn writable(&self, body: &Body) -> FxHashSet<Local> {
        match self.may_write(body.owner) {
            true => body.addressed_locals(),
            false => body.writable_through_links(),
        }
    }
}

/// The functions a body runs: its callees and the destructors it runs ([`callees`]), and the functions of the
/// contexts it starts. Unknown ones are left out: [`escapes`] accounts for them.
fn called(rel: &TypeRel, body: &Body) -> Vec<DefId> {
    let spawned = body.blocks.iter().filter_map(|bb| match &bb.terminator.kind {
        TerminatorKind::Call { callee: Callee::Spawn(s), .. } => Some(s.func),
        _ => None,
    });
    callees(rel, body).into_iter().flatten().chain(spawned).collect()
}

/// Whether the body casts a value that cannot write to a `#mut` pointer, or takes a `#mut` raw address of a place
/// reached through a shared link, slice or `#T` pointer.
fn gains_write_access(rel: &TypeRel, body: &Body) -> bool {
    body.blocks.iter().flat_map(|bb| &bb.statements).any(|st| match &st.kind {
        // a constant address (`0usize as #mut u8`, a null pointer) is not derived from a link
        StatementKind::Assign(_, Rvalue::Cast(Operand::Const(_), _)) => false,
        StatementKind::Assign(_, Rvalue::Cast(o, to)) => {
            matches!(rel.kind(*to), TyKind::Raw { mutable: true, .. }) && !can_write(operand_kind(rel, body, o))
        }
        StatementKind::Assign(_, Rvalue::RawAddr { place, mutable: true }) => through_read_only(rel, body, place),
        _ => false,
    })
}

/// Whether a value of the kind can write its target: a `mut` link, slice or raw pointer (an unknown kind cannot be
/// trusted to be one).
fn can_write(kind: Option<&TyKind>) -> bool {
    match kind {
        Some(TyKind::Link { mutable, .. } | TyKind::Slice { mutable, .. } | TyKind::Raw { mutable, .. }) => *mutable,
        _ => false,
    }
}

/// Whether the place is reached through a pointer that cannot write: a dereference of a shared link or `#T`
/// pointer, or an element of a shared slice.
fn through_read_only(rel: &TypeRel, body: &Body, place: &Place) -> bool {
    (0..place.projection.len()).any(|k| {
        let step = &place.projection[k];
        let pointer = matches!(step, Projection::Deref | Projection::Index(_) | Projection::ConstIndex(_));
        let base = Place { projection: place.projection[..k].to_vec(), ..place.clone() };
        let kind = rel.place_ty(&body.locals, &base).map(|t| rel.kind(t));
        let read_only = match kind {
            Some(TyKind::Link { .. } | TyKind::Raw { .. }) => matches!(step, Projection::Deref),
            Some(TyKind::Slice { .. }) => true,
            _ => false,
        };
        pointer && read_only && !can_write(kind)
    })
}

/// Whether the body lets a pointer go where the analysis does not follow it: it casts a link or slice to a raw
/// pointer, calls through a function pointer, or destroys a value whose destructors are not known.
fn escapes(rel: &TypeRel, body: &Body) -> bool {
    let casts = body.blocks.iter().flat_map(|bb| &bb.statements).any(|st| match &st.kind {
        StatementKind::Assign(_, Rvalue::Cast(o, to)) => {
            matches!(rel.kind(*to), TyKind::Raw { .. })
                && matches!(operand_kind(rel, body, o), Some(TyKind::Link { .. } | TyKind::Slice { .. }) | None)
        }
        _ => false,
    });
    casts || callees(rel, body).contains(&None)
}

/// The kind of the operand's type (`None` if it is not known).
fn operand_kind<'a>(rel: &TypeRel<'a>, body: &Body, o: &Operand) -> Option<&'a TyKind> {
    match o {
        Operand::Const(Const::Int { ty, .. }) => Some(rel.kind(*ty)),
        Operand::Const(_) => None,
        Operand::Copy(p) | Operand::Move(p) => rel.place_ty(&body.locals, p).map(|t| rel.kind(t)),
    }
}
