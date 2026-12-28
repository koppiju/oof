//! Functions that may write through shared links.
//!
//! A shared link (`&T`) or slice (`[]T`) does not let safe code change its target. Unsafe code can: once the link
//! is a raw pointer, a `#mut` pointer can come from it (a cast, a pointer stored in memory and read back as another
//! type, copied bytes, foreign code handing it back), and a write through that changes the target, as std's
//! `Atomic` does to store into a value that every thread reaches only by shared links. The analyses that keep facts
//! across the calls shared links are given to (conditions, integer ranges, loop versioning, the recursion bounds of
//! the stack plan, the in-place obligation, the descent of fresh subtrees, the moves into `sync` storage, the
//! fields object invariants keep, the obligations of linear globals) ask whether such a write may happen
//! ([`SharedWrites`]).
//!
//! **Exposures.** A body *exposes* a shared link if it turns one into something a `#mut` pointer can come from
//! ([`exposes`]): it casts a shared link or slice to a raw pointer (`p as #T`), takes a raw address of a place
//! reached through one, or makes a raw pointer from or to storage that holds one (`&mut slot as #mut &T`, which
//! lets the link stored in `slot` be read back as a raw pointer). Nothing else does: `as` converts a link only to a
//! raw pointer to its own target type, and no `mut` link can be made through a `#T` pointer. What happens to the
//! pointer after the exposure is not followed: the rule is exact by being conservative about all of it. The one
//! use that is no exposure is handing read-only data to C: a `#T` pointer that is only passed (possibly after casts
//! to other `#T` pointers) to foreign code returning no raw pointer ([`confined`]), as std does to print, parse
//! and send text.
//!
//! **Writers.** If no body of the program exposes a shared link, no function is a writer. Otherwise a function is
//! a *writer* if
//!
//! - its body exposes a shared link, or may hold a raw pointer of unknown origin: a variable of the body holds
//!   or reaches a raw pointer (in its value, or through the links it holds), the body calls a function without body
//!   (foreign code) or through a function pointer, or it destroys a value whose destructors are not known
//!   ([`may_hold_raw`]); or
//! - it calls a writer, starts a context that runs one, or destroys a value one of whose destructors is one.
//!
//! In a writer, every local that a link or slice is taken of may change through it ([`SharedWrites::writable`]); in
//! any other function only those that a `mut` link, a `mut` slice or a raw address is taken of
//! ([`Body::writable_through_links`]). A call may write through the shared links it is given if it runs a writer,
//! foreign code or an unknown function ([`SharedWrites::call_may_write`]). A global may change through any link
//! taken of it once the program exposes a shared link anywhere ([`SharedWrites::anywhere`]): a link to a global
//! outlives the function that takes it.
//!
//! *Soundness.* A write to a shared link's target needs a `#mut` pointer derived from an exposure, and is done by
//! code that holds a raw pointer (directly, or as a `mut` link made through one): a body that may hold one, or
//! foreign code. A link to a local of `f` exists only while `f` runs, and only code that `f` runs can use it: its
//! callees, the destructors it runs and the contexts it starts (`sync` storage, the only storage other threads
//! share, cannot hold links). The write to the local happens in such code, which is a writer, foreign or unknown
//! and makes `f` a writer; a call given a shared link writes its target likewise only by running one. Trusted:
//! foreign code and intrinsics honour `#T`: they never write through a pointer they were given as `#T`, nor hand
//! it back later as a writable one (the unsafe rules of the book); one that may hand it back at once, by returning
//! a raw pointer, is not trusted with it.
//!
//! The rule is per function, not per link: a writer counts every linked local as writable, also those whose links
//! reach none of the exposures. Programs without exposures are unaffected; std's `Atomic` is the usual exposure.

use super::summaries::callees;
use super::types::TypeRel;
use crate::datastructures::ir::mir::{
    Body, Callee, Local, Operand, Place, Projection, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::fx_hash::{FxHashMap, FxHashSet};

/// The functions that may write through shared links while they run (see the module documentation).
#[derive(Debug, Clone, Default)]
pub(crate) struct SharedWrites {
    /// the writers
    writers: FxHashSet<DefId>,
    /// the functions with a body (the others are foreign)
    with_body: FxHashSet<DefId>,
    /// whether some function of the program exposes a shared link
    any: bool,
}

impl SharedWrites {
    /// The writers among the functions with `bodies`: the fixpoint of the rule over the call graph.
    pub fn of_program(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> SharedWrites {
        let with_body: FxHashSet<DefId> = bodies.keys().copied().collect();
        let any = bodies.values().any(|b| exposes(rel, &with_body, b));
        if !any {
            return SharedWrites { writers: FxHashSet::default(), with_body, any };
        }
        let mut writers: FxHashSet<DefId> = bodies
            .iter()
            .filter(|(_, b)| exposes(rel, &with_body, b) || may_hold_raw(rel, &with_body, b))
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
                return SharedWrites { writers, with_body, any };
            }
        }
    }

    /// Whether a shared link may be written through while `f` runs.
    pub fn may_write(&self, f: DefId) -> bool {
        self.writers.contains(&f)
    }

    /// Whether some function of the program exposes a shared link: then every link taken of a global may write it.
    pub fn anywhere(&self) -> bool {
        self.any
    }

    /// Whether the call `callee` may write through the shared links it is given: a writer, a context running one,
    /// or foreign code or an unknown function (through a pointer) in a program that exposes a shared link.
    pub fn call_may_write(&self, callee: &Callee) -> bool {
        match callee {
            Callee::Fn(f) => self.may_write(*f) || (self.any && !self.with_body.contains(f)),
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
/// contexts it starts. Unknown ones are left out: [`may_hold_raw`] accounts for them.
fn called(rel: &TypeRel, body: &Body) -> Vec<DefId> {
    let spawned = body.blocks.iter().filter_map(|bb| match &bb.terminator.kind {
        TerminatorKind::Call { callee: Callee::Spawn(s), .. } => Some(s.func),
        _ => None,
    });
    callees(rel, body).into_iter().flatten().chain(spawned).collect()
}

/// Whether the body exposes a shared link: it makes a raw pointer of one ([`raw_of_shared`]) that is not only
/// passed to foreign code for reading ([`confined`]).
fn exposes(rel: &TypeRel, with_body: &FxHashSet<DefId>, body: &Body) -> bool {
    body.blocks.iter().flat_map(|bb| &bb.statements).any(|st| match &st.kind {
        StatementKind::Assign(dest, rv) => raw_of_shared(rel, body, rv) && !confined(rel, with_body, body, dest, 0),
        _ => false,
    })
}

/// Whether the value is a raw pointer made of a shared link: a cast of a shared link or slice to a raw pointer, a
/// raw address of a place reached through one, or a raw pointer from or to storage that holds one.
fn raw_of_shared(rel: &TypeRel, body: &Body, rv: &Rvalue) -> bool {
    match rv {
        Rvalue::Cast(o, to) if matches!(rel.kind(*to), TyKind::Raw { .. }) => {
            let from = match o {
                // a constant address (`0usize as #mut u8`, a null pointer) is not derived from a link
                Operand::Const(_) => return false,
                Operand::Copy(p) | Operand::Move(p) => rel.place_ty(&body.locals, p),
            };
            let from_shared = from.is_none_or(|t| is_shared(rel.kind(t)) || pointee_holds_shared(rel, t));
            from_shared || pointee_holds_shared(rel, *to)
        }
        Rvalue::RawAddr { place, .. } => {
            through_shared(rel, body, place) || rel.place_ty(&body.locals, place).is_none_or(|t| holds_shared(rel, t))
        }
        _ => false,
    }
}

/// Whether the `#T` pointer assigned to `dest` is only passed to foreign code (a function without body, `with_body`
/// lists the others, or an intrinsic) that returns no raw pointer, possibly after casts to other `#T` pointers
/// (`depth` counts them): the passing of read-only data to C (`oofrt_parse_f64(text as #char, text.len)`). Foreign
/// code is trusted to honour `#T`; a function that returns a raw pointer may return the one it is given as `#mut`
/// (`strchr`).
fn confined(rel: &TypeRel, with_body: &FxHashSet<DefId>, body: &Body, dest: &Place, depth: u32) -> bool {
    const MAX_CASTS: u32 = 4;
    let Some(t) = dest.whole_local() else { return false };
    if depth > MAX_CASTS || !matches!(rel.kind(body.local(t).ty), TyKind::Raw { mutable: false, .. }) {
        return false;
    }
    let reads = |p: &Place| p.uses_local(t);
    let statements_ok = body.blocks.iter().flat_map(|bb| &bb.statements).all(|st| {
        let StatementKind::Assign(d, rv) = &st.kind else { return true };
        let read = rv.operands().into_iter().filter_map(Operand::place).chain(rv.place()).any(reads);
        let through = d.local == t && d.global.is_none() && d.has_deref();
        match rv {
            _ if through => false,
            _ if !read => true,
            Rvalue::Cast(Operand::Copy(p) | Operand::Move(p), to) => {
                p.whole_local() == Some(t)
                    && matches!(rel.kind(*to), TyKind::Raw { mutable: false, .. })
                    && confined(rel, with_body, body, d, depth + 1)
            }
            _ => false,
        }
    });
    let passed = |args: &[Operand]| args.iter().filter_map(Operand::place).any(reads);
    statements_ok
        && body.blocks.iter().all(|bb| match &bb.terminator.kind {
            TerminatorKind::Call { callee, args, destination, .. } if passed(args) => {
                let foreign = match callee {
                    Callee::Fn(f) => !with_body.contains(f),
                    Callee::Intrinsic { .. } => true,
                    Callee::Indirect(_) | Callee::Spawn(_) => false,
                };
                let returns_raw = rel
                    .place_ty(&body.locals, destination)
                    .is_none_or(|ty| reaches_raw(rel, ty, &mut FxHashSet::default()));
                foreign && !returns_raw
            }
            _ => true,
        })
}

/// Whether the kind is a shared link or slice.
fn is_shared(kind: &TyKind) -> bool {
    matches!(kind, TyKind::Link { mutable: false, .. } | TyKind::Slice { mutable: false, .. })
}

/// Whether a value of the type holds a shared link or slice (itself or stored in it).
fn holds_shared(rel: &TypeRel, ty: TyId) -> bool {
    rel.tcx.reaches(ty, true, &is_shared)
}

/// Whether the type is a pointer (link, slice or raw pointer) to storage that holds a shared link or slice.
fn pointee_holds_shared(rel: &TypeRel, ty: TyId) -> bool {
    match rel.kind(ty) {
        TyKind::Link { target, .. } | TyKind::Slice { elem: target, .. } | TyKind::Raw { target, .. } => {
            holds_shared(rel, *target)
        }
        _ => false,
    }
}

/// Whether the place is reached through a shared link or slice: a dereference of a shared link, or an element of a
/// shared slice (a step from a value of unknown type counts).
fn through_shared(rel: &TypeRel, body: &Body, place: &Place) -> bool {
    (0..place.projection.len()).any(|k| {
        let step = &place.projection[k];
        let pointer = matches!(step, Projection::Deref | Projection::Index(_) | Projection::ConstIndex(_));
        let base = Place { projection: place.projection[..k].to_vec(), ..place.clone() };
        pointer && rel.place_ty(&body.locals, &base).is_none_or(|t| is_shared(rel.kind(t)))
    })
}

/// Whether the body may hold a raw pointer of unknown origin (one an exposure may have made): a variable holds or
/// reaches one ([`reaches_raw`]), or it calls a function without body (`with_body` lists the others), calls through
/// a function pointer, or destroys a value whose destructors are not known.
fn may_hold_raw(rel: &TypeRel, with_body: &FxHashSet<DefId>, body: &Body) -> bool {
    let foreign = body.blocks.iter().any(|bb| {
        matches!(&bb.terminator.kind, TerminatorKind::Call { callee: Callee::Fn(f), .. } if !with_body.contains(f))
    });
    let mut seen = FxHashSet::default();
    foreign || callees(rel, body).contains(&None) || body.locals.iter().any(|d| reaches_raw(rel, d.ty, &mut seen))
}

/// Whether a value of the type is or stores a raw pointer, or reaches one through the links, slices and owners it
/// holds (`seen`: the types visited, which reach none).
fn reaches_raw(rel: &TypeRel, ty: TyId, seen: &mut FxHashSet<TyId>) -> bool {
    if !seen.insert(ty) {
        return false;
    }
    let mut next = rel.tcx.children(ty, true);
    match rel.kind(ty) {
        TyKind::Raw { .. } => return true,
        TyKind::Link { target, .. } | TyKind::Slice { elem: target, .. } => next.push(*target),
        _ => {}
    }
    next.into_iter().any(|t| reaches_raw(rel, t, seen))
}
