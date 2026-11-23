//! Header elision (book: `hbc/runtime-checks.md`, "Header elision"): the heap root types whose roots need no
//! metadata header.
//!
//! Every heap root (the target of an owner, the element storage of a growable array) is allocated with a header
//! holding its link count, view state, ownership parent and availability bits. After the analyses have erased the
//! operations they proved, many types are left without any operation that touches those fields. The header of a
//! root is found from the payload address, so whether a root has one must be the same for every pointer to it:
//! the decision is made per *root type*, for the whole program.
//!
//! # The rule
//!
//! A root type keeps its header if it is **needed**. [`headerless_roots`] visits the bodies as code generation
//! will see them (it runs last, after erasure and loop versioning) and collects
//!
//! 1. the root types of every header a remaining operation reads or writes directly:
//!    - lifetime checks (`L`: `CheckUnlinked`, checked destruction groups): the heap roots the destroyed values
//!      own and the roots containing the destroyed places (`lifetime::destruction_roots`, the definition the
//!      lifetime analysis itself uses), as far as they are *counted heap root types* (see `lifetime`, "Links into
//!      heap objects"): the count of any other heap root is zero whenever it is read, so the check passes on it
//!      without looking;
//!    - relocation checks (`R`: `CheckBufferUnlinked`, `push` and `pop` with a site): the element storage, if
//!      counted;
//!    - views, access checks, availability bits and locks (`a`, `A`, `i`, `I`, `K` and the release of locks): the
//!      roots containing the place ([`place_roots`]);
//! 2. the root types of the ownership operations (`o`, `O`): the objects owned by the moved value
//!    (`TypeRel::parented_roots`) and the roots containing the destination. These operations also follow the
//!    ownership forest (ancestor walks, the holder recorded in element storage, relabelling of subtrees), so the
//!    set is closed under "may own" in both directions ([`HeaderUses::close_ownership`]): if a header of one type
//!    takes part in the ownership forest, so does every type that can be in the same ownership tree.
//!
//! Shared-mutable targets (`smu T`) always keep their header (it holds the lock). Nothing is elided
//!
//! - in full mode (`--hbc=full`; the function is only called in optimized mode),
//! - if the program starts a context: isolation checks, the views of contexts and atomic bookkeeping inspect
//!   roots that this type-level rule does not track,
//! - if some remaining operation is on a place of unknown root type (the set of touched types is "all").
//!
//! Link counting (`l`) alone does **not** keep a header: a count is only read by `L` and `R` (and by the
//! isolation check), so the counts of a type that none of them inspects are never observed.
//!
//! # Soundness
//!
//! Let `T` be a root type that is not needed, and compare the program with and without headers on `T` roots.
//! Code generation computes every header expression from a place: the header of an owner's target, of element
//! storage, of a frame, or the root word of a link. Without the header, the first two are null for `T`, and so
//! is the root word of every link created into a `T` root (link creation copies the root expression of the
//! linked place; a link derived from another link copies its root word). The runtime treats a null root as "no
//! metadata": bookkeeping on it does nothing and checks on it pass.
//!
//! - *Direct operations.* The sets of (1) over-approximate, by type, the roots an operation may touch (the type
//!   relations of `types`, shared with the other analyses). `T` is in none of them, so no view, access,
//!   availability or lock operation ever ran on the header of a `T` root, and a lifetime or relocation check
//!   that inspects a `T` root found a zero count there (`T` is not a counted heap root type, see the soundness
//!   argument in `lifetime`): skipping the root does not change the outcome of the check.
//! - *Link counts.* Retains and releases of links into `T` roots become no-ops. They only wrote the count of
//!   the `T` root, which is read by `L`/`R` on that root alone (their outcome is known, as above).
//! - *Ownership.* By the closure, the types of all objects of an ownership tree are either all needed or none
//!   is touched by any `o`/`O`: a tree with a headerless object has no ownership operation on any of its
//!   objects, and the walks of the operations on other trees stay inside their (fully headered) trees. Element
//!   storage with a header may record a headerless holder as null; that word is only read by `o`/`O` on the
//!   tree, of which there are none.
//! - *Allocation and destruction.* `new`, `push`, the destruction glue and the phase glue allocate and free
//!   `T` roots with the header-free runtime functions; the check phase skips `T` roots.
//!
//! So the observable behaviour (output, failing checks) is unchanged.

use std::collections::{BTreeSet, HashMap};

use super::lifetime::{buffer_roots, destruction_roots};
use super::types::{TySet, TypeRel};
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{Body, Callee, Operand, Place, RtOpKind, StatementKind, TerminatorKind};
use crate::datastructures::layout::HeaderlessRoots;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};

/// The heap root types whose roots need no header in the program consisting of `bodies` (the bodies after
/// erasure, as code generation will translate them); `counted` are the counted heap root types of the lifetime
/// analysis. See the module documentation.
pub(crate) fn headerless_roots(rel: &TypeRel, bodies: &HashMap<DefId, Body>, counted: &TySet) -> HeaderlessRoots {
    let mut uses = HeaderUses { rel, counted, direct: TySet::default(), ownership: TySet::default(), contexts: false };
    for body in bodies.values() {
        uses.add_body(body);
    }
    let candidates = heap_root_types(rel);
    let mut out = HeaderlessRoots::default();
    let Some(needed) = uses.needed(&candidates.all()) else { return out };
    for t in candidates.objects.difference(&needed) {
        out.insert_object(*t);
    }
    for t in candidates.buffers.difference(&needed) {
        if let TyKind::Buffer(elem) = rel.kind(*t) {
            out.insert_buffer(*elem);
        }
    }
    out
}

/// The root types of heap storage that may lose their header.
struct HeapRootTypes {
    /// targets of owner types
    objects: BTreeSet<TyId>,
    /// growable-array types (standing for their element storage)
    buffers: BTreeSet<TyId>,
}

impl HeapRootTypes {
    fn all(&self) -> BTreeSet<TyId> {
        self.objects.union(&self.buffers).copied().collect()
    }
}

/// The concrete heap root types of the program: the targets of its owner types (except shared-mutable ones, whose
/// header holds the lock) and its growable-array types. Types with generic contents are left out (they have no
/// roots at run time and keep their header).
fn heap_root_types(rel: &TypeRel) -> HeapRootTypes {
    let mut out = HeapRootTypes { objects: BTreeSet::new(), buffers: BTreeSet::new() };
    let concrete = |t: TyId| !rel.owned_children(t).all;
    for i in 0..rel.tcx.typed.types.len() {
        let t = TyId(i as u32);
        match rel.kind(t) {
            TyKind::Owner(target) if !matches!(rel.kind(*target), TyKind::Smu(_) | TyKind::Param { .. }) => {
                if concrete(*target) {
                    out.objects.insert(*target);
                }
            }
            TyKind::Buffer(_) if concrete(t) => {
                out.buffers.insert(t);
            }
            _ => {}
        }
    }
    out
}

/// The root types whose headers the remaining runtime operations of the program use.
struct HeaderUses<'a> {
    rel: &'a TypeRel<'a>,
    /// the heap root types whose link count may be non-zero
    counted: &'a TySet,
    /// roots whose header an operation reads or writes directly
    direct: TySet,
    /// roots that ownership operations (`o`, `O`) name: owned objects and destinations
    ownership: TySet,
    /// whether the program starts a context
    contexts: bool,
}

impl HeaderUses<'_> {
    fn add_body(&mut self, body: &Body) {
        for bb in &body.blocks {
            for st in &bb.statements {
                self.add_statement(body, &st.kind);
            }
            self.add_terminator(body, &bb.terminator.kind);
        }
    }

    fn add_statement(&mut self, body: &Body, kind: &StatementKind) {
        match kind {
            StatementKind::DestroyGroup { places, check: Some(_), .. } => self.add_lifetime_check(body, places),
            StatementKind::Rt(op) => self.add_rt_op(body, &op.kind),
            StatementKind::ReleaseLocks { targets } => self.add_places(body, targets.iter().map(|(p, _)| p)),
            _ => {}
        }
    }

    fn add_rt_op(&mut self, body: &Body, op: &RtOpKind) {
        match op {
            // counts are only read by the lifetime and relocation checks, which are collected themselves
            RtOpKind::Retain { .. } | RtOpKind::Release { .. } => {}
            RtOpKind::CheckUnlinked { place } => self.add_lifetime_check(body, std::slice::from_ref(place)),
            RtOpKind::CheckBufferUnlinked { buffer } => self.add_relocation_check(body, Some(buffer)),
            RtOpKind::EnterView { place, .. }
            | RtOpKind::ExitView { place, .. }
            | RtOpKind::CheckAccess { place, .. }
            | RtOpKind::SetAvailable { place, .. }
            | RtOpKind::CheckAvailable { place } => self.add_places(body, [place]),
            RtOpKind::AcquireLocks { targets } => self.add_places(body, targets.iter().map(|(p, _)| p)),
            RtOpKind::SetParent { owner, parent_place } => self.add_ownership(body, owner, parent_place.as_ref()),
            RtOpKind::CheckNotAncestor { owner, destination } => self.add_ownership(body, owner, Some(destination)),
            // these read no header: the availability mask of a destructor, lengths, the thread's lock count
            RtOpKind::CheckReceiverAvailable { .. }
            | RtOpKind::CheckBounds { .. }
            | RtOpKind::CheckNoLocksHeld { .. }
            | RtOpKind::CheckEmpty { .. } => {}
        }
    }

    fn add_terminator(&mut self, body: &Body, kind: &TerminatorKind) {
        let TerminatorKind::Call { callee, args, .. } = kind else { return };
        match callee {
            Callee::Spawn(_) => self.contexts = true,
            Callee::Intrinsic { kind: Intrinsic::Push | Intrinsic::Pop, site: Some(_) } => {
                self.add_relocation_check(body, args.first().and_then(Operand::place))
            }
            Callee::Fn(_) | Callee::Indirect(_) | Callee::Intrinsic { .. } => {}
        }
    }

    /// A lifetime check on the destroyed `places`: it reads the counts of the counted roots among those it inspects.
    fn add_lifetime_check(&mut self, body: &Body, places: &[Place]) {
        let inspected = destruction_roots(self.rel, body, places, true, &|_| false);
        self.direct.extend(&inspected.intersection(self.counted));
    }

    /// A relocation check on the element storage of the growable array `buffer`.
    fn add_relocation_check(&mut self, body: &Body, buffer: Option<&Place>) {
        self.direct.extend(&buffer_roots(self.rel, body, buffer).intersection(self.counted));
    }

    /// Operations on the headers of the roots containing `places`.
    fn add_places<'p>(&mut self, body: &Body, places: impl IntoIterator<Item = &'p Place>) {
        for p in places {
            self.direct.extend(&place_roots(self.rel, body, p));
        }
    }

    /// An ownership operation on the owners stored in `owner`, installed in the root containing `container`.
    fn add_ownership(&mut self, body: &Body, owner: &Place, container: Option<&Place>) {
        match self.rel.place_ty(&body.locals, owner) {
            Some(t) => self.ownership.extend(&self.rel.parented_roots(t)),
            None => self.ownership.all = true,
        }
        if let Some(c) = container {
            self.ownership.extend(&place_roots(self.rel, body, c));
        }
    }

    /// The needed types among `candidates`, or `None` if every type is needed.
    fn needed(mut self, candidates: &BTreeSet<TyId>) -> Option<BTreeSet<TyId>> {
        if self.contexts || self.direct.all || self.ownership.all {
            return None;
        }
        self.close_ownership(candidates);
        Some(self.direct.set.union(&self.ownership.set).copied().collect())
    }

    /// Closes the ownership roots under "may own" in both directions among the candidate root types: a candidate
    /// and the roots its values own directly (`TypeRel::owned_children`) are needed together. The result is a
    /// union of connected components of the type-level ownership graph, so all objects of an ownership tree agree.
    fn close_ownership(&mut self, candidates: &BTreeSet<TyId>) {
        let families: Vec<BTreeSet<TyId>> = candidates
            .iter()
            .map(|c| {
                let mut family = self.rel.owned_children(*c).set;
                family.insert(*c);
                family
            })
            .collect();
        let needed = &mut self.ownership.set;
        loop {
            let before = needed.len();
            for family in &families {
                if !family.is_disjoint(needed) {
                    needed.extend(family.iter().copied());
                }
            }
            if needed.len() == before {
                break;
            }
        }
    }
}

/// The possible root types of the storage root whose header code generation uses for an operation on `place`
/// (none if the place lies in a frame or a global). For a sized place this is the root reached by its last
/// crossing. The unsized target of a slice or growable array has no storage of its own in the generated code,
/// which uses the root of the place holding the slice or handle instead: every crossing of the place counts.
fn place_roots(rel: &TypeRel, body: &Body, place: &Place) -> TySet {
    let crossings = rel.crossings(&body.locals, place);
    let sized = rel.place_ty(&body.locals, place).is_some();
    let relevant = if sized { &crossings[crossings.len().saturating_sub(1)..] } else { &crossings[..] };
    let mut out = TySet::default();
    for (_, c) in relevant {
        if let Some(roots) = rel.crossing_roots(c) {
            out.extend(&roots);
        }
    }
    out
}
