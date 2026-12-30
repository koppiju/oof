//! Header layouts (book: `hbc/runtime-checks.md`, "Header elision"): the metadata fields the header of the heap
//! roots of each type holds.
//!
//! The full header of a heap root (the target of an owner, the element storage of a growable array) holds its link
//! count, view state and ownership parent, one word each. After the analyses have erased the
//! operations they proved, most types are left with operations on a few of the fields, or on none. The header of
//! a root is found from the payload address, so the layout must be the same for every pointer to the root: it is
//! decided per *root type*, for the whole program.
//!
//! # Layouts
//!
//! A link names its root by an untyped header pointer, and every kind of operation can reach a root through a
//! link: link counting (`l`, `L`, `R`), views and access checks on a linked place (`a`, `A`, `K`), ownership
//! operations whose destination is a linked place and the
//! ancestor walk from there (`o`, `O`). The runtime therefore finds each field at the same offset in every header:
//! a header is a *prefix* of the full one ([`HeaderLayout`]: none, count, + views, + parent), placed
//! directly in front of the payload. Code that knows the root type computes the header address from the payload
//! and the layout's size; code that gets a header pointer never needs the size.
//!
//! The count comes first because link counting is the one operation that is not tracked by type: a retain or
//! release runs on the root of whatever link it is given, so every header must have the count.
//!
//! # The rule
//!
//! [`root_headers`] visits the bodies as code generation will see them (it runs last, after erasure and loop
//! versioning) and collects, per field, the root types on which a remaining operation may use it:
//!
//! - **count**: lifetime checks (`L`: `CheckUnlinked`, checked destruction groups) on the heap roots the destroyed
//!   values own and the roots containing the destroyed places (`lifetime::destruction_roots`, the definition the
//!   lifetime analysis itself uses), and relocation checks (`R`: `CheckBufferUnlinked`, `push` and `pop` with a
//!   site) on the element storage — as far as these are *counted heap root types* (see `lifetime`, "Links into
//!   heap objects"): the count of any other heap root is zero whenever it is read, so the check passes on it
//!   without looking;
//! - **views**: view registrations, access checks and locks (`a`, `A`, `K` and the release of locks) on the roots
//!   containing the place ([`place_roots`]);
//! - **parent**: the ownership operations (`o`, and the `O` checks that read ownership parents or root labels:
//!   all of them unless the check is lowered as a descent alone, `ownership::descent`) on the objects owned by
//!   the moved value (`TypeRel::parented_roots`) and the roots containing the destination. These operations also
//!   follow the ownership forest (ancestor walks, the holder recorded in element storage, relabelling of subtrees), so the
//!   set is closed under "may own" in both directions ([`HeaderUses::close_ownership`]): if one type takes part in
//!   the ownership forest, so does every type that can be in the same ownership tree.
//!
//! Unsafe code may view the storage of a root as a type that the root does not hold (`&mut *p` for a pointer
//! `p = &mut x as #mut A as #mut B`), and an operation reached through such a link names the roots that hold a `B`.
//! So the roots of *exposed* storage, a raw pointer to which does not provably stay a pointer to its type
//! (`reinterpretation`), and of what it points to count as used by every kind of operation, unless no operation is
//! left at all.
//!
//! A type gets the shortest layout that holds every field collected for it; none if there is no such field.
//! Shared-mutable targets (`sync T`) always keep the full header (its view state is the lock). All headers are full
//!
//! - in full mode (`--hbc=full`; the function is only called in optimized mode),
//! - if the program starts a context: isolation checks, the views of contexts and atomic bookkeeping inspect
//!   roots that this type-level rule does not track,
//! - if some remaining operation is on a place of unknown root type (the set of touched types is "all").
//!
//! Link counting (`l`) alone does **not** keep a header: a count is only read by `L` and `R` (and by the
//! isolation check), so the counts of a type that none of them inspects are never observed.
//!
//! The blocks of `sal.heap` are registered in the table of a program if one of its raw pointers leads to a type that has
//! a layout: a block is a root of the type of its values, which only the raw pointers name. They have no layout of their
//! own, since a block can be allocated for one type and used for another.
//!
//! # Soundness
//!
//! *Every access stays inside the header.* The sets over-approximate, by type, the roots an operation may touch
//! (the type relations of `types`, shared with the other analyses; for a place reached through a link these are
//! all root types that can contain a value of the link's target type, and those of exposed storage: a link has a target
//! type its storage does not hold only if a raw pointer or an address was made of that storage and did not stay a
//! pointer to its type). So an operation on the view state runs
//! only on roots whose type is in the views set. For the ownership
//! parent, by the closure, the types of all objects of an ownership tree are either all in the set or none is
//! touched by any `o`/`O`: the walks of these operations (ancestors, holders of element storage, subtrees) stay
//! inside trees whose headers all have the field, and end at frames and globals, whose headers are full. Element
//! storage records its holder only if its own header has the parent field; its possible holders then have it
//! too (they can own the storage). Link counting touches the first word of any header.
//!
//! *Dropping a field or the header changes nothing observable.* Let `T` be a root type and compare the program
//! with the full header and with the decided layout on `T` roots. A field that the layout drops is used by no
//! remaining operation on a `T` root, by the above; the fields it keeps behave as before. If `T` gets no header,
//! code generation makes the header expression of `T` roots null, and so the root word of every link created
//! into a `T` root (link creation copies the root expression of the linked place; a link derived from another
//! link copies its root word). The runtime treats a null root as "no metadata": bookkeeping on it does nothing
//! and checks on it pass. Retains and releases of links into `T` roots become no-ops; they only wrote the count
//! of the `T` root, which is read by `L`/`R` on that root alone, and since `T` is not a counted heap root type
//! such a check found a zero count there (see the soundness argument in `lifetime`): skipping the root does not
//! change its outcome. `new`, `push`, the destruction glue and the phase glue allocate, find and free the roots
//! of a type with its layout.
//!
//! So the observable behaviour (output, failing checks) is unchanged.

use std::collections::BTreeSet;

use super::lifetime::{buffer_roots, destruction_roots, owned_roots, unlinked_test_roots};
use super::types::{TySet, TypeRel};
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{Body, Callee, Operand, Place, RtOpKind, StatementKind, TerminatorKind};
use crate::datastructures::layout::{HeaderLayout, OwnershipPlan, RootHeaders};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::fx_hash::FxHashMap;

/// The header layouts of the heap root types in the program consisting of `bodies` (the bodies after erasure, as
/// code generation will translate them); `counted` are the counted heap root types of the lifetime analysis,
/// `plan` says which ownership checks read the ownership parents. See the module documentation.
pub(crate) fn root_headers(
    rel: &TypeRel,
    bodies: &FxHashMap<DefId, Body>,
    counted: &TySet,
    plan: &OwnershipPlan,
) -> RootHeaders {
    let mut uses = HeaderUses::new(rel, counted, plan);
    for body in bodies.values() {
        uses.add_body(body);
    }
    if !uses.is_empty() {
        uses.ownership.extend(&exposed_roots(rel));
    }
    let candidates = heap_root_types(rel);
    let mut out = RootHeaders::default();
    if !uses.close(&candidates.all()) {
        return out;
    }
    for t in &candidates.objects {
        out.set_object(*t, uses.layout(*t));
    }
    for t in &candidates.buffers {
        if let TyKind::Buffer(elem) = rel.kind(*t) {
            out.set_buffer(*elem, uses.layout(*t));
        }
    }
    if raw_targets(rel).all(|t| uses.layout(t) == HeaderLayout::None) {
        out.set_plain_blocks();
    }
    out
}

/// The types of the values that raw pointers of the program point to. A block of `sal.heap` is a root of the type of
/// its values.
fn raw_targets(rel: &TypeRel) -> impl Iterator<Item = TyId> {
    (0..rel.tcx.typed.types.len()).filter_map(|t| match rel.kind(TyId(t as u32)) {
        TyKind::Raw { target, .. } => Some(*target),
        _ => None,
    })
}

/// The root types of the exposed storage (`reinterpretation`) and of what it points to, transitively: a link
/// stored in it may be used with another type, too.
fn exposed_roots(rel: &TypeRel) -> TySet {
    let mut work: Vec<TyId> = rel.reinterpreted().exposed().iter().copied().collect();
    let (mut seen, mut out) = (BTreeSet::new(), TySet::default());
    while let Some(t) = work.pop() {
        if !seen.insert(t) {
            continue;
        }
        out.extend(&rel.containers(t));
        match rel.pointees(t) {
            Some(pointees) => work.extend(pointees),
            None => return TySet::all(),
        }
    }
    out
}

/// The root types of heap storage whose header may be shortened.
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
/// roots at run time and keep the full header).
fn heap_root_types(rel: &TypeRel) -> HeapRootTypes {
    let mut out = HeapRootTypes { objects: BTreeSet::new(), buffers: BTreeSet::new() };
    let concrete = |t: TyId| !rel.owned_children(t).all;
    for i in 0..rel.tcx.typed.types.len() {
        let t = TyId(i as u32);
        match rel.kind(t) {
            TyKind::Owner { target, .. } if !matches!(rel.kind(*target), TyKind::Sync { .. } | TyKind::Param { .. }) => {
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

/// The root types on which the remaining runtime operations of the program use each header field.
struct HeaderUses<'a> {
    rel: &'a TypeRel<'a>,
    /// the heap root types whose link count may be non-zero
    counted: &'a TySet,
    /// the lowering of the ownership checks
    plan: &'a OwnershipPlan,
    /// roots whose link count a lifetime or relocation check reads
    count: TySet,
    /// roots whose view state an operation reads or writes
    views: TySet,
    /// roots that take part in the ownership forest: first those the ownership operations (`o`, `O`) name (owned
    /// objects and destinations), then closed by [`HeaderUses::close`]
    ownership: TySet,
    /// whether the program starts a context
    contexts: bool,
    /// whether a frozen check (`F`) remains: every heap root is then registered (see `add_rt_op`)
    freezes: bool,
}

impl<'a> HeaderUses<'a> {
    fn new(rel: &'a TypeRel<'a>, counted: &'a TySet, plan: &'a OwnershipPlan) -> Self {
        let none = TySet::default;
        let (count, views, ownership) = (none(), none(), none());
        HeaderUses { rel, counted, plan, count, views, ownership, contexts: false, freezes: false }
    }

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
            // a check that only descends the moved value reads no header
            StatementKind::Rt(op)
                if matches!(op.kind, RtOpKind::CheckNotAncestor { .. }) && !self.plan.reads_forest_words(op.id) => {}
            StatementKind::Rt(op) => self.add_rt_op(body, &op.kind),
            StatementKind::ReleaseLocks { targets } => {
                let roots = self.roots_of(body, targets.iter().map(|(p, _)| p));
                self.views.extend(&roots)
            }
            _ => {}
        }
    }

    fn add_rt_op(&mut self, body: &Body, op: &RtOpKind) {
        match op {
            // counts are only read by the lifetime and relocation checks, which are collected themselves; an
            // exposure records the root word of a link and reads no field
            RtOpKind::Retain { .. }
            | RtOpKind::Release { .. }
            | RtOpKind::Replace { .. }
            | RtOpKind::Expose { .. } => {}
            RtOpKind::CheckUnlinked { place } => {
                let inspected = unlinked_test_roots(self.rel, body, place, &|_| false);
                self.count.extend(&inspected.intersection(self.counted));
            }
            RtOpKind::CheckIsolated { place } => {
                self.count.extend(&owned_roots(self.rel, body, place).intersection(self.counted));
            }
            RtOpKind::CheckBufferUnlinked { buffer } => self.add_relocation_check(body, Some(buffer)),
            // the frozen mark of the root lives in a column of the table, which every registered root has: the
            // roots it may find must be registered, and the walks that freeze them must find theirs
            RtOpKind::CheckNotFrozen { .. } => self.freezes = true,
            RtOpKind::EnterView { place, .. }
            | RtOpKind::ExitView { place, .. }
            | RtOpKind::CheckAccess { place, .. } => {
                let roots = self.roots_of(body, [place]);
                self.views.extend(&roots)
            }
            RtOpKind::AcquireLocks { targets } => {
                let roots = self.roots_of(body, targets.iter().map(|(p, _)| p));
                self.views.extend(&roots)
            }
            // inner locks (D142) live in the side table of their root, keyed by its address
            RtOpKind::InnerMark { .. } | RtOpKind::InnerLock { .. } => {}
            // the root's address (shared-mutable storage always has its header)
            RtOpKind::CheckLockOrder { targets } => {
                let roots = self.roots_of(body, targets.iter());
                self.views.extend(&roots)
            }
            RtOpKind::CheckOpenedRoot { opened, .. } => {
                let roots = self.roots_of(body, [opened]);
                self.views.extend(&roots)
            }
            // compares addresses inside the storage
            RtOpKind::CheckOpenedElement { .. } => {}
            RtOpKind::CheckDistinctLocks { pairs } => {
                let roots = self.roots_of(body, pairs.iter().flat_map(|(a, b)| [a, b]));
                self.views.extend(&roots)
            }
            RtOpKind::SetParent { owner, parent_place } => self.add_ownership(body, owner, parent_place.as_ref()),
            RtOpKind::CheckNotAncestor { owner, destination } => self.add_ownership(body, owner, Some(destination)),
            // these read no header: lengths, measures, the thread's lock count
            RtOpKind::CheckBounds { .. }
            | RtOpKind::CheckMeasure { .. }
            | RtOpKind::CheckNoLocksHeld
            | RtOpKind::FailAssumption { .. }
            | RtOpKind::FailPrecondition { .. }
            | RtOpKind::FailUnreachable { .. } => {}
        }
    }

    fn add_terminator(&mut self, body: &Body, kind: &TerminatorKind) {
        let TerminatorKind::Call { callee, args, .. } = kind else { return };
        match callee {
            Callee::Spawn(_) => self.contexts = true,
            Callee::Intrinsic { kind: Intrinsic::Push | Intrinsic::Pop | Intrinsic::Reserve, site: Some(_) } => {
                self.add_relocation_check(body, args.first().and_then(Operand::place))
            }
            Callee::Fn(_) | Callee::Indirect(_) | Callee::Intrinsic { .. } => {}
        }
    }

    /// A lifetime check on the destroyed `places`: it reads the counts of the counted roots among those it inspects.
    fn add_lifetime_check(&mut self, body: &Body, places: &[Place]) {
        let inspected = destruction_roots(self.rel, body, places, true, &|_| false);
        self.count.extend(&inspected.intersection(self.counted));
    }

    /// A relocation check on the element storage of the growable array `buffer`.
    fn add_relocation_check(&mut self, body: &Body, buffer: Option<&Place>) {
        self.count.extend(&buffer_roots(self.rel, body, buffer).intersection(self.counted));
    }

    /// The possible root types of the roots containing `places`.
    fn roots_of<'p>(&self, body: &Body, places: impl IntoIterator<Item = &'p Place>) -> TySet {
        let mut out = TySet::default();
        for p in places {
            out.extend(&place_roots(self.rel, body, p));
        }
        out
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

    /// Whether no operation uses any field.
    fn is_empty(&self) -> bool {
        [&self.count, &self.views, &self.ownership].iter().all(|s| s.is_empty())
    }

    /// Completes the sets for the root types `candidates` (the ownership closure). Returns `false` if the uses
    /// are not known by type: then every header must be full.
    fn close(&mut self, candidates: &BTreeSet<TyId>) -> bool {
        let unknown = [&self.count, &self.views, &self.ownership].iter().any(|s| s.all);
        if self.contexts || self.freezes || unknown {
            return false;
        }
        self.close_ownership(candidates);
        true
    }

    /// The shortest layout holding every field used on roots of type `t` (after [`Self::close`]).
    fn layout(&self, t: TyId) -> HeaderLayout {
        let uses = |s: &TySet| s.set.contains(&t);
        if uses(&self.ownership) {
            HeaderLayout::Full
        } else if uses(&self.views) {
            HeaderLayout::Views
        } else if uses(&self.count) {
            HeaderLayout::Count
        } else {
            HeaderLayout::None
        }
    }

    /// Closes the ownership roots under "may own" in both directions among the candidate root types: a candidate
    /// and the roots its values own directly (`TypeRel::owned_children`) take part together. The result is a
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
        let forest = &mut self.ownership.set;
        loop {
            let before = forest.len();
            for family in &families {
                if !family.is_disjoint(forest) {
                    forest.extend(family.iter().copied());
                }
            }
            if forest.len() == before {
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
