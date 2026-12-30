//! Root types inspected by lifetime checks and possibly targeted by retains, and the erasure of link counts
//! (`l`, book: `hbc/runtime-checks.md`, "Elimination").

use std::collections::{BTreeSet, HashMap};

use super::header_free::LocalLinks;
use super::link_flow::{Tgt, contained_pointers};
use super::linkable::link_target;
use crate::datastructures::ir::hir::CaptureMode;
use crate::datastructures::ir::mir::{Body, InstrId, Local, Operand, Place, RtOpKind, StatementKind};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::hbc::sorted_defs;
use crate::passes::hbc::types::{TySet, TypeRel};
use crate::utils::fx_hash::FxHashMap;

/// Root types whose link counts a destruction may read: for every destroyed place, the heap roots (and element
/// buffers) owned by its value, whose checks the destruction glue runs; and, if the destruction is `checked`, the
/// storage root containing the place itself (the code generator checks `root_of(place)`): the root types reached
/// through the place's last crossing, or the type of its base local if `counted_local` says that the local carries
/// a link count.
///
/// This is the one definition of "the roots a destruction inspects": the checks' own analysis
/// ([`group_inspected`]), the `destroys` summaries and the live-range exposure of uncounted holders all use it, so a
/// link that a check may observe is never treated as unobservable by another analysis. (Example: destroying the
/// fields of a partially moved owner parameter `p` checks the object `*p`, which a link parameter may alias.)
pub(crate) fn destruction_roots(
    rel: &TypeRel,
    body: &Body,
    places: &[Place],
    checked: bool,
    counted_local: &dyn Fn(Local) -> bool,
) -> TySet {
    let mut out = TySet::default();
    for p in places {
        match rel.place_ty(&body.locals, p) {
            Some(t) => out.extend(&rel.heap_roots_of_value(t)),
            None => out.extend(&TySet::all()),
        }
        if !checked {
            continue;
        }
        match rel.crossing_roots(&rel.last_crossing(&body.locals, p)) {
            Some(r) => out.extend(&r),
            None if p.global.is_none() && counted_local(p.local) => {
                out.set.insert(body.local(p.local).ty);
            }
            None => {}
        }
    }
    out
}

/// Root types whose link counts the test of `unlinked(place)` reads (D159): those a checked destruction of the
/// value at `place` reads, except that the root containing the place counts only if the place is a whole root
/// ([`Place::is_whole_root`]). For a field (`prev.next`), the test asks only about what the field owns, like the
/// check of an overwrite of the field, which moves the old value into a temporary and destroys that.
pub(crate) fn unlinked_test_roots(
    rel: &TypeRel,
    body: &Body,
    place: &Place,
    counted_local: &dyn Fn(Local) -> bool,
) -> TySet {
    destruction_roots(rel, body, std::slice::from_ref(place), place.is_whole_root(), counted_local)
}

/// Root types whose link counts the isolation check of the value at `place` reads (`RtOpKind::CheckIsolated`): the
/// heap roots the value owns, except shared-mutable objects, which the check does not enter; not the root
/// containing the place (all types if the value's type is unknown).
pub(crate) fn owned_roots(rel: &TypeRel, body: &Body, place: &Place) -> TySet {
    match rel.place_ty(&body.locals, place) {
        Some(ty) => unshared_heap_roots(rel, ty),
        None => TySet::all(),
    }
}

/// The heap roots a value of type `ty` owns, without shared-mutable objects.
fn unshared_heap_roots(rel: &TypeRel, ty: TyId) -> TySet {
    let mut heap = rel.heap_roots_of_value(ty);
    heap.set.retain(|t| !matches!(rel.kind(*t), TyKind::Sync { .. }));
    heap
}

/// Root types whose link counts a destruction group's check reads.
pub(crate) fn group_inspected(rel: &TypeRel, body: &Body, places: &[Place]) -> TySet {
    destruction_roots(rel, body, places, true, &|l| !body.uncounted_roots.contains(&l))
}

/// The type of the value the isolation check (`T`) of a context argument walks: the argument's type, or the target
/// of the link for a value used by link (`Read`, `Write`). `None` if the type is not known.
pub(crate) fn isolated_ty(rel: &TypeRel, body: &Body, mode: CaptureMode, arg: &Operand) -> Option<TyId> {
    let ty = rel.place_ty(&body.locals, arg.place()?)?;
    Some(match (mode, rel.kind(ty)) {
        (CaptureMode::Read | CaptureMode::Write, TyKind::Link { target, .. }) => *target,
        _ => ty,
    })
}

/// Root types whose link counts the isolation check of a context argument reads: the heap roots the value owns,
/// except shared-mutable objects, which the check does not enter (all types if the value's type is unknown). It
/// compares the count of each of them with the links found inside the value.
pub(crate) fn isolation_roots(rel: &TypeRel, body: &Body, mode: CaptureMode, arg: &Operand) -> TySet {
    match isolated_ty(rel, body, mode, arg) {
        Some(ty) => unshared_heap_roots(rel, ty),
        None => TySet::all(),
    }
}

/// Possible root types of the targets of the links a value of type `ty` holds: a link (or slice, or optional of
/// those), or a value that carries links (a struct, enum or array of links, also in heap storage it owns). Every
/// link of the value has one of the link types stored in it, so its target lies in a root that stores the link's
/// target type inline; all root types if the type is not known or holds no link type the analysis can name.
pub(crate) fn link_target_roots(rel: &TypeRel, ty: Option<TyId>) -> TySet {
    carried_roots(rel, ty, &|u| rel.containers(u))
}

/// The union of `roots_of(u)` over the target types `u` of the links a value of type `ty` carries
/// ([`TypeRel::carried_link_targets`]); all root types if they are not known.
fn carried_roots(rel: &TypeRel, ty: Option<TyId>, roots_of: &dyn Fn(TyId) -> TySet) -> TySet {
    let Some(ty) = ty else { return TySet::all() };
    if let Some(u) = link_target(rel, ty) {
        return roots_of(u);
    }
    match rel.carried_link_targets(ty) {
        Some(targets) if !targets.is_empty() => {
            let mut out = TySet::default();
            for u in targets {
                out.extend(&roots_of(u));
            }
            out
        }
        _ => TySet::all(),
    }
}

/// Possible root types of the link stored in a retained place. (A link without a known target may point anywhere.)
pub(crate) fn retain_roots(rel: &TypeRel, body: &Body, link: &Place, targets: Option<&BTreeSet<Tgt>>) -> TySet {
    let any = || link_target_roots(rel, rel.place_ty(&body.locals, link));
    match targets {
        Some(ts) if !ts.is_empty() => {
            let mut out = TySet::default();
            for t in ts {
                match t {
                    Tgt::Local(l) if body.uncounted_roots.contains(l) => {}
                    Tgt::Local(l) => {
                        out.set.insert(body.local(*l).ty);
                    }
                    _ => out.extend(&any()),
                }
            }
            out
        }
        _ => any(),
    }
}

/// The retains (`l`) of the program, split by the uncounted-holder analysis (`uncounted`, applied through
/// `Body::uncounted_links`).
#[derive(Debug, Default)]
pub(crate) struct Retains {
    /// retains of uncounted holders (their holders release nothing) and exposures to raw pointers that are only
    /// compared: they are erased
    pub uncounted: Vec<InstrId>,
    /// the other retains and exposures, with the possible root types of the link ([`retain_roots`])
    pub counted: Vec<(InstrId, TySet)>,
    /// the heap root types some counted retain may target ([`retain_heap_roots`])
    pub counted_heap: TySet,
}

impl Retains {
    /// Classifies the retains of all bodies (after `Body::uncounted_links` has been set).
    pub(crate) fn classify(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>, links: &HashMap<DefId, LocalLinks>) -> Retains {
        let mut out = Retains::default();
        for d in sorted_defs(bodies) {
            let body = &bodies[&d];
            let mut compared = None;
            for st in body.blocks.iter().flat_map(|bb| &bb.statements) {
                let StatementKind::Rt(op) = &st.kind else { continue };
                match &op.kind {
                    RtOpKind::Retain { link } => {
                        if link.whole_local().is_some_and(|l| body.uncounted_links.contains(&l)) {
                            out.uncounted.push(op.id);
                        } else {
                            let targets = links[&d].retains.get(&op.id).cloned().flatten();
                            out.counted_heap.extend(&retain_heap_roots(rel, body, link, targets.as_ref()));
                            out.counted.push((op.id, retain_roots(rel, body, link, targets.as_ref())));
                        }
                    }
                    // an exposure counts like a retain of the converted link: the links created again from the
                    // pointer count against the roots it may point into, unless the pointer is contained (only
                    // compared, or passed to a `@noescape` foreign function)
                    RtOpKind::Expose { link, pointer } => {
                        let compared = compared.get_or_insert_with(|| contained_pointers(rel, body));
                        if pointer.whole_local().is_some_and(|l| compared.contains(&l)) {
                            out.uncounted.push(op.id);
                        } else {
                            out.counted.push((op.id, retain_roots(rel, body, link, None)));
                        }
                    }
                    _ => {}
                }
            }
        }
        out
    }
}

/// Possible root types of the *heap* storage the link stored in a retained place may point into: like
/// [`retain_roots`], but links into locals of the body (`Tgt::Local`) are left out, and links of unknown origin
/// count by [`TypeRel::heap_containers`].
fn retain_heap_roots(rel: &TypeRel, body: &Body, link: &Place, targets: Option<&BTreeSet<Tgt>>) -> TySet {
    let any = || carried_roots(rel, rel.place_ty(&body.locals, link), &|u| rel.heap_containers(u));
    match targets {
        Some(ts) if !ts.is_empty() && ts.iter().all(|t| matches!(t, Tgt::Local(_))) => TySet::default(),
        _ => any(),
    }
}

/// Whether the links that a holder of type `ty` carries may point into heap storage of the types `roots`. Links that
/// lead to other links count as pointing anywhere.
pub(crate) fn may_link_into(rel: &TypeRel, ty: TyId, roots: &TySet) -> bool {
    let leads_on = match link_target(rel, ty) {
        Some(target) => rel.carries_links(target),
        None => rel.carried_link_targets(ty).is_none_or(|targets| targets.iter().any(|t| rel.carries_links(*t))),
    };
    leads_on || carried_roots(rel, Some(ty), &|u| rel.heap_containers(u)).intersects(roots)
}

/// The types a storage root of the program can have, for comparing the root-type sets of count updates and of
/// the operations that read counts.
///
/// The sets of [`TypeRel::containers`] hold, besides the root types a value can lie in, every type with generic
/// contents as a stand-in for "may hold anything". In a program whose bodies are all monomorphic
/// ([`TypeRel::monomorphic`]) no root has such a type: a root has one type, which mentions no type parameter, and
/// it lies in the set of every operation that may touch the root (for shared-mutable storage, whose links, owners
/// and variables name it by different types, because the sets are those of the value in it:
/// [`TypeRel::linked_storage`]). So an update can meet a reader only if the
/// concrete parts of their sets intersect ([`TypeRel::concrete_roots`]; the access checks compare their roots
/// with the views' in the same way). Without this, the stand-ins tie every retain to every other: one that is kept
/// would keep them all.
pub(crate) struct RootTypes<'r, 'a> {
    rel: &'r TypeRel<'a>,
    monomorphic: bool,
}

impl<'r, 'a> RootTypes<'r, 'a> {
    pub(crate) fn of(rel: &'r TypeRel<'a>, bodies: &FxHashMap<DefId, Body>) -> RootTypes<'r, 'a> {
        RootTypes { rel, monomorphic: rel.monomorphic(bodies) }
    }

    /// The part of `set` that roots can have (`set` itself where the program is not monomorphic, or where the set
    /// names no concrete type).
    pub(crate) fn of_set(&self, set: &TySet) -> TySet {
        if self.monomorphic { self.rel.concrete_roots(set) } else { set.clone() }
    }
}

/// Observation 2 for link counts. `inspected` are the root types whose counts remaining checks read; `retains`
/// the possible root types of every retain. Returns the retains that can be erased.
///
/// *Soundness.* Let `C` be the set of root types that no remaining check inspects and that no remaining retain may
/// target (computed as a fixpoint: a retain that is kept forces all its root types out of `C`). Objects of a type
/// in `C` never have their count incremented; their count is only decremented by releases (which cannot fail)
/// and never read. Erasing the retains whose root types all lie in `C` therefore changes no check outcome. Retains
/// into roots without a header are no-ops anyway.
pub(crate) fn erase_link_counts(inspected: &TySet, retains: &[(InstrId, TySet)]) -> Vec<InstrId> {
    let mut not_c = inspected.clone();
    loop {
        let mut changed = false;
        for (_, s) in retains {
            if s.intersects(&not_c) && !s.subset_of(&not_c) {
                not_c.extend(s);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    retains.iter().filter(|(_, s)| !s.intersects(&not_c)).map(|(id, _)| *id).collect()
}

/// The link target types (element types, for slices) whose releases are *unread*: code generation emits no release
/// for a link or slice of such a target type (`RootHeaders::unread_link_target`). `bodies` are the bodies as code
/// generation will see them, `read` the root types whose counts their operations read
/// (`verdicts::read_count_roots`). A target type `u` is unread if
///
/// 1. no operation reads the count of a root type that a link to a `u` may point into ([`TypeRel::containers`],
///    as far as roots can have it: [`RootTypes`]), and
/// 2. no retain or replacing store left in `bodies` is of a value that carries a link to a `u`
///    ([`TypeRel::carried_link_targets`]), or to the other shared-mutable type of the same storage
///    ([`TypeRel::linked_storage`]: a `&mut sync T` converts to a `&sync T`, which then releases what the
///    writable link's retain took).
///
/// *Soundness.* Both conditions are about the final program only. A release of a link `&u` (or of a slice of
/// `u`s) lowers the count of the root that contains its target, whose type is in `containers(u)`: the
/// over-approximation by which retains are erased ([`link_target_roots`]). By (1) no operation of the program reads
/// that count, so leaving the release out changes no check outcome. The counts that are read are changed only
/// through links whose target type has a root type that is read, and those keep their releases.
///
/// (2) keeps the counts that nothing reads consistent. The retains of single links to a `u` are erased where (1)
/// holds, except those kept for a root type that only the link-flow analysis names (a carrier has one target set
/// for all its links); and a retain that names a whole value (an enum payload, an inline optional) is kept for any
/// link in it. Without (2) such a retain would raise a count that nothing lowers again. With it, no count update
/// through a link to an unread `u` is left in the program at all.
pub(crate) fn unread_link_targets(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>, read: &TySet) -> BTreeSet<TyId> {
    let roots = RootTypes::of(rel, bodies);
    let target = |t: TyId| match rel.kind(t) {
        TyKind::Link { target: u, .. } | TyKind::Slice { elem: u, .. } => Some(*u),
        _ => None,
    };
    let types = (0..rel.tcx.typed.types.len() as u32).map(TyId);
    let is_read = |u: &TyId| roots.of_set(&rel.containers(*u)).intersects(read);
    let mut unread: BTreeSet<TyId> = types.filter_map(target).filter(|u| !is_read(u)).collect();
    for d in sorted_defs(bodies) {
        let body = &bodies[&d];
        for st in body.blocks.iter().flat_map(|bb| &bb.statements) {
            if unread.is_empty() {
                return unread;
            }
            let StatementKind::Rt(op) = &st.kind else { continue };
            let counted: &[&Place] = match &op.kind {
                RtOpKind::Retain { link } => &[link],
                RtOpKind::Replace { new, old } => &[new, old],
                _ => continue,
            };
            for place in counted {
                match rel.place_ty(&body.locals, place).and_then(|t| rel.carried_link_targets(t)) {
                    Some(retained) => {
                        let retained: BTreeSet<TyId> = retained.iter().map(|t| rel.linked_storage(*t)).collect();
                        unread.retain(|u| !retained.contains(&rel.linked_storage(*u)))
                    }
                    // a value of unknown contents may carry any link
                    None => unread.clear(),
                }
            }
        }
    }
    unread
}

/// The element buffer type `[E]` of a buffer place (or of a link to a buffer).
pub(crate) fn buffer_root(rel: &TypeRel, body: &Body, buf: &Place) -> Option<TyId> {
    let t = rel.place_ty(&body.locals, buf)?;
    match rel.kind(t) {
        TyKind::Buffer(_) => Some(t),
        TyKind::Link { target, .. } if matches!(rel.kind(*target), TyKind::Buffer(_)) => Some(*target),
        _ => None,
    }
}

/// Possible root types of the element buffer of a (possibly linked) buffer place (all types if unknown).
pub(crate) fn buffer_roots(rel: &TypeRel, body: &Body, buf: Option<&Place>) -> TySet {
    buf.and_then(|p| buffer_root(rel, body, p)).map(TySet::one).unwrap_or_else(TySet::all)
}
