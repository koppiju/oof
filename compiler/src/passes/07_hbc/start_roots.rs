//! Start roots: the heap objects whose link count is found without registering them in the metadata table.
//!
//! With the metadata in a table, a heap root that some remaining check reads the count of is *registered* when it
//! is allocated: two bitmaps record which granules belong to it, so that the root of a link to any address inside
//! it can be found, and its count byte is marked as the start of a root. Registering and unregistering cost more
//! than the allocation's own bookkeeping saves on small objects (a list node, a tree node, a cache entry).
//!
//! The bitmaps are only needed for links that point *into* a root. A link to the first byte of a root finds the
//! count in the byte of that address. So a heap object type whose header is the count alone
//! ([`HeaderLayout::Count`]) and whose objects are only ever the target of counted links to their first byte is a
//! **start root type**: allocation marks the one count byte, freeing clears it, the bitmaps are not touched
//! (`oofrt_alloc_start`, `oofrt_free_start`).
//!
//! # The rule
//!
//! A link value comes into being at an *origin*:
//!
//! - `&place` where `place` ends at the dereference of an owner: the link points to the first byte of the heap
//!   object the owner owns — never inside a root;
//! - `&*l` for a link `l`: the same address as `l`, no new origin;
//! - any other `&place` or slice (a field, an element, a payload, the target of a raw pointer): the link may
//!   point inside the root that the place lies in — the root types of its last crossing;
//! - a value with links that comes from code without a body here (a foreign function, a call through a pointer,
//!   a cast, the parameters of a function that such code may call): anywhere.
//!
//! The count of a root changes only where a retain (or the retain of a replaced link) runs on a link, and a
//! release gives back what a retain of the same link value took. Links are typed by their target, and no
//! operation changes the target type of a link value without being an origin, except the conversion of a
//! `&mut sync X` to a `&sync X`. So if no remaining retain runs on links to values of type `X` (or of the other
//! shared-mutable type of the same storage, [`TypeRel::linked_storage`]), no link to an `X` is ever counted,
//! wherever it points.
//!
//! A heap object type `T` with the count-only header is a start root type unless some origin may point inside a
//! `T` root with a link whose target type some remaining retain counts.
//!
//! # Soundness
//!
//! Let `T` be a start root type and `o` one of its objects. Every count update that the registered program applies
//! to `o` comes from a retain or release of a link into `o` whose target type a remaining retain counts. By the
//! rule that link does not come from an origin that may point inside a `T` root, so it points to the first byte
//! of `o`, where the unregistered program finds the count byte of `o` (marked as a start by the allocation) — the
//! same update. A link of a target type that no retain counts is never retained; a release of it (after its
//! retains were erased) finds no root inside `o` and does nothing, where it lowered a count that — by the
//! erasure — no check of `o` could tell from the count without it. The checks of `o` read the count by the address
//! of `o`. The roots of other types keep their registration, and the granules of `o` belong to none of them. A
//! type with any other header field is no start root type, so nothing else looks `o` up.
//!
//! # Typed count updates
//!
//! The rule above is about the links that point *into* a `T` root, whatever their target type. Code generation
//! knows the other side: the target type of the link it updates the count of. A start root type `T` is a **start
//! link type** if, in addition, some remaining retain counts links to `T`, and every origin of a link whose target
//! type is `T` (or whose target type is not known) is `&*owner` or `&*link` — no `&place` of a variable, a field,
//! an element or a payload, no slice, no value from code without a body. Then every link to a `T` points to the
//! first byte of a heap object of type `T`: an owner `*T` only ever holds such an object (allocated as a start root
//! by `new`), and `&*link` keeps the address and the target type of a link that already does. The count update of
//! a link to a `T` can therefore skip the lookup (`oofrt_retain_start`, `oofrt_release_start`): the leaf exists
//! (the allocation created it) and the byte of the address is the count of the object, so the update is the one
//! the general update (`oofrt_retain_at`) makes there. The precondition is that the object is still alive at the
//! update, which the lifetime checks guarantee for every link whose count is applied; the runtime asserts the whole
//! precondition when the program is built with `--runtime-asserts` (`OOFRT_ASSERTS`).

use std::collections::BTreeSet;

use super::lifetime::link_target;
use super::types::{TySet, TypeRel};
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Body, Callee, Place, Projection, RtOpKind, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::layout::{HeaderLayout, RootHeaders};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::mir_build::PTy;
use crate::utils::fx_hash::FxHashMap;

/// Where links that may point elsewhere than to the first byte of a heap object come from: the target type of the
/// links (`None`: not known) and the root types they may point into (none for a link to a variable).
struct Origin {
    target: Option<TyId>,
    roots: TySet,
}

/// What the rule decides for a program: the start root types and, among them, the start link types (see the
/// module documentation).
#[derive(Debug, Default)]
pub(crate) struct StartRoots {
    /// the heap object types that are not registered in the table
    pub types: BTreeSet<TyId>,
    /// the start root types every link to which points to the first byte of a live object of the type
    pub links: BTreeSet<TyId>,
}

/// The start root types and start link types of the program consisting of `bodies` (as code generation will
/// translate them), whose heap roots have the headers `headers`. See the module documentation.
pub(crate) fn of_headers(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>, headers: &RootHeaders) -> StartRoots {
    let count_only: Vec<TyId> = headers.objects().filter(|(_, l)| *l == HeaderLayout::Count).map(|(t, _)| t).collect();
    start_roots(rel, bodies, &count_only)
}

/// The start root types and start link types among `candidates` (heap object types whose header is the count
/// alone).
fn start_roots(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>, candidates: &[TyId]) -> StartRoots {
    if candidates.is_empty() {
        return StartRoots::default();
    }
    let counted = counted_targets(rel, bodies);
    // a counted `&mut sync X` may have been converted to a `&sync X`: one storage, two target types
    let counted_storage: BTreeSet<TyId> = counted.set.iter().map(|x| rel.linked_storage(*x)).collect();
    let origins = origins(rel, bodies);
    let harmful = |t: TyId| {
        origins.iter().any(|o| {
            let counted = match o.target {
                Some(x) => counted.all || counted_storage.contains(&rel.linked_storage(x)),
                None => !counted.is_empty(),
            };
            counted && (o.roots.all || o.roots.set.contains(&t))
        })
    };
    // the root type `[E]` of an owned growable array also names its element storage, which elements are linked in
    let object_only = |t: TyId| !matches!(rel.kind(t), TyKind::Buffer(_));
    let types: BTreeSet<TyId> = candidates.iter().copied().filter(|t| object_only(*t) && !harmful(*t)).collect();
    // a link to a `T` that does not come from `&*owner` or `&*link` may point anywhere but to the start of a `T`
    let elsewhere = |t: TyId| origins.iter().any(|o| o.target.is_none_or(|x| x == t));
    let links = types.iter().copied().filter(|t| (counted.all || counted.set.contains(t)) && !elsewhere(*t)).collect();
    StartRoots { types, links }
}

/// The target types of the links that the remaining retains count (all types if one of them is not known).
fn counted_targets(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> TySet {
    let mut out = TySet::default();
    let mut add = |body: &Body, link: &Place| match rel.place_ty(&body.locals, link).map(|t| rel.carried_link_targets(t)) {
        Some(Some(targets)) => out.set.extend(targets),
        _ => out.all = true,
    };
    for body in bodies.values() {
        for st in body.blocks.iter().flat_map(|bb| &bb.statements) {
            if let StatementKind::Rt(op) = &st.kind {
                match &op.kind {
                    RtOpKind::Retain { link } | RtOpKind::Replace { new: link, .. } => add(body, link),
                    _ => {}
                }
            }
        }
    }
    out
}

/// The origins of the links that may point elsewhere than to the first byte of a heap object.
fn origins(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> Vec<Origin> {
    let mut out = Vec::new();
    // links in a value of the type that come from code the analysis does not see
    let foreign = |ty: Option<TyId>, out: &mut Vec<Origin>| match ty.map(|t| rel.carried_link_targets(t)) {
        Some(Some(targets)) => {
            out.extend(targets.into_iter().map(|x| Origin { target: Some(x), roots: TySet::all() }));
        }
        _ => out.push(Origin { target: None, roots: TySet::all() }),
    };
    let called_indirectly = rel.called_indirectly(bodies);
    for (def, body) in bodies {
        if called_indirectly.contains(def) {
            body.args().for_each(|a| foreign(Some(body.local(a).ty), &mut out));
        }
        for bb in &body.blocks {
            for st in &bb.statements {
                let StatementKind::Assign(dest, rv) = &st.kind else { continue };
                match rv {
                    Rvalue::Link { place, .. } if !points_to_start(rel, body, place) => {
                        let target = rel.place_ty(&body.locals, place);
                        out.push(Origin { target, roots: inside(rel, body, place).unwrap_or_default() });
                    }
                    Rvalue::SliceOf { place, .. } => {
                        let target = rel.place_ty(&body.locals, dest).and_then(|t| link_target(rel, t));
                        out.push(Origin { target, roots: inside(rel, body, place).unwrap_or_default() });
                    }
                    Rvalue::Cast(_, ty) if rel.carried_link_targets(*ty).is_none_or(|targets| !targets.is_empty()) => {
                        foreign(Some(*ty), &mut out)
                    }
                    _ => {}
                }
            }
            if let TerminatorKind::Call { callee, destination, .. } = &bb.terminator.kind
                && !returns_known_links(bodies, callee)
            {
                foreign(rel.place_ty(&body.locals, destination), &mut out);
            }
        }
    }
    out
}

/// Whether the links in the result of the call were made by the bodies of the program: the callee has a body, or
/// is an intrinsic that returns no link or one that was stored before (`pop`, `replace`).
fn returns_known_links(bodies: &FxHashMap<DefId, Body>, callee: &Callee) -> bool {
    match callee {
        Callee::Fn(f) => bodies.contains_key(f),
        Callee::Intrinsic { kind: Intrinsic::Cix(_), .. } | Callee::Indirect(_) => false,
        Callee::Intrinsic { .. } | Callee::Spawn(_) => true,
    }
}

/// The root types a link to `place` may point inside of; `None` if the place lies in a variable.
fn inside(rel: &TypeRel, body: &Body, place: &Place) -> Option<TySet> {
    rel.crossing_roots(&rel.last_crossing(&body.locals, place))
}

/// Whether a link to `place` points to the first byte of a heap object, or where another link points: the place
/// ends at the dereference of an owner or of a link.
fn points_to_start(rel: &TypeRel, body: &Body, place: &Place) -> bool {
    let tcx = rel.tcx;
    let place = tcx.explicit_derefs(&body.locals, place);
    if place.global.is_some() || place.projection.last() != Some(&Projection::Deref) {
        return false;
    }
    let mut t = PTy::Ty(tcx.base_ty(&body.locals, &place));
    for p in &place.projection[..place.projection.len() - 1] {
        t = tcx.project_ty(t, p);
    }
    // the pointer of an optional is dereferenced without naming its payload
    let PTy::Ty(pointer) = t else { return false };
    let pointer = match rel.kind(pointer) {
        TyKind::Optional(inner) => *inner,
        _ => pointer,
    };
    matches!(rel.kind(pointer), TyKind::Owner { .. } | TyKind::Link { .. })
}
