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
//! operation changes the target type of a link value without being an origin. So if no remaining retain runs on
//! links to values of type `X`, no link to an `X` is ever counted, wherever it points.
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

use std::collections::{BTreeSet, HashMap};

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

/// Where links that may point inside a root come from: the target type of the links (`None`: not known) and the
/// root types they may point into.
struct Origin {
    target: Option<TyId>,
    roots: TySet,
}

/// The start root types of the program consisting of `bodies` (as code generation will translate them), whose
/// heap roots have the headers `headers`. See the module documentation.
pub(crate) fn of_headers(rel: &TypeRel, bodies: &HashMap<DefId, Body>, headers: &RootHeaders) -> BTreeSet<TyId> {
    let count_only: Vec<TyId> = headers.objects().filter(|(_, l)| *l == HeaderLayout::Count).map(|(t, _)| t).collect();
    start_roots(rel, bodies, &count_only)
}

/// The start root types among `candidates` (heap object types whose header is the count alone).
fn start_roots(rel: &TypeRel, bodies: &HashMap<DefId, Body>, candidates: &[TyId]) -> BTreeSet<TyId> {
    if candidates.is_empty() {
        return BTreeSet::new();
    }
    let counted = counted_targets(rel, bodies);
    let origins = origins(rel, bodies);
    let harmful = |t: TyId| {
        origins.iter().any(|o| {
            let counted = match o.target {
                Some(x) => counted.all || counted.set.contains(&x),
                None => !counted.is_empty(),
            };
            counted && (o.roots.all || o.roots.set.contains(&t))
        })
    };
    // the root type `[E]` of an owned growable array also names its element storage, which elements are linked in
    let object_only = |t: TyId| !matches!(rel.kind(t), TyKind::Buffer(_));
    candidates.iter().copied().filter(|t| object_only(*t) && !harmful(*t)).collect()
}

/// The target types of the links that the remaining retains count (all types if one of them is not known).
fn counted_targets(rel: &TypeRel, bodies: &HashMap<DefId, Body>) -> TySet {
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

/// The origins of the links that may point inside a root.
fn origins(rel: &TypeRel, bodies: &HashMap<DefId, Body>) -> Vec<Origin> {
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
                        out.extend(inside(rel, body, place).map(|roots| Origin { target, roots }));
                    }
                    Rvalue::SliceOf { place, .. } => {
                        let target = rel.place_ty(&body.locals, dest).and_then(|t| link_target(rel, t));
                        out.extend(inside(rel, body, place).map(|roots| Origin { target, roots }));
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
fn returns_known_links(bodies: &HashMap<DefId, Body>, callee: &Callee) -> bool {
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
