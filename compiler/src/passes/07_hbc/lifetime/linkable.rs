//! Linkable root types (type-level filter): the root types of heap objects into which some link of the program
//! may point, and the reasons reported for checks on them.

use std::collections::BTreeSet;

use crate::datastructures::instrumentation::{LinkOrigin, Reason, ReasonKind};
use crate::datastructures::ir::mir::{Body, StatementKind};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::hbc::types::{TySet, TypeRel};

/// The type a link (or slice, or optional of those) of type `ty` points to (the element type for slices).
pub(crate) fn link_target(rel: &TypeRel, ty: TyId) -> Option<TyId> {
    let t = match rel.kind(ty) {
        TyKind::Optional(i) => *i,
        _ => ty,
    };
    match rel.kind(t) {
        TyKind::Link { target, .. } => Some(*target),
        TyKind::Slice { elem, .. } => Some(*elem),
        _ => None,
    }
}

/// The link creations of the program (`&place`, slices): each with its function, its span and the root types of
/// the storage the link may point into, by the last crossing of the linked place.
pub(crate) struct LinkCreations(Vec<(LinkOrigin, TySet)>);

impl LinkCreations {
    pub(crate) fn of<'b>(rel: &TypeRel, bodies: impl Iterator<Item = &'b Body>) -> LinkCreations {
        let mut out = Vec::new();
        for body in bodies {
            for st in body.blocks.iter().flat_map(|bb| &bb.statements) {
                if let StatementKind::Assign(_, rv) = &st.kind
                    && let Some(place) = rv.linked_place()
                    && let Some(r) = rel.crossing_roots(&rel.last_crossing(&body.locals, place))
                {
                    out.push((LinkOrigin { owner: body.owner, span: st.origin.span }, r));
                }
            }
        }
        LinkCreations(out)
    }

    /// Root types of heap objects (and element buffers) into which some link of the program may point.
    pub(crate) fn roots(&self) -> TySet {
        let mut out = TySet::default();
        for (_, r) in &self.0 {
            out.extend(r);
        }
        out
    }

    /// The link creations that may point into a root of one of the types in `roots`, in program order.
    fn into(&self, roots: &TySet) -> Vec<LinkOrigin> {
        let mut out: Vec<LinkOrigin> = self.0.iter().filter(|(_, r)| r.intersects(roots)).map(|(o, _)| o.clone()).collect();
        out.sort();
        out.dedup();
        out
    }
}

/// Root types of heap objects (and element buffers) into which some link of the program may point.
pub(crate) fn linkable_roots<'b>(rel: &TypeRel, bodies: impl Iterator<Item = &'b Body>) -> TySet {
    LinkCreations::of(rel, bodies).roots()
}

/// Struct fields storing links that may point into a root of one of the types in `roots` (e.g. `Node.prev`), with
/// their names.
pub(crate) fn stored_link_fields(rel: &TypeRel, roots: &TySet) -> Vec<(DefId, String)> {
    let mut out = Vec::new();
    let mut structs: Vec<_> = rel.tcx.typed.structs.iter().collect();
    structs.sort_by_key(|(d, _)| **d);
    for (def, s) in structs {
        for f in &s.fields {
            if let Some(u) = link_target(rel, f.ty)
                && rel.containers(u).intersects(roots)
            {
                out.push((f.def, format!("`{}.{}`", rel.tcx.program.def(*def).name, f.name)));
            }
        }
    }
    out
}

/// The struct fields storing links in the heap objects that a value of type `ty` owns, with their names.
pub(crate) fn owned_link_fields(rel: &TypeRel, ty: TyId) -> Vec<(DefId, String)> {
    let mut out = Vec::new();
    for t in rel.stored_in_heap(ty) {
        let TyKind::Struct { def, .. } = rel.kind(t) else { continue };
        let Some(s) = rel.tcx.typed.structs.get(def) else { continue };
        let links = s.fields.iter().filter(|f| link_target(rel, f.ty).is_some());
        out.extend(links.map(|f| (f.def, format!("`{}.{}`", rel.tcx.program.def(*def).name, f.name))));
    }
    out.sort();
    out.dedup();
    out
}

/// Reasons why a heap root of one of the types `roots` may be linked (`counted`: the counted heap root types), with
/// the link creations that may point into it if `creations` are given.
pub(crate) fn heap_reasons(rel: &TypeRel, roots: &TySet, counted: &TySet, creations: Option<&LinkCreations>) -> Vec<Reason> {
    let mut hit = TySet { all: false, set: BTreeSet::new() };
    if roots.all || counted.all {
        hit = roots.clone();
    } else {
        hit.set = roots.set.intersection(&counted.set).copied().collect();
    }
    let names: Vec<String> = hit.set.iter().take(3).map(|t| format!("`{}`", rel.name(*t))).collect();
    let what = if names.is_empty() { "the destroyed objects".to_string() } else { format!("a {}", names.join(" or a ")) };
    let fields = stored_link_fields(rel, &hit);
    let origins = creations.map(|c| c.into(&hit)).unwrap_or_default();
    if fields.is_empty() {
        vec![Reason::new(ReasonKind::HeapTarget, format!("links may point into {what}")).origins(origins)]
    } else {
        let (defs, names): (Vec<DefId>, Vec<String>) = fields.into_iter().unzip();
        let detail = match names.split_last() {
            Some((last, [])) => format!("the field {last} can hold links into {what}"),
            Some((last, rest)) => format!("the fields {} and {last} can hold links into {what}", rest.join(", ")),
            None => unreachable!("`fields` is not empty"),
        };
        vec![Reason::new(ReasonKind::StoredLink, detail).about(defs).origins(origins)]
    }
}
