//! Links into heap objects: the types links point to, and the reasons reported for checks on heap roots.

use crate::datastructures::instrumentation::{Reason, ReasonKind};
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

/// Struct fields storing links that may point into a root of one of the types in `roots` (e.g. `Node.prev`).
pub(crate) fn stored_link_fields(rel: &TypeRel, roots: &TySet) -> Vec<String> {
    let mut out = Vec::new();
    let mut structs: Vec<_> = rel.tcx.typed.structs.iter().collect();
    structs.sort_by_key(|(d, _)| **d);
    for (def, s) in structs {
        for f in &s.fields {
            if let Some(u) = link_target(rel, f.ty)
                && rel.containers(u).intersects(roots)
            {
                out.push(format!("'{}.{}'", rel.tcx.program.def(*def).name, f.name));
            }
        }
    }
    out
}

/// Reasons why a heap root of one of the types `roots` may be linked.
pub(crate) fn heap_reasons(rel: &TypeRel, roots: &TySet) -> Vec<Reason> {
    let names: Vec<String> = roots.set.iter().take(3).map(|t| format!("'{}'", rel.name(*t))).collect();
    let what = if names.is_empty() { "the destroyed objects".to_string() } else { names.join(", ") };
    let fields = stored_link_fields(rel, roots);
    if fields.is_empty() {
        vec![Reason::new(
            ReasonKind::HeapTarget,
            format!("links may point into {what}; links into heap objects are counted at run time"),
        )]
    } else {
        vec![Reason::new(ReasonKind::StoredLink, format!("{} links may point into {what}", fields.join(", ")))]
    }
}
