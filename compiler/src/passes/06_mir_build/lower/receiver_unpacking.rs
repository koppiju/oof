//! Unpacking the receiver of an `@implicit` destructor (book: `hbc/destruction.md`, "Partially moved objects").
//!
//! A destructor that unpacks `self` takes the destroyed value apart during the first phase of its destruction:
//! the parts become values of their own, destroyed (each with its lifetime check) when the destructor's bindings
//! end, and the destroyed value itself is left empty. Other destructors of the same destruction run in that phase too
//! and may follow links into the group, which must therefore not lead into the emptied value. The rule is static:
//! a type's destructor may unpack `self` only if no link of the program can point into the storage of a value of the
//! type (a link whose target type contains the type, or is contained in it, into a storage root that can hold a value
//! of the type). Links into the objects the value owns
//! are no concern: those objects live on in the bindings and are destroyed with a lifetime check.

use crate::datastructures::ir::mir::{Body, Local, Operand, Place, Projection, Rvalue, StatementKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::ModuleId;
use crate::datastructures::types::ty::TyId;
use crate::passes::mir_build::{PTy, TyCx};
use crate::utils::diag::Diag;

/// The receiver `self` of a destructor.
const RECEIVER: Local = Local(1);

/// One error per destructor that unpacks its receiver although values of its type may be linked (see the module
/// documentation). `bodies` are the lowered bodies with their modules.
pub(crate) fn unpacked_linked_receivers<'b>(
    tcx: &TyCx,
    bodies: impl IntoIterator<Item = (ModuleId, &'b Body)> + Clone,
) -> Vec<Diag> {
    let mut out = Vec::new();
    for (module, body) in bodies.clone() {
        let Some(def) = tcx.typed.implicit_destructor_owner(body.owner) else { continue };
        let Some(at) = receiver_unpacking(body) else { continue };
        let ty = body.local(RECEIVER).ty;
        let Some((link_module, link_span, target)) = first_link_into(tcx, ty, bodies.clone()) else { continue };
        let name = &tcx.program.def(def).name;
        let msg = format!("the destructor of `{name}` cannot unpack `self`: values of `{name}` may be linked");
        let d = Diag::error(module, at, msg)
            .label(link_module, link_span, format!("a link into a `{}` is created here", tcx.ty_str(target)))
            .note(
                "the other destructors of the same destruction run while this one does and may follow such a link, \
                 but unpacking takes the destroyed value apart",
            )
            .hint(format!(
                "use `self` in place and take its optional fields (`if some(x) = self.f {{ .. }}`), or make the \
                 destructor explicit (remove `@implicit`): then values of `{name}` are consumed by calling it"
            ));
        out.push(d);
    }
    out
}

/// The span of the unpacking of the receiver in a destructor body, if it unpacks it (`t = move self` into an unpacked
/// temporary).
fn receiver_unpacking(body: &Body) -> Option<Span> {
    let mut stmts = body.blocks.iter().flat_map(|bb| &bb.statements);
    stmts
        .find(|st| match &st.kind {
            StatementKind::Assign(dest, Rvalue::Use(Operand::Move(src))) => {
                *src == Place::local(RECEIVER) && dest.whole_local().is_some_and(|t| body.unpacked.contains(&t))
            }
            _ => false,
        })
        .map(|st| st.origin.span)
}

/// The first link creation of the program whose target may overlap the storage of a value of type `ty`: its module,
/// span and target type.
fn first_link_into<'b>(
    tcx: &TyCx,
    ty: TyId,
    bodies: impl IntoIterator<Item = (ModuleId, &'b Body)>,
) -> Option<(ModuleId, Span, TyId)> {
    let kind = tcx.kind(ty);
    for (module, body) in bodies {
        for st in body.blocks.iter().flat_map(|bb| &bb.statements) {
            let StatementKind::Assign(_, rv) = &st.kind else { continue };
            let Some(place) = rv.linked_place() else { continue };
            let Some(target) = tcx.place_ty_id(&body.locals, place) else { continue };
            let target_kind = tcx.kind(target);
            // the target lies in the storage root of the place: a `ty` value can only be there if the root holds one
            let roots = storage_root_types(tcx, body, place);
            let in_root = roots.into_iter().any(|r| tcx.reaches(r, false, &|k| k == kind));
            let overlaps = tcx.reaches(target, false, &|k| k == kind) || tcx.reaches(ty, false, &|k| k == target_kind);
            if in_root && overlaps {
                return Some((module, st.origin.span, target));
            }
        }
    }
    None
}

/// The types of the storage root a place lies in: the type of its variable, or the type after its last
/// dereference; the element type for the target of a slice or growable array.
fn storage_root_types(tcx: &TyCx, body: &Body, place: &Place) -> Vec<TyId> {
    let mut t = PTy::Ty(tcx.base_ty(&body.locals, place));
    let mut root = Some(t);
    for proj in &place.projection {
        t = tcx.project_ty(t, proj);
        if *proj == Projection::Deref {
            root = Some(t);
        }
    }
    match root {
        Some(PTy::Ty(r)) => vec![r],
        Some(PTy::Unsized { elem }) => vec![elem],
        _ => vec![],
    }
}
