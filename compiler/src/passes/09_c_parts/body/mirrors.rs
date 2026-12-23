//! Ownership checks that walk mirrored back links (`c_parts::mirrors`), run by a helper of the LLVM backend.
use crate::datastructures::ir::mir::{Body, Place, Projection};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::c_parts::Cx;

impl Cx<'_> {
    /// The pointer place whose target is the storage root containing `place`, and the type of the target, if
    /// the root is reached through an owner or a link (the last dereference of the place).
    fn root_pointer(&self, body: &Body, place: &Place) -> Option<(Place, TyId)> {
        let tcx = self.tcx();
        let place = tcx.explicit_derefs(&body.locals, place);
        let at = place.projection.iter().rposition(|p| *p == Projection::Deref)?;
        let pointer = Place { projection: place.projection[..at].to_vec(), ..place };
        let ty = tcx.place_ty_id(&body.locals, &pointer)?;
        let ty = match tcx.kind(ty) {
            TyKind::Optional(inner) => *inner,
            _ => ty,
        };
        match tcx.kind(ty) {
            TyKind::Owner { target, .. } | TyKind::Link { target, .. } => Some((pointer, *target)),
            _ => None,
        }
    }

    /// The ownership check of the single owner `*value` (of the owner type `ty`) that is about to be installed into
    /// `destination` of `body` (whose root has the header `root`), following mirrored back links from the
    /// destination's root (`mirrors.rs`): the C statement, which names the start of the walk (the object the root
    /// pointer of the destination points to) by the expression `start` returns for that place; `None` if the value
    /// is not one owner whose object has an ownership parent, or the root has no back link the plan follows. Shared
    /// with the LLVM backend, which runs the statement in a helper (`passes::llvm`).
    pub(crate) fn mirror_owner_check(
        &mut self,
        body: &Body,
        ty: TyId,
        value: &str,
        destination: &Place,
        start: &mut dyn FnMut(&mut Self, &Place) -> String,
        (root, site): (&str, &str),
    ) -> Option<String> {
        let target = self.owner_target(ty)?;
        let object = self.object_parent_header(target, "o0")?;
        let (pointer, root_target) = self.root_pointer(body, destination)?;
        let up = self.mirror_walk(root_target)?;
        let cty = self.cty(root_target);
        let start = start(self, &pointer.project(Projection::Deref));
        let tcty = self.cty_ref(target);
        Some(format!(
            "{{ {tcty} *o0 = *({value}); if (o0) {{ {cty} *oof_s = &{start}; \
             const void *oof_l = {up}(oof_s, {object}, {site}); \
             if (oof_l) oofrt_check_not_ancestor({object}, \
             oof_l == (const void *)oof_s ? {root} : oofrt_root_at(oof_l), {site}); }} }}"
        ))
    }
}
