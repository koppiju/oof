//! Mirrored links in bodies (`codegen::mirrors`): the moves out of owner fields that mirror a back link, which
//! clear the field, and ownership checks that walk mirrored back links.

use super::FnCx;
use crate::datastructures::ir::mir::{Body, Operand, Place, Projection, Rvalue, StatementKind};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::codegen::Cx;
use crate::passes::hbc::mirrors::field_of;

/// The position of a statement: its block and its index in the block.
pub(super) type Position = (usize, usize);

/// The C code around a statement that writes a field ([`Cx::assign_write`]).
#[derive(Debug, Default)]
pub(super) struct FieldWrite {
    /// opens a block that names the holder of the field `oof_x`
    pub before: String,
    /// clears the field and closes the block
    pub after: String,
}

/// The place a plain move reads: `x = move p` or `x = some(move p)`.
fn moved_place(rv: &Rvalue) -> Option<&Place> {
    match rv {
        Rvalue::Use(Operand::Move(p)) | Rvalue::Some(Operand::Move(p)) => Some(p),
        _ => None,
    }
}

/// The statement after the one at `at` in its block.
fn next_statement(body: &Body, at: Position) -> Option<&StatementKind> {
    body.blocks[at.0].statements.get(at.1 + 1).map(|st| &st.kind)
}

/// Whether `statement` sets the optional that `moved` is (or is the payload of) to `none`.
fn sets_none(statement: Option<&StatementKind>, moved: &Place) -> bool {
    let Some(StatementKind::SetNone(optional)) = statement else { return false };
    let payload = optional.project(Projection::Payload);
    optional == moved || payload == *moved
}

impl Cx<'_> {
    /// The code around the assignment `dest = rv` at `at` that keeps mirrors right: a move of an owner out of an
    /// owner field that mirrors a back link the ownership checks follow clears the field, so that the link is no
    /// longer mirrored by an owner that is gone.
    pub(super) fn assign_write(&mut self, f: &FnCx, at: Position, dest: &Place, rv: &Rvalue) -> Option<FieldWrite> {
        if self.mirrors.is_empty() || dest.whole_local().is_none() {
            return None;
        }
        let moved = moved_place(rv)?;
        let ((ty, field), holder) = field_of(&self.tcx(), f.body, moved)?;
        // a field that the next statement sets to `none` needs nothing more
        if !self.mirrors.cleared_when_moved(ty, field) || sets_none(next_statement(f.body, at), moved) {
            return None;
        }
        let cty = self.cty(ty);
        let pointer = format!("&{}", self.place(f, &holder).expr);
        let mut write = FieldWrite {
            before: format!("    {{ {cty} *oof_x = {pointer};\n"),
            after: format!("    oof_x->f{field} = NULL;\n"),
        };
        // in a destructor, which works on a copy of the destroyed value, also in the value itself
        let cell = holder.project(Projection::Field(field));
        let expr = self.place(f, &cell).expr;
        if let Some(original) = self.receiver_field_in_original(f, &cell, &expr) {
            write.after.push_str(&format!("    {original} = NULL;\n"));
        }
        write.after.push_str("    }\n");
        Some(write)
    }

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
