//! The reasons for moves ([`crate::utils::why_moved`]) in the errors of this pass.

use super::TyCx;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::{EnumSig, StructSig};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;
use crate::utils::why_moved::{self, MoveWorld};

impl TyCx<'_> {
    /// `d` with the reason why values of the type `ty` are moved, where the declaration does not make it obvious.
    pub(super) fn explain_move(&self, d: Diag, ty: TyId) -> Diag {
        why_moved::explain_move(&mut &*self, d, ty)
    }
}

impl MoveWorld for &TyCx<'_> {
    fn program(&self) -> &Program {
        self.program
    }

    fn struct_sig(&self, def: DefId) -> Option<&StructSig> {
        self.typed.structs.get(&def)
    }

    fn enum_sig(&self, def: DefId) -> Option<&EnumSig> {
        self.typed.enums.get(&def)
    }

    fn kind_of(&mut self, ty: TyId) -> TyKind {
        self.kind(ty).clone()
    }

    fn member_ty(&mut self, ty: TyId, _args: &[TyId]) -> TyId {
        // (the types are instances)
        ty
    }

    fn is_copy(&mut self, ty: TyId) -> bool {
        TyCx::is_copy(self, ty)
    }

    fn copied_silently(&mut self, ty: TyId) -> bool {
        TyCx::copied_silently(self, ty)
    }

    fn ty_text(&mut self, ty: TyId) -> String {
        self.ty_str(ty)
    }
}
