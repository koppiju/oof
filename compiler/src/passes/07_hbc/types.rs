//! Type-level queries used by the analyses: the kinds of types and the types of places.

use crate::datastructures::ir::mir::{LocalDecl, Place};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::mir_build::TyCx;

pub(crate) struct TypeRel<'a> {
    pub tcx: &'a TyCx<'a>,
}

impl<'a> TypeRel<'a> {
    pub fn new(tcx: &'a TyCx<'a>) -> TypeRel<'a> {
        TypeRel { tcx }
    }

    pub fn kind(&self, t: TyId) -> &'a TyKind {
        self.tcx.kind(t)
    }

    /// Type of a place, if sized.
    pub fn place_ty(&self, locals: &[LocalDecl], place: &Place) -> Option<TyId> {
        self.tcx.place_ty_id(locals, place)
    }

    pub fn is_int(&self, t: TyId) -> bool {
        matches!(self.kind(t), TyKind::Int(_))
    }
}
