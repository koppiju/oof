//! The operations of the library on the value a raw pointer points to ([`InPlace`]), behind `mem::destroy`,
//! `mem::destroy_all`, `mem::take` and the functions of `sal.heap` that free or move a block (book: `unsafe.md`, "Values
//! in raw memory").
//!
//! They use the steps by which the elements of a growable array are destroyed, moved out and freed: a destruction group
//! on the value, in place, whose lifetime check reads the links into the storage of the value. The value itself ends
//! with the group (or the move), so nothing is left behind that still counts a link: that is what a copy of the value
//! could not do for a value of a copy type that holds links.

use super::Builder;
use crate::datastructures::ir::hir::{ExprId, InPlace};
use crate::datastructures::ir::mir::{
    BlockEnd, Const, Operand, PartialMember, Place, Projection, RtKind, Rvalue, StatementKind,
};
use crate::datastructures::types::ty::{TyId, TyKind};

impl Builder<'_, '_> {
    /// `dest = op(args)` for the value at the raw pointer `args[0]`.
    pub(super) fn in_place_into(&mut self, dest: &Place, op: InPlace, args: &[ExprId]) {
        let TyKind::Raw { target, .. } = *self.kind(self.ty(args[0])) else { return };
        if op == InPlace::CountedSize {
            return self.counted_size_into(dest, target);
        }
        let value = self.eval_to_temp(args[0]).project(Projection::Deref);
        // A value that is never destroyed and has no payload ends without a trace: a link to it reads another value of
        // the same type later, but nothing that is gone.
        let ends = self.tcx.parts_may_end(target);
        let destroyed = self.tcx.needs_destroy(target);
        match op {
            InPlace::Destroy if ends => {
                let part = (!destroyed).then_some(PartialMember::Storage);
                self.end_value(value, part, "destroying the value at a raw pointer")
            }
            InPlace::DestroyAll => {
                let count = self.eval_to_temp(args[1]).local;
                if ends {
                    let part = Some(PartialMember::Elements(count));
                    self.end_value(value, part, "destroying the values at a raw pointer")
                }
            }
            InPlace::Destroy => {}
            InPlace::Take => {
                if ends {
                    let part = Some(PartialMember::Storage);
                    self.end_value(value.clone(), part, "moving the value at a raw pointer out of its storage");
                }
                self.assign(dest.clone(), Rvalue::Use(Operand::Move(value)));
            }
            InPlace::CheckFreed => {
                self.end_value(value, Some(PartialMember::Block(BlockEnd::Freed)), "freeing a heap block")
            }
            InPlace::CheckMoved => {
                self.end_value(value, Some(PartialMember::Block(BlockEnd::Moved)), "resizing a heap block")
            }
            InPlace::CountedSize => {}
        }
    }

    /// `dest = counted_size(p)` for values of type `target` ([`InPlace::CountedSize`]).
    fn counted_size_into(&mut self, dest: &Place, target: TyId) {
        let size = match self.tcx.parts_may_end(target) {
            true => Rvalue::SizeOf(target),
            false => Rvalue::Use(Operand::Const(Const::Int { value: 0, ty: self.tcx.typed.common.usize })),
        };
        self.assign(dest.clone(), size);
    }

    /// The destruction group of the value at `value`, which takes part in it as `part` says (none: as a whole).
    fn end_value(&mut self, value: Place, part: Option<PartialMember>, what: &str) {
        let partial = part.map(|part| (0, part)).into_iter().collect();
        let check = Some(self.site(RtKind::LifetimeCheck, format!("lifetime check: {what}")));
        self.push(StatementKind::DestroyGroup { places: vec![value], partial, check });
    }
}
