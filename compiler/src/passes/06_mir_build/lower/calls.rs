//! Calls: functions, constructors of structs and enum variants, and intrinsics.

use super::Builder;
use crate::datastructures::ir::hir::{ExprId, Intrinsic};
use crate::datastructures::ir::mir::{AggregateKind, Callee, Operand, Place, Rvalue, TerminatorKind};
use crate::datastructures::types::def::{DefId, DefKind};
use crate::datastructures::types::ty::TyId;

impl Builder<'_, '_> {
    /// A call terminator; the call's result is stored into `dest` (with its ownership bookkeeping).
    pub(super) fn emit_call(&mut self, dest: &Place, callee: Callee, args: Vec<Operand>) {
        // `pop` and `replace` return values taken out of (possibly heap) storage; other results come from a frame
        let from_heap = matches!(callee, Callee::Intrinsic { kind: Intrinsic::Pop | Intrinsic::Replace, .. });
        let next = self.new_block();
        self.terminate(TerminatorKind::Call { callee, args, destination: dest.clone(), target: next });
        self.cur = next;
        if let Some(ty) = self.tcx.place_ty_id(&self.body.locals, dest) {
            self.stored(dest, ty, from_heap);
        }
    }

    /// `(enum, variant index, discriminant, representation type)` of an enum variant.
    pub(super) fn variant_info(&self, vdef: DefId) -> Option<(DefId, u32, i128, TyId)> {
        if (vdef.0 as usize) >= self.tcx.program.defs.len() {
            return None;
        }
        let parent = self.tcx.program.def(vdef).parent?;
        let sig = self.tcx.typed.enums.get(&parent)?;
        let (vi, v) = sig.variants.iter().enumerate().find(|(_, v)| v.def == vdef)?;
        Some((parent, vi as u32, v.discriminant, sig.repr))
    }

    /// The constructor aggregate of a call to a struct or enum variant, if `callee` is one.
    fn constructor(&self, callee: DefId) -> Option<AggregateKind> {
        if (callee.0 as usize) >= self.tcx.program.defs.len() {
            return None;
        }
        match self.tcx.program.def(callee).kind {
            DefKind::Variant => Some(AggregateKind::Variant(callee)),
            DefKind::Struct => Some(AggregateKind::Struct(callee)),
            _ => None,
        }
    }

    /// `dest = callee(args)`: an intrinsic, a constructor or a function call.
    pub(super) fn call_into(&mut self, dest: &Place, callee: DefId, args: &[ExprId]) {
        if let Some(k) = self.tcx.program.intrinsics.get(&callee) {
            return self.intrinsic_into(dest, *k, args);
        }
        if let Some(kind) = self.constructor(callee) {
            let ops = args.iter().map(|a| self.operand(*a)).collect();
            self.assign(dest.clone(), Rvalue::Aggregate(kind, ops));
            return;
        }
        let ops: Vec<Operand> = args.iter().map(|a| self.call_arg(*a)).collect();
        self.emit_call(dest, Callee::Fn(callee), ops);
    }

    /// `dest = kind(args)` for an intrinsic, with the checks and bookkeeping of the values it stores.
    pub(super) fn intrinsic_into(&mut self, dest: &Place, kind: Intrinsic, args: &[ExprId]) {
        let callee = |site| Callee::Intrinsic { kind, site };
        match kind {
            Intrinsic::Println | Intrinsic::Print => {
                // printing reads its arguments; temporaries are destroyed at the end of the statement
                let ops = args
                    .iter()
                    .map(|a| match self.as_const(*a) {
                        Some(c) => Operand::Const(c),
                        None => Operand::Copy(self.place(*a)),
                    })
                    .collect();
                self.emit_call(dest, callee(None), ops);
            }
            Intrinsic::Len => {
                let p = self.link_target_place(args[0]);
                self.assign(dest.clone(), Rvalue::Len(p));
            }
            Intrinsic::Push | Intrinsic::Pop | Intrinsic::Replace | Intrinsic::Swap => {
                self.unsupported("`push`, `pop`, `replace` and `swap`")
            }
            Intrinsic::Join | Intrinsic::Cancel | Intrinsic::Cancelled => {
                self.unsupported("`Promise::join`, `Promise::cancel` and `cancelled`")
            }
        }
    }
}
