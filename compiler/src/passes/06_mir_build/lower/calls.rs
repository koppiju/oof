//! Calls: functions, constructors of structs and enum variants, and intrinsics.

use super::Builder;
use crate::datastructures::ir::hir::{ExprId, Intrinsic};
use crate::datastructures::ir::mir::{AggregateKind, Callee, Operand, Place, Projection, Rvalue, TerminatorKind};
use crate::datastructures::types::def::{DefId, DefKind};
use crate::datastructures::types::ty::TyId;

impl Builder<'_, '_> {
    /// A call terminator; the call's result is stored into `dest` (with its ownership bookkeeping). A call of a
    /// function returning `never` does not return: the code after it is unreachable.
    pub(super) fn emit_call(&mut self, dest: &Place, callee: Callee, args: Vec<Operand>) {
        // `pop` and `replace` return values taken out of (possibly heap) storage; other results come from a frame
        let from_heap = matches!(callee, Callee::Intrinsic { kind: Intrinsic::Pop | Intrinsic::Replace, .. });
        let next = self.new_block();
        self.terminate(TerminatorKind::Call { callee, args, destination: dest.clone(), target: next, lent: Vec::new() });
        self.cur = next;
        let Some(ty) = self.tcx.place_ty_id(&self.body.locals, dest) else { return };
        if ty == self.tcx.typed.common.never {
            self.terminate(TerminatorKind::Unreachable);
        } else {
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
            let mut ops = self.operands(args);
            if let AggregateKind::Struct(def) = kind {
                self.constructed(def, &mut ops);
            }
            self.assign(dest.clone(), Rvalue::Aggregate(kind, ops));
            return;
        }
        let mut ops = self.call_args(args);
        self.call_obligations(callee, &mut ops, args);
        self.recursive_call_measure(callee, &mut ops);
        self.emit_call(dest, Callee::Fn(callee), ops);
    }

    /// `dest = kind(args)` for an intrinsic, with the checks and bookkeeping of the values it stores.
    pub(super) fn intrinsic_into(&mut self, dest: &Place, kind: Intrinsic, args: &[ExprId]) {
        let callee = |site| Callee::Intrinsic { kind, site };
        match kind {
            Intrinsic::Println | Intrinsic::Print => {
                // printing reads its arguments; temporaries are destroyed at the end of the statement
                let ops = self
                    .in_order(args, |this, a| match this.as_const(a) {
                        Some(c) => Operand::Const(c),
                        None => Operand::Copy(this.place(a)),
                    })
                    .into_iter()
                    .map(|op| match op {
                        Operand::Move(stored) => Operand::Copy(stored),
                        op => op,
                    })
                    .collect();
                self.emit_call(dest, callee(None), ops);
            }
            Intrinsic::Len => {
                let p = self.link_target_place(args[0]);
                let len = match self.len_at_start(&p) {
                    Some(at_start) => Rvalue::Use(Operand::Copy(Place::local(at_start))),
                    None => Rvalue::Len(p),
                };
                self.assign(dest.clone(), len);
            }
            Intrinsic::Push => {
                let (buf, v) = self.place_after(self.link_target(args[0]), &args[1..], |this| this.call_arg(args[1]));
                self.push_onto(dest, buf, v);
            }
            Intrinsic::Pop => {
                let buf = self.link_target_place(args[0]);
                self.pop_from(dest, buf);
            }
            Intrinsic::Reserve => {
                // the argument is a link `&mut [T]`: a new one (`&mut v`) or a link value (`this`)
                let target = self.link_target(args[0]);
                let (mut buf, count) = self.place_after(target, &args[1..], |this| this.call_arg(args[1]));
                if target == args[0] {
                    buf = buf.project(Projection::Deref);
                }
                self.reserve_in(dest, buf, count);
            }
            Intrinsic::Replace | Intrinsic::Swap => {
                // the links are read (like the arguments of `print`), not moved into the intrinsic: their
                // temporaries keep their link counts until the end of the statement, which releases them
                let ops: Vec<Operand> = if kind == Intrinsic::Replace {
                    let (link, value) = self.place_after(args[0], &args[1..], |this| this.call_arg(args[1]));
                    vec![Operand::Copy(link), value]
                } else {
                    self.places_together(args, |this| args.iter().map(|a| Operand::Copy(this.place(*a))).collect())
                };
                if let (Some(a), Some(b)) = (ops.first().and_then(Operand::place), ops.get(1).and_then(Operand::place)) {
                    let target_a = a.project(Projection::Deref);
                    if kind == Intrinsic::Replace {
                        // `replace(&mut place, value)` moves `value` into `place`
                        self.intrinsic_install(b, &target_a);
                    } else {
                        self.swap_bookkeeping(target_a, b.project(Projection::Deref));
                    }
                }
                self.emit_call(dest, callee(None), ops);
            }
            Intrinsic::Join | Intrinsic::Cancel => self.join_into(dest, kind, args[0]),
            Intrinsic::Cancelled => self.emit_call(dest, callee(None), vec![]),
            Intrinsic::Unlinked | Intrinsic::Owns | Intrinsic::Unviewed | Intrinsic::Unlocked => {
                self.predicate_into(dest, kind, args)
            }
            // the operands of the `cix` intrinsics are copy values (numbers, raw pointers)
            Intrinsic::Cix(_) => {
                let ops = self.call_args(args);
                self.emit_call(dest, callee(None), ops);
            }
            Intrinsic::InPlace(op) => self.in_place_into(dest, op, args),
            // the type checker lowers `ignore(p)` to `ExprKind::Leak`
            Intrinsic::Ignore => {}
        }
    }

    /// `swap(&mut x, &mut y)` moves each value into the other place: both ownership checks see the parents before
    /// the swap, then both parents are updated.
    fn swap_bookkeeping(&mut self, a: Place, b: Place) {
        let Some(ty) = self.tcx.place_ty_id(&self.body.locals, &a) else { return };
        self.ownership_check(&a, ty, &b);
        self.ownership_check(&b, ty, &a);
        let ca = self.tcx.ownership_container(&self.body.locals, &a);
        let cb = self.tcx.ownership_container(&self.body.locals, &b);
        self.parent_update(&a, ty, cb, true);
        self.parent_update(&b, ty, ca, true);
    }
}
