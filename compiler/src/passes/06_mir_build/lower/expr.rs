//! The expression dispatcher and assignments.

use super::Builder;
use super::field_conds::Written;
use super::places::IndexCheck;
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::hir::{Coercion, ExprId, ExprKind, Joint};
use crate::datastructures::ir::mir::{Callee, Operand, Place, Rvalue, StatementKind, TerminatorKind};
use crate::datastructures::types::ty::{TyId, TyKind};

/// A write of a joint assignment ([`Builder::joint_assign`]).
struct JointWrite {
    /// the expression of the place
    place: ExprId,
    /// the place and its new value
    written: Written,
    /// the bounds checks of the indexes in the place
    checks: Vec<IndexCheck>,
    ty: TyId,
    /// whether the old value is released before the write
    destroying: bool,
}

impl Builder<'_, '_> {
    /// Writes the value of `e` into the fresh place `dest`.
    pub(super) fn expr_into(&mut self, dest: &Place, e: ExprId) {
        self.with_origin(e, |this| {
            this.expr_kind_into(dest, e);
            if this.tail_leaves.contains(&e) {
                this.postcondition_obligation();
            }
        });
    }

    fn expr_kind_into(&mut self, dest: &Place, e: ExprId) {
        let hir = self.hir;
        match &hir.expr(e).kind {
            ExprKind::Block(b) => self.block_into(dest, b),
            ExprKind::Unsafe(x) => self.expr_into(dest, *x),
            ExprKind::Context { .. } => {
                let what = "a spawned block was not lifted before MIR construction";
                self.internal_error(what, "run `mir_build::lift` first")
            }
            ExprKind::Lambda { .. } => {
                self.internal_error("a lambda was not lifted before MIR construction", "run `mir_build::lift` first")
            }
            ExprKind::Closure { .. } => {
                let what = "a closure was not specialized before MIR construction";
                self.internal_error(what, "run `mir_build::lift` first")
            }
            ExprKind::Spawn { func, captures, executor } => self.spawn_into(dest, *func, captures, *executor),
            ExprKind::If { cond, then, else_ } => self.if_into(dest, cond, *then, *else_),
            ExprKind::Loop { body, invariant, measure } => {
                self.loop_into(dest, *body, (invariant.as_deref(), measure.as_deref()))
            }
            ExprKind::While { cond, body, invariant, measure } => {
                self.while_into(cond, *body, (invariant.as_deref(), measure.as_deref()))
            }
            ExprKind::For { binding, iter, body, collect, invariant } => {
                self.for_into(dest, (*binding, iter), *body, *collect, invariant.as_deref())
            }
            ExprKind::Match { scrutinee, arms } => self.match_into(dest, *scrutinee, arms),
            ExprKind::Lock { targets, body } => self.lock_into(dest, targets, *body),
            ExprKind::Return(v) => self.return_from(*v),
            ExprKind::Assume(c, claim) => self.assume_statement(*c, claim.as_deref()),
            ExprKind::Ensure(claim) => self.ensure(claim),
            ExprKind::Break { value } => self.break_from(*value),
            ExprKind::Continue => self.continue_in(),
            ExprKind::Handle { call, ok, handler } => self.handle_into(dest, *call, *ok, handler),
            ExprKind::Throw(error) => self.throw(*error),
            ExprKind::PanicWithError { error, text } => self.panic_with_error(*error, *text),
            ExprKind::Unreachable(reason) => self.unreachable(reason.clone()),
            ExprKind::PanicNamed(name) => self.terminate(TerminatorKind::Panic(format!("error {name}"))),
            ExprKind::Error => self.terminate(TerminatorKind::Panic("compile error".into())),
            ExprKind::Assign { op, place, value, joint } => self.assign_expr(*op, *place, *value, *joint),
            ExprKind::Binary { op: op @ (BinOp::And | BinOp::Or), lhs, rhs } => {
                self.short_circuit_into(dest, *op, |this| this.operand(*lhs), |this| this.expr_into(dest, *rhs))
            }
            ExprKind::Binary { op: BinOp::Coalesce, lhs, rhs } => self.coalesce_into(dest, *lhs, *rhs),
            ExprKind::Call { callee, args, .. } => self.call_into(dest, *callee, args),
            ExprKind::CallIndirect { callee, args } if let ExprKind::FnRef { def, .. } = hir.expr(*callee).kind => {
                self.call_into(dest, def, args)
            }
            ExprKind::CallIndirect { callee, args } => {
                let mut values = self.call_args(&[&[*callee], args.as_slice()].concat());
                let mut ops = values.split_off(1);
                let c = values.remove(0);
                self.indirect_call_obligations(hir.expr(*callee).ty, &mut ops, args);
                self.emit_call(dest, Callee::Indirect(c), ops);
            }
            ExprKind::Intrinsic { kind, args } => self.intrinsic_into(dest, *kind, args),
            // the collecting loop that fills the new growable array, the call of an implicit constructor
            ExprKind::Coerce { kind: Coercion::ToGrowable | Coercion::ImplicitInit, expr } => {
                self.expr_into(dest, *expr)
            }
            // a call's outcome stored as a result, a result widened (D228)
            ExprKind::Coerce { kind: Coercion::StoreResult | Coercion::ResultWiden, expr } => {
                self.store_result_into(dest, *expr)
            }
            ExprKind::New(x) if matches!(self.kind(hir.expr(e).ty), TyKind::Buffer(_)) => {
                self.buffer_literal_into(dest, *x)
            }
            ExprKind::New(x) => {
                let op = self.operand(*x);
                self.assign(dest.clone(), Rvalue::New(op));
            }
            ExprKind::Discard(x) | ExprKind::Leak(x) => {
                // evaluated into a temporary that is destroyed at the end of the statement (the address of a leaked
                // owning raw pointer needs no destruction)
                self.eval_to_temp(*x);
            }
            _ => {
                let rv = self.rvalue(e);
                self.assign(dest.clone(), rv);
            }
        }
    }

    /// `place = value` and `place op= value`, followed by the obligation of the condition of the variable written
    /// (D148), then by the destruction of the old value: its destructor may read the variable, and takes the condition
    /// for granted. The writes of a joint assignment are collected until its last one, which writes them all
    /// ([`Self::joint_assign`]).
    fn assign_expr(&mut self, op: Option<BinOp>, place: ExprId, value: ExprId, joint: Joint) {
        match joint {
            Joint::No => {
                let (p, released) = self.assign_value(op, place, value);
                let facts = if self.is_test_input(value) { Vec::new() } else { self.written(&p) };
                if let Some(released) = released {
                    self.push(StatementKind::OverwriteEnd(vec![released]));
                }
                self.facts(&facts);
            }
            Joint::Member => self.joint_writes.push((place, value)),
            Joint::Last => {
                let mut writes = std::mem::take(&mut self.joint_writes);
                writes.push((place, value));
                self.joint_assign(&writes);
            }
        }
    }

    /// Whether an assignment to a place of type `ty` has to release its old value ([`Self::release`]): the value owns
    /// something or counts a link.
    fn releases_old_value(&self, ty: TyId) -> bool {
        self.tcx.needs_destroy(ty) || self.tcx.holds_owners(ty)
    }

    /// `place = value` / `place op= value` without the obligation of a variable's condition; returns the place
    /// written and, if its old value was released, the place to end the assignment with
    /// ([`StatementKind::OverwriteEnd`]). Values that need destruction or hold owners are evaluated into a temporary
    /// first, then installed ([`Self::install`]).
    fn assign_value(&mut self, op: Option<BinOp>, place: ExprId, value: ExprId) -> (Place, Option<Place>) {
        let ty = self.ty(place);
        if let Some(op) = op {
            let v = self.value_before_place(value, place);
            let p = self.place(place);
            self.write_field_checked(&p, Rvalue::Binary(op, Operand::Copy(p.clone()), v), ty);
            return (p, None);
        }
        if !self.releases_old_value(ty) {
            let rv = if self.place_writes(place) {
                Rvalue::Use(self.value_before_place(value, place))
            } else {
                self.rvalue(value)
            };
            let p = self.place(place);
            if matches!(rv, Rvalue::Binary(..) | Rvalue::Unary(..)) {
                self.body.operation_spans.insert(self.origin.span, self.hir.expr(value).span);
            }
            self.write_field_checked(&p, rv, ty);
            return (p, None);
        }
        // right-hand side first, into a temporary
        let src = Place::local(self.temp(ty));
        self.expr_into(&src, value);
        let p = self.place(place);
        let released = self.install(place, &p, src, ty);
        (p, released)
    }

    /// Writes `rv` to `p` (of type `ty`), after the obligations of the conditions of the fields it lies in (D240,
    /// [`Self::field_obligations`]), which read the new value: a value that is not a place is computed into a
    /// temporary first.
    fn write_field_checked(&mut self, p: &Place, rv: Rvalue, ty: TyId) {
        if !self.in_field_with_condition(p) {
            return self.assign(p.clone(), rv);
        }
        let value = match rv {
            Rvalue::Use(op) if op.place().is_some() => op,
            rv => {
                let t = Place::local(self.temp(ty));
                self.assign(t.clone(), rv);
                Operand::Copy(t)
            }
        };
        self.field_obligations(&[Written { place: p.clone(), value: value.clone() }]);
        self.assign(p.clone(), Rvalue::Use(value));
    }

    /// Moves the value at `src` (of type `ty`) to the place `p` (of the place expression `place`), after
    /// [`Self::release`] and the obligations of the conditions of the fields `p` lies in (D240). If the value
    /// may contain a part of the path to `p`, the place is named by what the write leaves alone ([`Self::anchored`]),
    /// and the obligations, which name the fields as the program does, come before the release. Returns the place whose
    /// old value was released, if it was.
    fn install(&mut self, place: ExprId, p: &Place, src: Place, ty: TyId) -> Option<Place> {
        let target = self.anchored(p, &[ty]);
        let value = Operand::Move(src.clone());
        let released;
        if target == *p {
            released = self.release(place, p, &src, ty);
            self.write_field_checked(p, Rvalue::Use(value), ty);
        } else {
            self.field_obligations(&[Written { place: p.clone(), value: value.clone() }]);
            released = self.release(place, &target, &src, ty);
            self.assign(target.clone(), Rvalue::Use(value));
        }
        released.then_some(target)
    }

    /// Prepares moving the value at `src` (of type `ty`) to the place `p` (of the place expression `place`): the old
    /// value is released (`Drop` marker), then the ownership check of the install runs. Drop elaboration moves an old
    /// value whose destruction can be observed out of the place here and destroys it at the end of the assignment,
    /// after its last write ([`StatementKind::OverwriteEnd`], which the caller emits; book: `ownership/lifecycle.md`,
    /// "Overwriting"), so its destructor runs after the install and the check; owners the destructor moves are checked
    /// where it moves them. Any other old value is destroyed here, before the check. A place behind a raw pointer is
    /// written without destroying its old value (D139). Returns whether the old value was released.
    fn release(&mut self, place: ExprId, p: &Place, src: &Place, ty: TyId) -> bool {
        let released = !self.behind_raw_pointer(place);
        if released {
            self.push(StatementKind::Drop(p.clone()));
        }
        self.ownership_check(src, ty, p);
        released
    }

    /// The writes of a joint assignment (D240): each place with the temporary holding its value (the values have been
    /// computed). The places compute nothing but read their indexes (the type checker made sure), all before the first
    /// write; the obligations of the conditions of the fields they lie in, over the new values, come there too, those
    /// of the variables written after the last. The places are written in their order. Right before its write, the
    /// indexes of a place are checked and its old value is released ([`Self::release`]): an earlier write may have
    /// replaced the sequence the index leads into (`a, a[7] = new [1], 9`), under any name, so a check before all
    /// writes says nothing about this one. (A panic between the writes shows nobody the half-written places: it runs
    /// no destructor and ends the program.) The old values are destroyed together after the last write and the last
    /// obligation, in the order of the places ([`StatementKind::OverwriteEnd`]), so no destructor runs while the
    /// places are half written, and every condition holds when one runs (book: `expr/operators.md`, "Joint
    /// assignment").
    ///
    /// A place is named by what its own write leaves alone ([`Self::anchored`]). The fields of a struct value with
    /// conditions are all named before the first write if one of the writes may change the path to them: the
    /// obligations are about the struct value that the path leads to now.
    fn joint_assign(&mut self, writes: &[(ExprId, ExprId)]) {
        let mut writes: Vec<JointWrite> = writes
            .iter()
            .map(|(place, value)| {
                let ty = self.ty(*place);
                let destroying = self.releases_old_value(ty);
                let (target, checks) = self.place_with_checks(*place);
                let value = match self.operand(*value) {
                    // (moved also if the type is copyable: a link leaves its temporary, so its count moves along, and
                    // the old link is released like the old value of a single assignment, see `Self::assign_value`)
                    Operand::Copy(p) if destroying => Operand::Move(p),
                    value => value,
                };
                let written = Written { place: target, value };
                JointWrite { place: *place, written, checks, ty, destroying }
            })
            .collect();
        let all: Vec<Written> = writes.iter().map(|w| w.written.clone()).collect();
        let mut released = Vec::new();
        let conditioned = all.iter().any(|w| self.in_field_with_condition(&w.place));
        let ahead = conditioned && self.name_ahead(&mut writes);
        self.origin.joint_assignment = true;
        if ahead {
            self.field_obligations(&all);
        }
        for (k, JointWrite { place, written: mut w, checks, ty, destroying }) in writes.into_iter().enumerate() {
            for mut check in checks {
                check.origin.joint_assignment = k > 0;
                self.index_check(check);
            }
            if destroying && !ahead {
                w.place = self.anchored(&w.place, &[ty]);
            }
            if let (true, Operand::Move(src)) = (destroying, &w.value)
                && self.release(place, &w.place, src, ty)
            {
                released.push(w.place.clone());
            }
            if k == 0 && !ahead {
                self.field_obligations(&all);
            }
            self.assign(w.place, Rvalue::Use(w.value));
        }
        let joint: Vec<Place> = all.into_iter().map(|w| w.place).collect();
        let facts: Vec<_> = joint.iter().flat_map(|p| self.written_jointly(p, &joint)).collect();
        if !released.is_empty() {
            self.push(StatementKind::OverwriteEnd(released));
        }
        self.facts(&facts);
        self.origin.joint_assignment = false;
    }

    /// Names the places of `writes`, fields of one struct value, by what none of the writes changes; returns whether
    /// that was needed. The indexes in front of the last pointer of a path are checked now, since the pointer is read
    /// now. The checks of the others stay with their own write: an earlier write may replace the sequence they lead
    /// into.
    fn name_ahead(&mut self, writes: &mut [JointWrite]) -> bool {
        let types: Vec<TyId> = writes.iter().map(|w| w.ty).collect();
        if !writes.iter().any(|w| self.needs_anchor(&w.written.place, &types)) {
            return false;
        }
        for w in writes {
            if !self.needs_anchor(&w.written.place, &types) {
                continue;
            }
            let steps = self.last_pointer(&w.written.place).expect("a pointer on the path");
            let checks = std::mem::take(&mut w.checks).into_iter();
            let (in_front, behind): (Vec<_>, Vec<_>) = checks.partition(|c| c.is_in_front_of(steps));
            for check in in_front {
                self.index_check(check);
            }
            w.written.place = self.anchored(&w.written.place, &types);
            let pointer = w.written.place.local;
            w.checks = behind.into_iter().map(|c| c.through(pointer, steps)).collect();
        }
        true
    }
}
