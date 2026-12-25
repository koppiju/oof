//! Collecting `for` loops (D65, book: `expr/control-flow.md`, "Collecting loops"): the value of each iteration's
//! body is stored in the loop's collection.
//!
//! - A growable array `[T]` is built in the loop's destination: it is created empty before the loop and every value
//!   is pushed onto it (only the payloads of `some` values for a filtering loop). These pushes have no relocation
//!   check: the buffer under construction has no name in the program, so no link into it can exist.
//! - An array `[T; N]` of plain copy elements (no links, nothing to destroy) is built in place in a temporary:
//!   iteration `k` writes element `k`, and the temporary is moved into the destination after the loop. The type
//!   checker gives the loop this type if it counts `N` iterations, but the count is not trusted here: the writes go
//!   without a bounds check, and the array counts as full, only if the loop is seen here to store exactly `N`
//!   values ([`Builder::fills_array`]: the bounds are constants in their types, or the loop runs over an array, and
//!   no iteration is left early). Any other loop has a bounds check at every write and one after the loop, which
//!   fails if it stored fewer values. The definite initialization analysis does not track element writes, so the
//!   temporary counts as uninitialized until it is moved; this is harmless because its elements need no
//!   destruction if the loop is left early (`return`, a thrown error).

use super::Builder;
use crate::datastructures::ir::hir::{Claim, Collect, ExprId, ExprKind, ForIter};
use crate::datastructures::ir::mir::{Local, Operand, Place, Projection, Rvalue, StatementKind};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::type_checker::lints::constants::constant_values;

/// The collection a `for` loop stores the values of its body in, while the loop runs.
#[derive(Debug, Clone)]
pub(super) enum Collector {
    /// the growable array `buf` (the loop's destination); with `filter`, only the payloads of `some` values are pushed
    Buffer { buf: Place, filter: bool },
    /// the array under construction in the temporary `array`; `next` holds the index of the next element.
    /// `unproven`: the length of the array if the loop is not known to store exactly that many values; the writes
    /// are checked against it then, and the loop must have filled the array when it ends
    Array { array: Local, next: Local, unproven: Option<u64> },
}

/// The body of a `for` loop and the collection its values go to (`None`: the values are discarded).
#[derive(Debug, Clone)]
pub(super) struct ForBody<'h> {
    pub expr: ExprId,
    pub collector: Option<Collector>,
    /// the loop's invariant (D215)
    pub invariant: Option<&'h Claim>,
}

impl Builder<'_, '_> {
    /// Whether the loop over `iter` with the body `body` stores exactly `len` values: it runs `len` times and no
    /// iteration ends without storing its value (`break`, `continue`). An iteration that leaves the function or
    /// panics never shows the array.
    fn fills_array(&self, iter: &ForIter, body: ExprId, len: u64) -> bool {
        self.iterations(iter) == Some(len) && !self.jumps(body)
    }

    /// The number of iterations of a loop over `iter`, if it is a constant: a range whose bounds are constants,
    /// evaluated in their type as the loop evaluates them, or the elements of an array.
    fn iterations(&self, iter: &ForIter) -> Option<u64> {
        match iter {
            ForIter::Range { lo, hi, inclusive } => {
                let [lo, hi] = constant_values(self.tcx.typed, self.hir, [*lo, *hi]);
                u64::try_from((hi? - lo? + i128::from(*inclusive)).max(0)).ok()
            }
            ForIter::Elements { seq, .. } | ForIter::Consume { seq } => self.array_len(self.ty(*seq)),
            ForIter::RangeValue { .. } | ForIter::Next { .. } => None,
        }
    }

    /// The length of the array type `ty`, also behind links and owners.
    fn array_len(&self, ty: TyId) -> Option<u64> {
        match self.kind(ty) {
            TyKind::Array { len, .. } => len.known(),
            TyKind::Link { target, .. } | TyKind::Owner { target, .. } => self.array_len(*target),
            _ => None,
        }
    }

    /// Whether `e`, a part of the body of a loop, contains a `break` or `continue` of that loop. Those inside a loop
    /// in `e` belong to that one, also in the condition of a `while`; those in what a `for` loop runs over don't.
    fn jumps(&self, e: ExprId) -> bool {
        match &self.hir.expr(e).kind {
            ExprKind::Break { .. } | ExprKind::Continue => true,
            ExprKind::While { .. } | ExprKind::Loop { .. } => false,
            ExprKind::For { iter, .. } => match *iter {
                ForIter::Range { lo, hi, .. } => self.jumps(lo) || self.jumps(hi),
                ForIter::RangeValue { range: over }
                | ForIter::Elements { seq: over, .. }
                | ForIter::Consume { seq: over }
                | ForIter::Next { init: over, .. } => self.jumps(over),
            },
            kind => kind.children().0.into_iter().any(|c| self.jumps(c)),
        }
    }

    /// The bounds check `index < len` of a collecting loop whose count is not proven (`what` is checked).
    fn collection_check(&mut self, index: Operand, len: Operand, what: &str) {
        let usize = self.tcx.typed.common.usize;
        let (i, n) = (self.temp(usize), self.temp(usize));
        self.push(StatementKind::Assign(Place::local(i), Rvalue::Use(index)));
        self.push(StatementKind::Assign(Place::local(n), Rvalue::Use(len)));
        self.bounds_check(i, n, format!("bounds check: {what}"));
    }

    /// Starts the collection of the `for` loop over `iter` with the body `body`, whose value goes to `dest`
    /// (before the loop, in the loop's scope).
    pub(super) fn start_collection(
        &mut self,
        dest: &Place,
        collect: Option<Collect>,
        (iter, body): (&ForIter, ExprId),
    ) -> Option<Collector> {
        match collect? {
            Collect::Buffer { filter } => {
                self.assign(dest.clone(), Rvalue::NewBuffer);
                Some(Collector::Buffer { buf: dest.clone(), filter })
            }
            Collect::Array => {
                let ty = self.place_ty_id(dest);
                let len = self.array_len(ty).unwrap_or(0);
                let unproven = (!self.fills_array(iter, body, len)).then_some(len);
                let array = self.temp(ty);
                let next = self.temp(self.tcx.typed.common.usize);
                self.push(StatementKind::Assign(Place::local(next), Rvalue::Use(self.usize_const(0))));
                Some(Collector::Array { array, next, unproven })
            }
        }
    }

    /// Lowers one iteration of the body of a `for` loop and stores its value in the collection, if any.
    pub(super) fn for_body(&mut self, body: &ForBody) {
        match &body.collector {
            None => self.loop_body(body.expr),
            Some(Collector::Buffer { buf, filter }) => {
                self.temp_scope(|this| this.push_collected(buf.clone(), *filter, body.expr));
            }
            Some(Collector::Array { array, next, unproven }) => {
                if let Some(len) = unproven {
                    let (stored, len) = (Operand::Copy(Place::local(*next)), self.usize_const(u128::from(*len)));
                    self.collection_check(stored, len, "the array of a collecting loop has room for another value");
                }
                let elem = Place::local(*array).project(Projection::Index(*next));
                self.temp_scope(|this| this.expr_into(&elem, body.expr));
                self.increment(*next, self.usize_const(1));
            }
        }
    }

    /// Evaluates the body `value` of a collecting loop and pushes it onto `buf`; with `filter`, the body has an
    /// optional type and only the payload of `some` is pushed.
    fn push_collected(&mut self, buf: Place, filter: bool, value: ExprId) {
        let sink = Place::local(self.unit_sink);
        let v = self.eval_to_temp(value);
        if !filter {
            self.emit_push(&sink, buf, Operand::Move(v), None);
            return;
        }
        let payload_ty = match self.place_kind(&v) {
            Some(TyKind::Optional(t)) => *t,
            _ => self.tcx.typed.common.error,
        };
        let some = self.is_some(&v);
        let (push_bb, done) = (self.new_block(), self.new_block());
        self.branch(some, push_bb, done);
        self.cur = push_bb;
        let op = self.move_or_copy(v.project(Projection::Payload), payload_ty);
        let op = self.materialize(op, payload_ty);
        self.emit_push(&sink, buf, op, None);
        self.goto(done);
        self.cur = done;
    }

    /// Completes the collection of a `for` loop after the loop: an array built in a temporary is moved into `dest`.
    /// If the loop is not known to fill it, a check comes first that it is full: the index of its last element is
    /// below the number of values stored (the checked writes keep that number from exceeding the length).
    pub(super) fn finish_collection(&mut self, dest: &Place, collector: Option<&Collector>) {
        let Some(Collector::Array { array, next, unproven }) = collector else { return };
        if let Some(last) = unproven.and_then(|len| len.checked_sub(1)) {
            let (last, stored) = (self.usize_const(u128::from(last)), Operand::Copy(Place::local(*next)));
            self.collection_check(last, stored, "a collecting loop fills its array");
        }
        self.assign(dest.clone(), Rvalue::Use(Operand::Move(Place::local(*array))));
    }
}
