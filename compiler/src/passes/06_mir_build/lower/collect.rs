//! Collecting `for` loops (D65, book: `expr/control-flow.md`, "Collecting loops"): the value of each iteration's
//! body is stored in the loop's collection.
//!
//! - A growable array `[T]` is built in the loop's destination: it is created empty before the loop and every value
//!   is pushed onto it (only the payloads of `some` values for a filtering loop). These pushes have no relocation
//!   check: the buffer under construction has no name in the program, so no link into it can exist.
//! - An array `[T; N]` of plain copy elements (no links, nothing to destroy) is built in place in a temporary: the
//!   loop runs exactly `N` times without skipping, and iteration `k` writes element `k` (no bounds check is needed,
//!   `k < N` by construction). The temporary is moved into the destination after the loop. The definite
//!   initialization analysis does not track element writes, so the temporary counts as uninitialized until then; this
//!   is harmless because its elements need no destruction if the loop is left early (`return`, a thrown error).

use super::Builder;
use crate::datastructures::ir::hir::{Claim, Collect, ExprId};
use crate::datastructures::ir::mir::{Local, Operand, Place, Projection, Rvalue, StatementKind};
use crate::datastructures::types::ty::TyKind;

/// The collection a `for` loop stores the values of its body in, while the loop runs.
#[derive(Debug, Clone)]
pub(super) enum Collector {
    /// the growable array `buf` (the loop's destination); with `filter`, only the payloads of `some` values are pushed
    Buffer { buf: Place, filter: bool },
    /// the array under construction in the temporary `array`; `next` holds the index of the next element
    Array { array: Local, next: Local },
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
    /// Starts the collection of a `for` loop whose value goes to `dest` (before the loop, in the loop's scope).
    pub(super) fn start_collection(&mut self, dest: &Place, collect: Option<Collect>) -> Option<Collector> {
        match collect? {
            Collect::Buffer { filter } => {
                self.assign(dest.clone(), Rvalue::NewBuffer);
                Some(Collector::Buffer { buf: dest.clone(), filter })
            }
            Collect::Array => {
                let array = self.temp(self.place_ty_id(dest));
                let next = self.temp(self.tcx.typed.common.usize);
                self.push(StatementKind::Assign(Place::local(next), Rvalue::Use(self.usize_const(0))));
                Some(Collector::Array { array, next })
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
            Some(Collector::Array { array, next }) => {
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
    pub(super) fn finish_collection(&mut self, dest: &Place, collector: Option<&Collector>) {
        if let Some(Collector::Array { array, .. }) = collector {
            self.assign(dest.clone(), Rvalue::Use(Operand::Move(Place::local(*array))));
        }
    }
}
