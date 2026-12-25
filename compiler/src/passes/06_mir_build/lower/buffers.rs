//! Growable arrays: `push`, the fallible growth `buffer_reserve` and buffer literals `new [a, b]` / `new [e; n]`.
//!
//! A buffer literal is lowered to an empty buffer followed by one `push` per element, so that it gets exactly the
//! element storage and ownership bookkeeping of pushed elements (book: `types/arrays.md`, "Growable arrays").
//! These pushes have no relocation check: all elements are evaluated before the buffer is created, so no link into
//! the buffer under construction can exist.

use super::Builder;
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::hir::{ExprId, ExprKind, Intrinsic};
use crate::datastructures::ir::mir::{
    Callee, InstrId, Local, Operand, Place, Projection, RtKind, RtOp, RtOpKind, Rvalue, StatementKind,
};
use crate::datastructures::types::ty::TyKind;

impl Builder<'_, '_> {
    /// `push(buf, v)` storing its (unit) result into `dest`: installs the element in the buffer's element storage
    /// and emits the call with its relocation check site.
    pub(super) fn push_onto(&mut self, dest: &Place, buf: Place, v: Operand) {
        let desc = format!("relocation check: `push` onto `{}` may relocate its buffer", self.desc(&buf));
        let site = self.site(RtKind::RelocationCheck, desc);
        self.emit_push(dest, buf, v, Some(site));
    }

    /// `dest = pop(buf)`. Removing an element de-initializes its storage, so `pop` has the relocation check of `push`
    /// (book: `hbc/address-stability.md`): no link or slice may point into the element storage of a non-empty array.
    pub(super) fn pop_from(&mut self, dest: &Place, buf: Place) {
        let desc = format!("relocation check: `pop` from `{}` removes an element of its buffer", self.desc(&buf));
        let site = self.site(RtKind::RelocationCheck, desc);
        let callee = Callee::Intrinsic { kind: Intrinsic::Pop, site: Some(site) };
        self.emit_call(dest, callee, vec![Operand::Copy(buf)]);
    }

    /// The relocation check of a loop that moves the elements out of the growable array in `taken`, once before the
    /// first element (`seq` is the array as written). Moving the handle keeps the elements where they are, so links
    /// into them survive it; moving an element out de-initializes its storage, like `pop`. No link into the elements
    /// can appear during the loop: nothing names `taken`, and a link that leads to an element is one that the check
    /// has seen. Elements of a copy type stay in the array and end with it.
    pub(super) fn check_before_moving_elements(&mut self, taken: Local, seq: ExprId) {
        let TyKind::Buffer(elem) = *self.kind(self.body.locals[taken.0 as usize].ty) else { return };
        if self.tcx.is_copy(elem) {
            return;
        }
        let desc = match &self.hir.expr(seq).kind {
            ExprKind::Local(l) => format!("`{}`", self.hir.local(*l).name),
            _ => "a growable array".to_string(),
        };
        let desc = format!("relocation check: the loop moves the elements out of {desc}");
        let site = self.site(RtKind::RelocationCheck, desc);
        let op = RtOpKind::CheckBufferUnlinked { buffer: Place::local(taken) };
        self.push(StatementKind::Rt(RtOp { id: site, kind: op, test: None }));
    }

    /// `dest = buffer_reserve(buf, n)`: room for `n` more elements. Growing relocates the element storage, so it has
    /// the relocation check of `push`.
    pub(super) fn reserve_in(&mut self, dest: &Place, buf: Place, count: Operand) {
        let desc = format!("relocation check: growing `{}` may relocate its buffer", self.desc(&buf));
        let site = self.site(RtKind::RelocationCheck, desc);
        let callee = Callee::Intrinsic { kind: Intrinsic::Reserve, site: Some(site) };
        self.emit_call(dest, callee, vec![Operand::Copy(buf), count]);
    }

    /// `push(buf, v)` with the relocation check `site` (`None`: the buffer is known to be unlinked).
    pub(super) fn emit_push(&mut self, dest: &Place, buf: Place, v: Operand, site: Option<InstrId>) {
        if let Some(vp) = v.place() {
            // the element is stored in the element storage of the handle; its container is the handle's
            let element = self.buffer_handle(&buf).project(Projection::Deref);
            self.intrinsic_install(vp, &element);
        }
        let callee = Callee::Intrinsic { kind: Intrinsic::Push, site };
        self.emit_call(dest, callee, vec![Operand::Copy(buf), v]);
    }

    /// `dest = new [a, b, ..]` or `dest = new [e; n]` (`literal` is the list or repetition expression): all
    /// elements are evaluated first (like the operands of an aggregate), then pushed onto a new empty buffer.
    pub(super) fn buffer_literal_into(&mut self, dest: &Place, literal: ExprId) {
        let hir = self.hir;
        match &hir.expr(literal).kind {
            ExprKind::List(xs) => {
                let elems = self.call_args(xs);
                self.assign(dest.clone(), Rvalue::NewBuffer);
                for v in elems {
                    self.emit_push(&Place::local(self.unit_sink), dest.clone(), v, None);
                }
            }
            ExprKind::Repeat { elem, count } => self.repeat_into_buffer(dest, *elem, count.value()),
            _ => self.internal_error(
                "`new` of a growable array without a list or repetition",
                "the type checker only gives `new [..]` a buffer type",
            ),
        }
    }

    /// `dest = new [e; n]`: `e` (a copy value) is evaluated once and pushed `n` times by a counting loop.
    fn repeat_into_buffer(&mut self, dest: &Place, elem: ExprId, count: u64) {
        let ety = self.ty(elem);
        let v = self.operand(elem);
        let value = Place::local(self.temp(ety));
        self.assign(value.clone(), Rvalue::Use(v));
        self.assign(dest.clone(), Rvalue::NewBuffer);
        let usize = self.tcx.typed.common.usize;
        let i = self.temp(usize);
        self.push(StatementKind::Assign(Place::local(i), Rvalue::Use(self.usize_const(0))));
        let (header, body, exit) = (self.new_block(), self.new_block(), self.new_block());
        self.goto(header);
        self.cur = header;
        let more = self.compare(BinOp::Lt, Operand::Copy(Place::local(i)), self.usize_const(count as u128));
        self.branch(more, body, exit);
        self.cur = body;
        // each element is a copy of its own (links get their own contribution)
        let v = self.materialize(Operand::Copy(value), ety);
        self.emit_push(&Place::local(self.unit_sink), dest.clone(), v, None);
        self.increment(i, self.usize_const(1));
        self.goto(header);
        self.cur = exit;
    }
}
