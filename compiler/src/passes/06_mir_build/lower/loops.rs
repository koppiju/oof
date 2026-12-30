//! `for` loops over integer ranges (written, or `Range` values) and over the elements of arrays, slices and growable
//! arrays (collecting loops: [`super::collect`]).

use super::Builder;
use super::collect::ForBody;
use super::scopes::{ConsumedSeq, LoopCx, ScopeKind};
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::hir::{Claim, Collect, ElemAccess, ExprId, ForIter, Intrinsic, LocalId, PatId};
use crate::datastructures::ir::mir::{
    BlockId, Callee, Const, Local, Operand, Place, Projection, Rvalue, StatementKind,
};
use crate::datastructures::types::generics::range_fields;
use crate::datastructures::types::ty::TyKind;
use crate::passes::mir_build::successors;

/// How the variable of a loop over the elements of a place gets each element.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ElemMode {
    /// a link to the element
    Link { mutable: bool },
    /// a copy of the element (the container stays usable)
    Copy,
    /// the element, moved out of the consumed container
    Move,
}

/// Whether a counting loop includes its last value `hi`.
#[derive(Debug, Clone)]
enum RangeEnd {
    /// `lo..hi`
    Excluded,
    /// `lo..=hi`
    Included,
    /// a `Range` value: included if the operand (its field `inclusive`) is true
    Flag(Operand),
}

/// The latch of a counting loop: at the end of an iteration it leaves the loop after the last value of an end that
/// may be included (to `exit`), and counts `counter` up by `one`; the next iteration starts at `header`.
#[derive(Debug, Clone)]
pub(super) struct CountLatch {
    pub counter: Local,
    last: Local,
    end: RangeEnd,
    one: Const,
    pub header: BlockId,
    exit: BlockId,
}

/// The blocks of a `for` loop: the condition (`header`), the increment (`latch`, target of `continue`) and the
/// block after the loop (`exit`).
#[derive(Debug, Clone, Copy)]
struct LoopBlocks {
    header: BlockId,
    latch: BlockId,
    exit: BlockId,
}

impl Builder<'_, '_> {
    /// `u1` operand holding `a op b`.
    pub(super) fn compare(&mut self, op: BinOp, a: Operand, b: Operand) -> Operand {
        let t = Place::local(self.temp(self.tcx.typed.common.bool));
        self.push(StatementKind::Assign(t.clone(), Rvalue::Binary(op, a, b)));
        Operand::Copy(t)
    }

    /// `counter = counter + one`.
    pub(super) fn increment(&mut self, counter: Local, one: Operand) {
        let c = Place::local(counter);
        self.push(StatementKind::Assign(c.clone(), Rvalue::Binary(BinOp::Add, Operand::Copy(c), one)));
    }

    /// `for x in iter [ensure invariant] { body }`; a collecting loop (`collect`) writes its collection into `dest`.
    pub(super) fn for_into(
        &mut self,
        dest: &Place,
        (binding, iter): (LocalId, &ForIter),
        body: ExprId,
        collect: Option<Collect>,
        invariant: Option<&Claim>,
    ) {
        let (ForIter::Range { hi: last, .. }
        | ForIter::RangeValue { range: last }
        | ForIter::Elements { seq: last, .. }
        | ForIter::Consume { seq: last }
        | ForIter::Next { init: last, .. }) = iter;
        self.loop_head(Some(*last));
        self.push_scope(ScopeKind::Block);
        let body = ForBody { expr: body, collector: self.start_collection(dest, collect, (iter, body)), invariant };
        let body = &body;
        let blocks = LoopBlocks { header: self.new_block(), latch: self.new_block(), exit: self.new_block() };
        match iter {
            ForIter::Range { lo, hi, inclusive } => self.range_loop(binding, *lo, *hi, *inclusive, body, blocks),
            ForIter::RangeValue { range } => self.range_value_loop(binding, *range, body, blocks),
            ForIter::Elements { seq, access } => {
                let mut base = self.place(*seq);
                if matches!(self.place_kind(&base), Some(TyKind::Link { .. } | TyKind::Owner { .. })) {
                    base = base.project(Projection::Deref);
                }
                let (mode, mutable) = match access {
                    ElemAccess::Link { mutable } => (ElemMode::Link { mutable: *mutable }, *mutable),
                    ElemAccess::Copy => (ElemMode::Copy, false),
                };
                let base = self.held_sequence(base, mutable);
                self.elements_loop(base, binding, mode, body, blocks);
            }
            ForIter::Consume { seq } => {
                // the sequence is moved into an unscoped temporary; its elements are moved out one by one, the
                // elements not reached (after `break`) are destroyed after the loop, where the storage of the
                // temporary ends (a consumed buffer is emptied after the loop and then destroyed with its scope,
                // which frees its storage)
                let sty = self.ty(*seq);
                let buffer = matches!(self.kind(sty), TyKind::Buffer(_));
                let s = if buffer { self.temp(sty) } else { self.temp_unscoped(sty) };
                self.temp_scope(|this| this.expr_into(&Place::local(s), *seq));
                // (elements of a copy type stay in the array and end with it)
                if let TyKind::Array { elem, .. } = self.kind(sty)
                    && !self.tcx.is_copy(*elem)
                {
                    self.body.unpacked.insert(s);
                }
                if buffer {
                    self.check_before_moving_elements(s, *seq);
                }
                self.elements_loop(Place::local(s), binding, ElemMode::Move, body, blocks);
                if !buffer {
                    self.cur = blocks.exit;
                    self.push(StatementKind::StorageDead(s));
                }
            }
            ForIter::Next { state, init, next, pat } => self.iterator_loop(*state, (*init, *next, *pat), body, blocks),
        }
        self.cur = blocks.exit;
        self.finish_collection(dest, body.collector.as_ref());
        self.pop_scope();
    }

    /// `for x in lo..hi` / `for x in lo..=hi`.
    fn range_loop(
        &mut self,
        binding: LocalId,
        lo: ExprId,
        hi: ExprId,
        inclusive: bool,
        body: &ForBody,
        blocks: LoopBlocks,
    ) {
        let bty = self.hir.local(binding).ty;
        let i = self.temp(bty);
        self.temp_scope(|this| this.expr_into(&Place::local(i), lo));
        let h = self.temp(bty);
        self.temp_scope(|this| this.expr_into(&Place::local(h), hi));
        let end = if inclusive { RangeEnd::Included } else { RangeEnd::Excluded };
        self.counting_loop(binding, (i, h), end, body, blocks);
    }

    /// `for x in r` over a `Range` value: the counting loop from `r.lo` to `r.hi`, including `r.hi` if
    /// `r.inclusive` is set; the range is evaluated once, before the loop.
    fn range_value_loop(&mut self, binding: LocalId, range: ExprId, body: &ForBody, blocks: LoopBlocks) {
        let r = self.temp(self.ty(range));
        self.temp_scope(|this| this.expr_into(&Place::local(r), range));
        let field = |index| Operand::Copy(Place::local(r).project(Projection::Field(index)));
        let bty = self.hir.local(binding).ty;
        let (i, h) = (self.temp(bty), self.temp(bty));
        self.assign(Place::local(i), Rvalue::Use(field(range_fields::LO)));
        self.assign(Place::local(h), Rvalue::Use(field(range_fields::HI)));
        self.counting_loop(binding, (i, h), RangeEnd::Flag(field(range_fields::INCLUSIVE)), body, blocks);
    }

    /// The loop that counts the local `i` up to the local `h`, binding `x` to each value. An end that may be
    /// included is tested for before the increment, so that counting up to the maximum of the type does not
    /// overflow: the latch leaves the loop after the iteration with `i == h`, which only an included end reaches.
    fn counting_loop(
        &mut self,
        binding: LocalId,
        (i, h): (Local, Local),
        end: RangeEnd,
        body: &ForBody,
        blocks: LoopBlocks,
    ) {
        let bty = self.hir.local(binding).ty;
        let one = match self.kind(bty) {
            TyKind::Char => Const::Char(1),
            _ => Const::Int { value: 1, ty: bty },
        };
        let latch = CountLatch { counter: i, last: h, end, one, header: blocks.header, exit: blocks.exit };
        let inv = self.loop_invariant(body.invariant, Some((binding, latch.clone())));
        self.enter_loop(inv.as_deref(), blocks.header);
        let (cur, last) = (Operand::Copy(Place::local(i)), Operand::Copy(Place::local(h)));
        let body_bb = self.new_block();
        self.test_counter(&cur, &last, &latch.end, body_bb, blocks.exit);
        self.cur = body_bb;
        let depth = self.scopes.len();
        let lp = LoopCx { break_bb: blocks.exit, continue_bb: blocks.latch, dest: None, depth, invariant: inv.clone() };
        self.in_loop(lp, |this| {
            this.push_scope(ScopeKind::Block);
            let l = this.declare(binding);
            this.assign(Place::local(l), Rvalue::Use(cur.clone()));
            this.for_body(body);
            this.pop_scope();
        });
        self.next_iteration(inv.as_deref(), self.end_of_body(body.expr), false, blocks.latch);
        // (an invariant that reads the counter runs the latch on every path into the next iteration itself)
        if inv.as_ref().is_none_or(|inv| !inv.runs_latch()) {
            // the exit after the last value of an included end skips the head, so it checks an assumed invariant
            let exit = match (&inv, &latch.end) {
                (Some(inv), RangeEnd::Included | RangeEnd::Flag(_)) => self.checked_exit(inv, blocks.exit),
                _ => blocks.exit,
            };
            self.cur = blocks.latch;
            self.count_latch(&CountLatch { exit, ..latch });
            self.goto(blocks.header);
        }
    }

    /// The latch `l` of a counting loop, from the current block: the exit after the last value of an included end,
    /// then the increment.
    pub(super) fn count_latch(&mut self, l: &CountLatch) {
        if !matches!(l.end, RangeEnd::Excluded) {
            let at_last = self.compare(BinOp::Eq, Operand::Copy(Place::local(l.counter)), Operand::Copy(Place::local(l.last)));
            let inc = self.new_block();
            self.branch(at_last, l.exit, inc);
            self.cur = inc;
        }
        self.increment(l.counter, Operand::Const(l.one.clone()));
    }

    /// The test of a counting loop's header: `cur < last` (`cur <= last` for an included end), and for an end that a
    /// flag includes `cur < last || flag && cur == last`; the body follows if it holds, else the loop is left.
    fn test_counter(&mut self, cur: &Operand, last: &Operand, end: &RangeEnd, body_bb: BlockId, exit: BlockId) {
        let op = if matches!(end, RangeEnd::Included) { BinOp::Le } else { BinOp::Lt };
        let c = self.compare(op, cur.clone(), last.clone());
        let RangeEnd::Flag(flag) = end else { return self.branch(c, body_bb, exit) };
        let (at_end, included) = (self.new_block(), self.new_block());
        self.branch(c, body_bb, at_end);
        self.cur = at_end;
        self.branch(flag.clone(), included, exit);
        self.cur = included;
        let at_last = self.compare(BinOp::Eq, cur.clone(), last.clone());
        self.branch(at_last, body_bb, exit);
    }

    /// `for x in it` over an iterator (D225): the iterator `init` is stored in `state` (destroyed with the loop's
    /// scope); each iteration matches `next` (`state.next()`) against `pat` (`some(x)`), the first `none` ends the
    /// loop, like `while some(x) = state.next() { .. }`.
    fn iterator_loop(
        &mut self,
        state: LocalId,
        (init, next, pat): (ExprId, ExprId, PatId),
        body: &ForBody,
        blocks: LoopBlocks,
    ) {
        let s = self.declare(state);
        self.temp_scope(|this| this.expr_into(&Place::local(s), init));
        let inv = self.loop_invariant(body.invariant, None);
        self.enter_loop(inv.as_deref(), blocks.header);
        let (depth, fail) = self.enter_pattern(pat, next);
        let lp = LoopCx { break_bb: blocks.exit, continue_bb: blocks.latch, dest: None, depth, invariant: inv.clone() };
        self.in_loop(lp, |this| this.for_body(body));
        self.cleanup(depth);
        self.next_iteration(inv.as_deref(), self.end_of_body(body.expr), false, blocks.latch);
        self.leave_failed_pattern(depth, fail);
        self.goto(blocks.exit);
        self.cur = blocks.latch;
        self.goto(blocks.header);
    }

    /// `for x in base` over the elements of an array, slice or buffer place; `mode` says how `x` gets each element.
    fn elements_loop(&mut self, base: Place, binding: LocalId, mode: ElemMode, body: &ForBody, blocks: LoopBlocks) {
        let usize = self.tcx.typed.common.usize;
        let idx = self.temp(usize);
        self.push(StatementKind::Assign(Place::local(idx), Rvalue::Use(self.usize_const(0))));
        // a copying loop reads the length once: no link keeps the body from changing the container
        let fixed_len = (mode == ElemMode::Copy).then(|| self.len_of(&base));
        let inv = self.loop_invariant(body.invariant, None);
        self.enter_loop(inv.as_deref(), blocks.header);
        let len = fixed_len.unwrap_or_else(|| self.len_of(&base));
        if mode == ElemMode::Move {
            let seq = ConsumedSeq { base: base.clone(), idx, len };
            self.scopes.last_mut().expect("the loop's scope").consumed.push(seq);
        }
        let c = self.compare(BinOp::Lt, Operand::Copy(Place::local(idx)), Operand::Copy(Place::local(len)));
        let body_bb = self.new_block();
        // consuming loops: the rest of the elements is destroyed after `break`
        let (done, brk) = match mode {
            ElemMode::Move => (self.new_block(), self.new_block()),
            _ => (blocks.exit, blocks.exit),
        };
        self.branch(c, body_bb, done);
        self.cur = body_bb;
        let elem = base.project(Projection::Index(idx));
        let depth = self.scopes.len();
        let lp = LoopCx { break_bb: brk, continue_bb: blocks.latch, dest: None, depth, invariant: inv.clone() };
        self.in_loop(lp, |this| {
            this.push_scope(ScopeKind::Block);
            let l = this.declare(binding);
            let value = match mode {
                ElemMode::Link { mutable } => {
                    this.element_bounds_check(&base, idx, len);
                    Rvalue::Link { mutable, place: elem.clone() }
                }
                ElemMode::Copy => {
                    let current = this.len_of(&base);
                    this.element_bounds_check(&base, idx, current);
                    Rvalue::Use(Operand::Copy(elem.clone()))
                }
                ElemMode::Move => {
                    let ty = this.body.locals[l.0 as usize].ty;
                    let copy = this.tcx.is_copy(ty);
                    Rvalue::Use(if copy { Operand::Copy(elem.clone()) } else { Operand::Move(elem.clone()) })
                }
            };
            this.assign(Place::local(l), value);
            this.for_body(body);
            this.pop_scope();
        });
        self.next_iteration(inv.as_deref(), self.end_of_body(body.expr), false, blocks.latch);
        self.cur = blocks.latch;
        self.increment(idx, self.usize_const(1));
        self.goto(blocks.header);
        if mode == ElemMode::Move {
            self.scopes.last_mut().expect("the loop's scope").consumed.pop();
            self.finish_consumed(&ConsumedSeq { base, idx, len }, done, brk, blocks.exit);
        }
    }

    /// The place a loop iterating in place reads its elements from, in every round: `base` itself if it stays the
    /// same storage whatever the body does, otherwise the target of a link to `base` created before the loop and held
    /// until its end. The loop checks only once that `base` exists (the payload of an optional is `some`, an index
    /// is in bounds); the held link lets the analyses see that the body must not change that (a variant change of
    /// the enum whose payload holds the sequence, a growable array shrinking under an element holding it).
    fn held_sequence(&mut self, base: Place, mutable: bool) -> Place {
        if self.stays_in_place(&base) {
            return base;
        }
        let ty = self.tcx.place_ty_id(&self.body.locals, &base).expect("the type of an iterated sequence");
        let link_ty = self.tcx.typed.types.find(&TyKind::Link { mutable, target: ty });
        let held = self.temp(link_ty.expect("the link to a sequence is interned by `mir_build::lift`"));
        self.assign(Place::local(held), Rvalue::Link { mutable, place: base });
        Place::local(held).project(Projection::Deref)
    }

    /// Whether every projection of `base` names the same storage in every round of a loop, whatever the body
    /// writes: fields, elements of arrays and the targets of pointers are read again where they are; an element of a
    /// growable array or slice may be gone, and the payload of an enum or optional may have changed its variant.
    fn stays_in_place(&self, base: &Place) -> bool {
        let mut prefix = Place { projection: Vec::new(), ..base.clone() };
        for p in &base.projection {
            let stays = match p {
                Projection::Field(_) | Projection::ConstIndex(_) | Projection::Deref => true,
                Projection::Index(_) => matches!(self.place_kind(&prefix), Some(TyKind::Array { .. })),
                Projection::Payload | Projection::Downcast(_) | Projection::ErrorValue => false,
            };
            if !stays {
                return false;
            }
            prefix = prefix.project(p.clone());
        }
        true
    }

    /// A temporary holding the length of the sequence at `base`.
    fn len_of(&mut self, base: &Place) -> Local {
        let len = self.temp(self.tcx.typed.common.usize);
        self.push(StatementKind::Assign(Place::local(len), Rvalue::Len(base.clone())));
        len
    }

    /// The bounds check of the access to the element `idx` of `base`, whose length is in `len`.
    fn element_bounds_check(&mut self, base: &Place, idx: Local, len: Local) {
        let desc = format!("bounds check: element of `{}`", self.desc(base));
        self.bounds_check(idx, len, desc);
    }

    /// After a consuming loop over `seq`: it ends at `done` when every element has been moved out, and at `brk`
    /// when `break` leaves it in the element `seq.idx`; then the elements after it are destroyed (no code is
    /// emitted for that if the loop has no `break`: linear elements cannot be destroyed). A growable array then
    /// forgets its (moved-out) elements, so that destroying it only frees its storage: it is known to be empty.
    fn finish_consumed(&mut self, seq: &ConsumedSeq, done: BlockId, brk: BlockId, exit: BlockId) {
        let forget = self.new_block();
        self.cur = done;
        self.goto(forget);
        self.cur = brk;
        if self.body.blocks.iter().any(|bb| successors(&bb.terminator.kind).any(|b| b == brk)) {
            self.destroy_unreached(seq);
        }
        self.goto(forget);
        self.forget_elements(&seq.base, forget, exit);
    }

    /// Leaving the scope of a consuming loop over `seq` from inside its body (`return`, a thrown or forwarded
    /// error): destroys the elements not reached, and a growable array forgets its elements before it is destroyed.
    pub(super) fn leave_consumed(&mut self, seq: &ConsumedSeq) {
        self.destroy_unreached(seq);
        let (forget, next) = (self.new_block(), self.new_block());
        self.goto(forget);
        self.forget_elements(&seq.base, forget, next);
        self.cur = next;
    }

    /// From the current block, where the element `seq.idx` has been moved out: destroys the elements after it, up
    /// to `seq.len`; continues in a new current block.
    fn destroy_unreached(&mut self, seq: &ConsumedSeq) {
        let elem = seq.base.project(Projection::Index(seq.idx));
        let ety = self.place_ty_id(&elem);
        self.increment(seq.idx, self.usize_const(1));
        let (test, drop_bb, next) = (self.new_block(), self.new_block(), self.new_block());
        self.goto(test);
        self.cur = test;
        let more = self.compare(BinOp::Lt, Operand::Copy(Place::local(seq.idx)), Operand::Copy(Place::local(seq.len)));
        self.branch(more, drop_bb, next);
        self.cur = drop_bb;
        if !self.tcx.is_copy(ety) {
            self.temp_scope(|this| {
                let t = this.temp(ety);
                this.push(StatementKind::Assign(Place::local(t), Rvalue::Use(Operand::Move(elem))));
            });
        }
        self.increment(seq.idx, self.usize_const(1));
        self.goto(test);
        self.cur = next;
    }

    /// At `at`: a growable array at `base` forgets all its elements (`pop` into a zero-sized destination only
    /// shortens it) until its length is 0, then continues at `exit`; for an array, nothing is to be done.
    fn forget_elements(&mut self, base: &Place, at: BlockId, exit: BlockId) {
        self.cur = at;
        if !matches!(self.place_kind(base), Some(TyKind::Buffer(_))) {
            self.goto(exit);
            return;
        }
        let n = self.len_of(base);
        let nonempty = self.compare(BinOp::Lt, self.usize_const(0), Operand::Copy(Place::local(n)));
        let pop_bb = self.new_block();
        self.branch(nonempty, pop_bb, exit);
        self.cur = pop_bb;
        let sink = Place::local(self.unit_sink);
        let pop = Callee::Intrinsic { kind: Intrinsic::Pop, site: None };
        self.emit_call(&sink, pop, vec![Operand::Copy(base.clone())]);
        self.goto(at);
    }
}
