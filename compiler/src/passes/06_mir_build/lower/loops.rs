//! `for` loops over integer ranges and over the elements of arrays, slices and growable arrays (collecting loops:
//! [`super::collect`]).

use super::Builder;
use super::collect::ForBody;
use super::scopes::{LoopCx, ScopeKind};
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::hir::{Collect, ElemAccess, ExprId, ForIter, Intrinsic, LocalId};
use crate::datastructures::ir::mir::{
    BlockId, Callee, Const, Local, Operand, Place, Projection, Rvalue, StatementKind,
};
use crate::datastructures::types::ty::TyKind;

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

/// The blocks of a `for` loop: the condition (`header`), the increment (`latch`, target of `continue`) and the
/// block after the loop (`exit`).
#[derive(Debug, Clone, Copy)]
struct LoopBlocks {
    header: BlockId,
    latch: BlockId,
    exit: BlockId,
}

impl Builder<'_, '_> {
    /// `bool` operand holding `a op b`.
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

    /// `for x in iter { body }`; a collecting loop (`collect`) writes its collection into `dest`.
    pub(super) fn for_into(
        &mut self,
        dest: &Place,
        binding: LocalId,
        iter: &ForIter,
        body: ExprId,
        collect: Option<Collect>,
    ) {
        self.push_scope(ScopeKind::Block);
        let body = ForBody { expr: body, collector: self.start_collection(dest, collect) };
        let body = &body;
        let blocks = LoopBlocks { header: self.new_block(), latch: self.new_block(), exit: self.new_block() };
        match iter {
            ForIter::Range { lo, hi, inclusive } => self.range_loop(binding, *lo, *hi, *inclusive, body, blocks),
            ForIter::Elements { seq, access } => {
                let mut base = self.place(*seq);
                if matches!(self.place_kind(&base), Some(TyKind::Link { .. } | TyKind::Owner(_))) {
                    base = base.project(Projection::Deref);
                }
                let mode = match access {
                    ElemAccess::Link { mutable } => ElemMode::Link { mutable: *mutable },
                    ElemAccess::Copy => ElemMode::Copy,
                };
                self.elements_loop(base, binding, mode, body, blocks);
            }
            ForIter::Consume { seq } => {
                // the sequence is moved into an unscoped temporary; its elements are moved out one by one, the
                // elements not reached (after `break`) are destroyed after the loop
                // (a consumed buffer is emptied after the loop and then destroyed with its scope, which frees
                // its storage)
                let sty = self.ty(*seq);
                let s =
                    if matches!(self.kind(sty), TyKind::Buffer(_)) { self.temp(sty) } else { self.temp_unscoped(sty) };
                self.temp_scope(|this| this.expr_into(&Place::local(s), *seq));
                self.elements_loop(Place::local(s), binding, ElemMode::Move, body, blocks);
            }
        }
        self.cur = blocks.exit;
        self.finish_collection(dest, body.collector.as_ref());
        self.pop_scope();
    }

    /// `for x in lo..hi` / `for x in lo..=hi` (the inclusive form tests for the last value before incrementing,
    /// so that it does not overflow at the maximum of the type).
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
        self.goto(blocks.header);
        self.cur = blocks.header;
        let (cur, last) = (Operand::Copy(Place::local(i)), Operand::Copy(Place::local(h)));
        let c = self.compare(if inclusive { BinOp::Le } else { BinOp::Lt }, cur.clone(), last.clone());
        let body_bb = self.new_block();
        self.branch(c, body_bb, blocks.exit);
        self.cur = body_bb;
        let lp = LoopCx { break_bb: blocks.exit, continue_bb: blocks.latch, dest: None, depth: self.scopes.len() };
        self.in_loop(lp, |this| {
            this.push_scope(ScopeKind::Block);
            let l = this.declare(binding);
            this.assign(Place::local(l), Rvalue::Use(cur.clone()));
            this.for_body(body);
            this.pop_scope();
        });
        self.goto(blocks.latch);
        self.cur = blocks.latch;
        if inclusive {
            let at_last = self.compare(BinOp::Eq, cur, last);
            let inc = self.new_block();
            self.branch(at_last, blocks.exit, inc);
            self.cur = inc;
        }
        let one = match self.kind(bty) {
            TyKind::Char => Const::Char(1),
            _ => Const::Int { value: 1, ty: bty },
        };
        self.increment(i, Operand::Const(one));
        self.goto(blocks.header);
    }

    /// `for x in base` over the elements of an array, slice or buffer place; `mode` says how `x` gets each element.
    fn elements_loop(&mut self, base: Place, binding: LocalId, mode: ElemMode, body: &ForBody, blocks: LoopBlocks) {
        let usize = self.tcx.typed.common.usize;
        let idx = self.temp(usize);
        self.push(StatementKind::Assign(Place::local(idx), Rvalue::Use(self.usize_const(0))));
        // a copying loop reads the length once: no link keeps the body from changing the container
        let fixed_len = (mode == ElemMode::Copy).then(|| self.len_of(&base));
        self.goto(blocks.header);
        self.cur = blocks.header;
        let len = fixed_len.unwrap_or_else(|| self.len_of(&base));
        let c = self.compare(BinOp::Lt, Operand::Copy(Place::local(idx)), Operand::Copy(Place::local(len)));
        let body_bb = self.new_block();
        // consuming loops: on `break`, skip the current (moved) element and destroy the rest
        let (done, brk) = match mode {
            ElemMode::Move => (self.new_block(), self.new_block()),
            _ => (blocks.exit, blocks.exit),
        };
        self.branch(c, body_bb, done);
        self.cur = body_bb;
        let elem = base.project(Projection::Index(idx));
        let lp = LoopCx { break_bb: brk, continue_bb: blocks.latch, dest: None, depth: self.scopes.len() };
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
        self.goto(blocks.latch);
        self.cur = blocks.latch;
        self.increment(idx, self.usize_const(1));
        self.goto(blocks.header);
        if mode == ElemMode::Move {
            self.cur = brk;
            self.increment(idx, self.usize_const(1));
            self.goto(done);
            self.drain_rest(&base, &elem, idx, len, done, blocks.exit);
        }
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

    /// After a consuming loop (from `done`): destroys the elements `idx..len` that were not moved out, then, for a
    /// growable array, forgets all elements (`pop` into a zero-sized destination only shortens the buffer).
    fn drain_rest(&mut self, base: &Place, elem: &Place, idx: Local, len: Local, done: BlockId, exit: BlockId) {
        let ety = self.place_ty_id(elem);
        self.cur = done;
        let more = self.compare(BinOp::Lt, Operand::Copy(Place::local(idx)), Operand::Copy(Place::local(len)));
        let drop_bb = self.new_block();
        let is_buffer = matches!(self.place_kind(base), Some(TyKind::Buffer(_)));
        let after = if is_buffer { self.new_block() } else { exit };
        self.branch(more, drop_bb, after);
        if is_buffer {
            self.cur = after;
            let n = self.len_of(base);
            let nonempty = self.compare(BinOp::Lt, self.usize_const(0), Operand::Copy(Place::local(n)));
            let pop_bb = self.new_block();
            self.branch(nonempty, pop_bb, exit);
            self.cur = pop_bb;
            let sink = Place::local(self.unit_sink);
            let pop = Callee::Intrinsic { kind: Intrinsic::Pop, site: None };
            self.emit_call(&sink, pop, vec![Operand::Copy(base.clone())]);
            self.goto(after);
        }
        self.cur = drop_bb;
        if !self.tcx.is_copy(ety) {
            self.temp_scope(|this| {
                let t = this.temp(ety);
                this.push(StatementKind::Assign(Place::local(t), Rvalue::Use(Operand::Move(elem.clone()))));
            });
        }
        self.increment(idx, self.usize_const(1));
        self.goto(done);
    }
}
