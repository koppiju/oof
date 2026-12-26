//! The stack checks (`P`, book: `hbc/stack.md`) in the interpreter's own measure: its stack (`Limits::stack_bytes`)
//! and the sizes of its frames take the place of the thread's stack and the frame sizes of the C compiler.
//!
//! A function with a stack check fails it when it is entered with less than [`RESERVE`] bytes of the stack left, as
//! natively with less than the reserve; the reserve also covers the other functions of its cycle of calls, so a
//! recursion stops at its check instead of at the end of the interpreter's stack. A call that enters a recursion
//! whose depth a measure bounds checks that the rounds it may still run fit into the stack left: each round takes
//! the frames of the functions of the recursion.

use super::Machine;
use crate::datastructures::ir::mir::{BlockId, Operand};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::interpreter::limits::{Run, Stop};
use crate::utils::items;

/// The bytes of the stack a function with a stack check needs left when it is entered.
const RESERVE: u64 = 1 << 20;

/// The bytes of the interpreter's stack that a nested run ([`Machine::call_nested`]) takes besides its frames. It runs on
/// the host's stack, of which the thread of a test has 2 MiB: this ends a recursion through a C function or a destructor
/// after about 250 nested runs, and one took less than 4 KiB of the host's stack when this was measured.
const NESTED_RUN: u64 = 256 << 10;

impl<'a> Machine<'a> {
    /// The bytes that the active nested runs take of the stack, of all tasks: they share the host's stack.
    pub(crate) fn nested_bytes(&self) -> u64 {
        u64::from(self.nested_runs) * NESTED_RUN
    }

    /// The stack check of the function `def` when it is entered with its frame ending at `end` (with
    /// [`Self::nested_bytes`]): fails if the function checks the stack and less than [`RESERVE`] bytes would be left.
    pub(crate) fn check_stack_on_entry(&self, def: DefId, end: u64) -> Run<()> {
        if end.saturating_add(RESERVE) <= self.limits.stack_bytes {
            return Ok(());
        }
        match self.layouts.cx.stack_checks.get(&def) {
            Some(span) => Err(stack_exhausted(self, crate::datastructures::stack::STACK_CHECK_ID, def, *span)),
            None => Ok(()),
        }
    }

    /// The stack check before the call in the block `block` of the current frame with the arguments `args`, if the
    /// call enters a recursion bounded by a measure: the rounds left (the length of the sequence minus the position
    /// of the cursor), each the frames of the recursion's functions, and one more round must fit into the stack.
    pub(crate) fn check_stack_need(&mut self, block: BlockId, args: &[Operand]) -> Run<()> {
        let caller = self.frame().body.owner;
        let Some((k, _, check)) = self.layouts.cx.stack_needs.get(&(caller, block.0)).cloned() else {
            return Ok(());
        };
        let Some(link) = args.get(check.arg).and_then(Operand::place) else { return Ok(()) };
        let seq = self.place(&check.seq_place(link))?;
        let len = self.len(seq)?;
        let pos = self.operand(&Operand::Copy(check.pos_place(link)), None)?.bits();
        let funcs = self.stack_plan.measured.get(k).map(|m| m.funcs.clone()).unwrap_or_default();
        let frames = funcs.iter().filter_map(|f| self.bodies.get(f)).map(|b| self.frame_layout(b).size);
        let round = frames.fold(0u64, u64::saturating_add);
        let rounds = len.saturating_sub(pos).saturating_add(1);
        let room = self.limits.stack_bytes.saturating_sub(self.mem.stack_len() + self.nested_bytes());
        if rounds.saturating_mul(round) > room {
            return Err(stack_exhausted(self, &check.id, caller, check.span));
        }
        Ok(())
    }
}

/// The failure of the stack check `id` of the function `func` at `span`, as `oofrt_stack_fail` writes it.
fn stack_exhausted(m: &Machine, id: &str, func: DefId, span: Span) -> Stop {
    let item = items::item_path(m.program, func);
    let (file, line, col) = items::location(m.program, items::def_module(m.program, func), span.lo);
    Stop::Panic(format!("panic: runtime check {id} in {item} failed: the stack is exhausted\n  at {file}:{line}:{col}\n"))
}
