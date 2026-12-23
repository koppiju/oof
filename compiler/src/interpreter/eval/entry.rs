//! Calls of single functions from outside the program (`oofc check-fn`, D-2026-12-21k): the globals are initialized
//! once, then each call starts from an empty call stack; a call that stops leaves its frames for
//! [`Machine::stop_frames`], which says where it stopped.

use super::Machine;
use super::scheduler::Task;
use crate::datastructures::types::def::DefId;
use crate::interpreter::StopFrame;
use crate::interpreter::limits::{Run, Stop};
use crate::interpreter::values::Val;

impl Machine<'_> {
    /// Initializes the globals before the first [`Machine::call_function`].
    pub(crate) fn start_calls(&mut self) -> Run<()> {
        self.init_globals()
    }

    /// Calls `f` with the scalar arguments `args` (integers, `u1`, `char`) from an empty call stack, with a step
    /// limit of its own, in the `main` task (reset: a call that stopped may have left locks or waits behind). Its
    /// result is dropped without running destructors (the heap it holds stays allocated). Once a call started tasks,
    /// the machine runs no further calls: their tasks and stacks would outlive it.
    pub(crate) fn call_function(&mut self, f: DefId, args: &[i128]) -> Run<()> {
        if self.tasks.len() > 1 || self.current != 0 {
            return Err(Stop::Unsupported("a further call after a call that started tasks".into()));
        }
        while !self.frames.is_empty() {
            self.pop_frame();
        }
        self.tasks[0] = Task::main();
        self.returned = None;
        self.steps = 0;
        let args = args.iter().map(|v| Val::Scalar(*v as u64)).collect();
        self.call_nested(f, args, None).map(|_| ())
    }

    /// The frames active where the last call stopped, outermost first: each function with the statement or
    /// terminator it executes (the callers execute their calls).
    pub(crate) fn stop_frames(&self) -> Vec<StopFrame> {
        let last = self.frames.len().saturating_sub(1);
        // (`Frame::stmt` is past the statement being executed; a caller with statements left runs a destructor of a
        // statement, one without them calls from its terminator)
        let position = |i: usize, stmt: usize, len: usize| {
            let at_statement = if i == last { !self.at_terminator } else { stmt < len };
            if at_statement { stmt.checked_sub(1) } else { None }
        };
        self.frames
            .iter()
            .enumerate()
            .map(|(i, f)| StopFrame {
                function: f.body.owner,
                block: f.block,
                statement: position(i, f.stmt, f.body.blocks[f.block].statements.len()),
            })
            .collect()
    }
}
