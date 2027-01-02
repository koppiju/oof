//! Calls of single functions from outside the program (`oofc check-fn`, D-2026-12-21k): the globals are initialized
//! once, then each call starts from an empty call stack; a call that stops leaves its frames for
//! [`Machine::stop_frames`], which says where it stopped.

use super::Machine;
use super::scheduler::Task;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyKind;
use crate::interpreter::{Argument, StopFrame};
use crate::interpreter::limits::{OnlyAtRunTime, Run, Stop};
use crate::interpreter::values::Val;

impl Machine<'_> {
    /// Initializes the globals before the first [`Machine::call_function`].
    pub(crate) fn start_calls(&mut self) -> Run<()> {
        self.init_globals()
    }

    /// Calls `f` with the arguments `args` from an empty call stack, with a step
    /// limit of its own, in the `main` task (reset: a call that stopped may have left locks or waits behind). Its
    /// result is returned without running destructors (the heap it holds stays allocated). Once a call started tasks,
    /// the machine runs no further calls: their tasks and stacks would outlive it.
    pub(crate) fn call_function(&mut self, f: DefId, args: &[Argument]) -> Run<Val> {
        if self.tasks.len() > 1 || self.current != 0 {
            return Err(Stop::Unsupported("a further call after a call that started tasks".into()));
        }
        while !self.frames.is_empty() {
            self.pop_frame();
        }
        self.tasks[0] = Task::main();
        self.returned = None;
        self.steps = 0;
        let args = args.iter().enumerate().map(|(i, a)| self.argument(f, i, a)).collect::<Run<Vec<Val>>>()?;
        self.call_nested(f, args, None).map(|(value, _)| value)
    }

    /// The value of the argument `a` for the parameter `i` of `f`; the elements of a slice are read-only.
    fn argument(&mut self, f: DefId, i: usize, a: &Argument) -> Run<Val> {
        let elements = match a {
            Argument::Scalar(v) => return Ok(Val::Scalar(*v as u64)),
            Argument::Slice(elements) => elements,
        };
        let ty = self.parameter_type(f, i);
        let Some((ty, TyKind::Slice { elem, .. })) = ty.map(|t| (t, self.layouts.kind(t))) else {
            return Err(Stop::Unsupported("a slice for a parameter of another type".into()));
        };
        let size = self.layouts.size(*elem) as usize;
        let bytes: Vec<u8> = elements.iter().flat_map(|v| v.to_le_bytes()[..size].to_vec()).collect();
        let at = self.static_bytes(&bytes)?;
        Ok(self.slice_value(ty, at, elements.len() as u64))
    }

    /// Stops an evaluation at compile time ([`Host::is_compile_time`](crate::interpreter::Host::is_compile_time))
    /// that is about to learn something only a run of the program has; `what` says what it does ("reads the clock").
    pub(crate) fn only_at_run_time(&self, what: impl FnOnce() -> &'static str) -> Run<()> {
        if !self.host.is_compile_time() {
            return Ok(());
        }
        Err(Stop::OnlyAtRunTime(OnlyAtRunTime { what: what(), frames: self.stop_frames() }))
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
