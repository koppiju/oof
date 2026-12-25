//! Contexts (book: `concurrency.md`, "Context blocks"): starting a task (`thread::spawn`, the executors of
//! `std.thread`), its views on the roots it uses by link, joining and cancelling it. The runtime's handle of a task
//! (`oofrt_task *`, the value of a `Future`) is an address the program never dereferences; the interpreter encodes
//! the task's index in it.

use super::scheduler::{Executor, Task, TaskId, TaskState, Wait};
use super::Machine;
use crate::datastructures::ir::hir::CaptureMode;
use crate::datastructures::ir::mir::{Body, InstrId, Operand, Place, Spawn, TaskThread};
use crate::datastructures::types::ty::TyId;
use crate::interpreter::limits::Run;
use crate::interpreter::memory::{Addr, Fault};
use crate::interpreter::values::Val;
use crate::interpreter::views;

/// The offset of the handles of tasks and executors in the null allocation: addresses no access can use.
const HANDLE_BASE: u64 = 0x1000;

/// The thread ids of the tasks start after `main`'s (`oofrt_next_tid`).
const FIRST_TASK_THREAD: u32 = 2;

impl<'a> Machine<'a> {
    /// `destination = spawn(args)`: starts the context `s` (its function with the arguments, on a thread of its own
    /// or queued in the executor that is the last argument) and stores its handle.
    pub(crate) fn spawn(&mut self, s: &Spawn, args: &[Operand], destination: &Place) -> Run<()> {
        let body = self.bodies.get(&s.func).ok_or_else(|| self.unsupported("a context without a body"))?;
        let params: Vec<_> = body.args().map(|a| body.local(a).ty).collect();
        let values = self.arguments(s.func, &args[..params.len()])?;
        let executor = match s.thread {
            TaskThread::Own => None,
            TaskThread::Pool | TaskThread::Serial => {
                let handle = self.operand(&args[params.len()], None)?.bits();
                Some(self.executor_index(handle)?)
            }
        };
        let thread = FIRST_TASK_THREAD + self.tasks.len() as u32 - 1;
        let stack = self.mem.new_stack();
        let state = executor.map_or(TaskState::Started, TaskState::Queued);
        let mut task = Task::new(thread, stack, state);
        task.executor = executor;
        task.serial = s.thread == TaskThread::Serial;
        self.tasks.push(task);
        let t = self.tasks.len() - 1;
        for ((ty, v), a) in params.iter().zip(&values).zip(&s.args) {
            if let Some(site) = a.isolation {
                self.check_value_isolated(*ty, v, site)?;
            }
            if let Some(site) = a.view {
                self.task_view(t, *ty, v, a.mode == CaptureMode::Write, site)?;
            }
        }
        self.enter_task(t, body, values)?;
        self.store_result(destination, Val::addr(task_handle(t)))
    }

    /// Pushes the first frame of the task `t`, on its stack, with the argument values.
    fn enter_task(&mut self, t: TaskId, body: &'a Body, values: Vec<Val>) -> Run<()> {
        let caller = std::mem::take(&mut self.frames);
        let caller_stack = self.mem.stack();
        self.mem.set_stack(self.tasks[t].stack);
        let entered = self.enter(body, &values, None);
        self.tasks[t].frames = std::mem::replace(&mut self.frames, caller);
        self.mem.set_stack(caller_stack);
        entered
    }

    /// `oofrt_task_view`: the task `t` holds a view (`exclusive` or shared) on the root its link argument `v` (of
    /// type `ty`) points into until it is joined.
    fn task_view(&mut self, t: TaskId, ty: TyId, v: &Val, exclusive: bool, site: InstrId) -> Run<()> {
        let Some(root) = self.link_root(ty, v) else { return Ok(()) };
        let thread = self.tasks[t].thread;
        let meta = self.roots.meta(root);
        match views::add_thread_view(meta.views, exclusive, thread) {
            Ok(next) => meta.views = next,
            Err(why) => return Err(self.check_failed(site, why, self.span)),
        }
        self.tasks[t].views.push((root, exclusive));
        Ok(())
    }

    /// `Future::join(p)` / `Future::cancel(p)` (`cancel`): waits for the task (after requesting its cancellation),
    /// moves its result into `destination` and frees it. Returns whether the join is over; `false`: the joining task
    /// gave up its turn and joins again on its next one.
    pub(crate) fn join(&mut self, cancel: bool, args: &[Operand], destination: &Place) -> Run<bool> {
        let Some(p) = args.first() else { return Ok(true) };
        let handle = self.operand(p, None)?.bits();
        let t = self.task_index(handle)?;
        if cancel {
            self.tasks[t].cancelled = true;
        }
        self.tasks[t].joiner = Some(self.current);
        self.claim(t);
        if !self.wait_for(Wait::Task(t))? {
            return Ok(false);
        }
        for (root, exclusive) in std::mem::take(&mut self.tasks[t].views) {
            let meta = self.roots.meta(root);
            meta.views = views::remove_thread_view(meta.views, exclusive);
        }
        let result = self.tasks[t].result.take().unwrap_or(Val::Zst);
        let stack = self.tasks[t].stack;
        self.mem.free_stack(stack);
        self.tasks[t].joiner = None;
        let d = self.place(destination)?;
        if let Some(ty) = d.sized().filter(|ty| !self.layouts.is_zst(*ty)) {
            self.write_to_place(destination, d.addr, ty, result)?;
        }
        Ok(true)
    }

    /// A join of a pool task that has not started runs it at once, on a thread of its own (D183); a serial task
    /// is never run elsewhere.
    fn claim(&mut self, t: TaskId) {
        if let TaskState::Queued(_) = self.tasks[t].state
            && !self.tasks[t].serial
        {
            self.tasks[t].state = TaskState::Started;
            self.tasks[t].executor = None;
        }
    }

    /// `thread::cancelled()`: whether the running task, or a task that joins it (transitively), was cancelled.
    pub(crate) fn cancelled(&self) -> bool {
        let mut t = Some(self.current);
        while let Some(k) = t {
            if self.tasks[k].cancelled {
                return true;
            }
            t = self.tasks[k].joiner;
        }
        false
    }

    /// `oofrt_executor_new(threads, serial)`: a new executor (a pool needs a thread).
    pub(crate) fn executor_new(&mut self, threads: u64, serial: bool) -> Run<Val> {
        if threads == 0 {
            return Err(self.runtime_panic("a thread pool needs at least one thread: `thread::pool(0)`"));
        }
        self.executors.push(Executor { threads: if serial { 1 } else { threads as usize }, running: 0 });
        Ok(Val::addr(Addr::new(0, HANDLE_BASE + self.executors.len() as u64 - 1)))
    }

    /// The task with the handle `handle`.
    fn task_index(&self, handle: u64) -> Run<TaskId> {
        let t = Addr(handle).offset().wrapping_sub(HANDLE_BASE) as usize;
        match self.tasks.get(t) {
            Some(_) if Addr(handle).alloc() == 0 && t > 0 => Ok(t),
            _ => Err(self.fault(Fault(format!("{handle:#x} is no task")))),
        }
    }

    /// The executor with the handle `handle`.
    fn executor_index(&self, handle: u64) -> Run<usize> {
        let e = Addr(handle).offset().wrapping_sub(HANDLE_BASE) as usize;
        match self.executors.get(e) {
            Some(_) if Addr(handle).alloc() == 0 => Ok(e),
            _ => Err(self.fault(Fault(format!("{handle:#x} is no executor")))),
        }
    }
}

/// The handle of the task `t`.
fn task_handle(t: TaskId) -> Addr {
    Addr::new(0, HANDLE_BASE + t as u64)
}
