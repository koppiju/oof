//! Tasks and the deterministic scheduler (book: `concurrency.md`): every task of the program — `main` and each
//! started context — is a call stack of its own with a stack allocation of its own, and all of them run on the one
//! host thread, taking turns.
//!
//! - **Switch points:** a task runs a *slice* of steps, then the next task that can run gets the turn (round robin).
//!   It also gives up the turn when it waits: for a task to finish (a join) or for a lock another task holds. A task
//!   inside a `lock` block keeps the turn until the block ends (unless it waits), so the steps of a block are never
//!   interleaved with other blocks; that is what the locks guarantee natively.
//! - **Seeds:** with the seed 0 (the default) the schedule is round robin with long slices; another seed draws the
//!   next task and the length of each slice from a pseudo-random sequence, so different seeds explore different
//!   interleavings, and the same seed always gives the same run.
//! - **Waiting in a nested run:** a task waits inside a function the runtime called (a destructor, an initializer)
//!   on the host's stack; it cannot give up its turn by returning to the scheduler loop. It runs the other tasks
//!   from where it is instead, until its wait is over.
//! - **Deadlocks:** when every task waits and none can go on, the run stops and reports what each task waits for.
//!
//! A task's frames live in [`Machine::frames`] while it runs and in its [`Task`] otherwise.

use super::{Frame, Machine};
use crate::datastructures::types::def::DefId;
use crate::interpreter::limits::{Run, Stop};
use crate::interpreter::memory::{Addr, Memory};
use crate::interpreter::values::Val;
use crate::interpreter::views::PartView;
use crate::utils::fx_hash::FxHashMap;

/// The index of a task in [`Machine::tasks`]; `main` is task 0.
pub(crate) type TaskId = usize;

/// The steps of a slice with the seed 0.
const SLICE: u64 = 1000;

/// What a waiting task waits for.
#[derive(Debug, Clone, PartialEq)]
pub(crate) enum Wait {
    /// the task to finish (a join)
    Task(TaskId),
    /// the locks of the shared-mutable roots, each in its mode, to be free for it (a `lock` block)
    Locks(Vec<(Addr, crate::datastructures::ir::mir::LockMode)>),
}

/// Where a task is in its life.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum TaskState {
    /// queued in the executor, not started
    Queued(usize),
    /// started: running, ready to run or waiting
    Started,
    /// finished; its result is in [`Task::result`] until the join takes it
    Done,
}

/// A task of the program.
#[derive(Debug)]
pub(crate) struct Task<'a> {
    /// the thread id of the task in view states and write locks (1 for `main`)
    pub(crate) thread: u32,
    /// the frames of the task while it does not run
    pub(crate) frames: Vec<Frame<'a>>,
    /// the task's stack allocation
    pub(crate) stack: u32,
    pub(crate) state: TaskState,
    /// what the task waits for, if it waits
    pub(crate) wait: Option<Wait>,
    /// the active runs of the task on the host's stack ([`Machine::call_nested`]): a task with one cannot give up
    /// its turn to the scheduler loop
    pub(crate) nested: u32,
    /// whether the task waits in a nested run, running other tasks (it cannot run until that run ends)
    pub(crate) pinned: bool,
    /// the result of a finished task
    pub(crate) result: Option<Val>,
    /// the views the task holds on roots of its starter until it is joined: (root, exclusive)
    pub(crate) views: Vec<(Addr, bool)>,
    /// the views that guards of the task hold of parts of storage roots (`oofrt_part_views`)
    pub(crate) parts: Vec<PartView>,
    /// the keys of the locks the task holds, one per `lock` block it is in (`oofrt_held_keys`)
    pub(crate) held: Vec<LockKey>,
    /// the `lock` blocks the task is in, also those whose locks were erased: it keeps its turn inside them
    pub(crate) blocks: u32,
    /// the inner write locks the task holds (D142), per block of inner locks
    pub(crate) inner_writes: Vec<u32>,
    /// `Future::cancel` was called on the task
    pub(crate) cancelled: bool,
    /// the task that joins this one, while it does
    pub(crate) joiner: Option<TaskId>,
    /// a task of a serial executor, which holds its executor like a lock (D45)
    pub(crate) serial: bool,
    /// the executor of a task of one
    pub(crate) executor: Option<usize>,
    /// the task's `@tls` globals (each task has its own)
    pub(crate) tls: FxHashMap<DefId, Addr>,
    /// whether the task has run its first step (its `@tls` globals are initialized then)
    pub(crate) begun: bool,
    /// the error trace of the task
    pub(crate) trace: super::traces::Trace,
}

/// The key of a lock in the lock order (`oofrt_lock_key`): the level, then the root's address.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct LockKey {
    pub(crate) level: u32,
    pub(crate) root: u64,
}

/// An executor of tasks (`std.thread::Serial`, `std.thread::Pool`): it runs its queued tasks in order, at most
/// `threads` at a time (one for a serial executor).
#[derive(Debug)]
pub(crate) struct Executor {
    pub(crate) threads: usize,
    /// the tasks of the executor that run (not those a join claimed)
    pub(crate) running: usize,
}

/// The state of the scheduler.
#[derive(Debug)]
pub(crate) struct Scheduler {
    /// the state of the pseudo-random sequence (0: round robin)
    seed: u64,
}

impl Scheduler {
    pub(crate) fn new(seed: u64) -> Scheduler {
        Scheduler { seed }
    }

    /// The next number of the pseudo-random sequence (xorshift64*).
    fn next(&mut self) -> u64 {
        let mut x = self.seed;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.seed = x;
        x.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    /// The steps of the next slice.
    fn slice(&mut self) -> u64 {
        match self.seed {
            0 => SLICE,
            _ => 1 + self.next() % 200,
        }
    }
}

impl<'a> Task<'a> {
    /// A new task with the thread id `thread` on the stack `stack`.
    pub(crate) fn new(thread: u32, stack: u32, state: TaskState) -> Task<'a> {
        Task {
            thread,
            frames: Vec::new(),
            stack,
            state,
            wait: None,
            nested: 0,
            pinned: false,
            result: None,
            views: Vec::new(),
            parts: Vec::new(),
            held: Vec::new(),
            blocks: 0,
            inner_writes: Vec::new(),
            cancelled: false,
            joiner: None,
            serial: false,
            executor: None,
            tls: FxHashMap::default(),
            begun: false,
            trace: super::traces::Trace::default(),
        }
    }

    /// The task `main` runs as.
    pub(crate) fn main() -> Task<'a> {
        Task { begun: true, ..Task::new(1, Memory::STACK, TaskState::Started) }
    }
}

impl<'a> Machine<'a> {
    /// The running task.
    pub(crate) fn task(&self) -> &Task<'a> {
        &self.tasks[self.current]
    }

    pub(crate) fn task_mut(&mut self) -> &mut Task<'a> {
        &mut self.tasks[self.current]
    }

    /// Makes `next` the running task.
    fn switch_to(&mut self, next: TaskId) {
        if next == self.current {
            return;
        }
        let frames = std::mem::take(&mut self.frames);
        self.tasks[self.current].frames = frames;
        self.current = next;
        self.frames = std::mem::take(&mut self.tasks[next].frames);
        self.mem.set_stack(self.tasks[next].stack);
    }

    /// Runs the tasks until `done` holds (checked between slices). The tasks that wait in nested runs do not run.
    /// Afterwards the statement that waited goes on, at its own place in the source.
    pub(crate) fn run_tasks(&mut self, done: &dyn Fn(&Self) -> bool) -> Run<()> {
        let (home, span) = (self.current, self.span);
        while !done(self) {
            self.start_queued();
            let Some(next) = self.pick() else { return Err(self.deadlock()) };
            self.switch_to(next);
            self.task_mut().wait = None;
            self.run_slice()?;
        }
        self.switch_to(home);
        self.span = span;
        Ok(())
    }

    /// Whether the task `t` can run now: started, not finished, not pinned, and its wait (if any) is over.
    fn can_run(&self, t: TaskId) -> bool {
        let task = &self.tasks[t];
        task.state == TaskState::Started
            && !task.pinned
            && task.wait.as_ref().is_none_or(|w| self.wait_over(w))
    }

    /// The task to run next: the next one after the running task that can run, or (with a seed) a drawn one.
    fn pick(&mut self) -> Option<TaskId> {
        let n = self.tasks.len();
        let ready: Vec<TaskId> = (1..=n).map(|k| (self.current + k) % n).filter(|t| self.can_run(*t)).collect();
        match self.scheduler.seed {
            0 => ready.first().copied(),
            _ if ready.is_empty() => None,
            _ => {
                let k = (self.scheduler.next() % ready.len() as u64) as usize;
                Some(ready[k])
            }
        }
    }

    /// Runs the running task for a slice: until the slice ends outside of a `lock` block, the task waits, or it
    /// finishes.
    fn run_slice(&mut self) -> Run<()> {
        if !self.task().begun {
            self.task_mut().begun = true;
            self.begin_task()?;
        }
        let mut left = self.scheduler.slice();
        loop {
            if self.frames.is_empty() {
                return self.finish_task();
            }
            self.step()?;
            if self.yielded {
                self.yielded = false;
                return Ok(());
            }
            left = left.saturating_sub(1);
            if left == 0 && self.task().blocks == 0 {
                return Ok(());
            }
        }
    }

    /// Waits until `wait` is over. Returns whether the operation can go on now; `false` means the task gave up its
    /// turn, and the operation must run again when the task gets the next one (the caller keeps it the next step).
    pub(crate) fn wait_for(&mut self, wait: Wait) -> Run<bool> {
        if self.wait_over(&wait) {
            return Ok(true);
        }
        if self.task().nested == 0 {
            self.task_mut().wait = Some(wait);
            self.yielded = true;
            return Ok(false);
        }
        // waiting on the host's stack: run the others from here
        self.task_mut().pinned = true;
        let me = self.current;
        let result = self.run_tasks(&|m: &Self| m.wait_over(&wait));
        self.tasks[me].pinned = false;
        result.map(|()| true)
    }

    /// Whether a task need not wait for `wait` any longer.
    fn wait_over(&self, wait: &Wait) -> bool {
        match wait {
            Wait::Task(other) => self.tasks[*other].state == TaskState::Done,
            Wait::Locks(locks) => locks.iter().all(|(root, mode)| self.lock_free_for(*root, *mode)),
        }
    }

    /// The run stops: every task waits, and no wait can end.
    fn deadlock(&self) -> Stop {
        let mut lines = Vec::new();
        for (t, task) in self.tasks.iter().enumerate() {
            if task.state != TaskState::Started {
                continue;
            }
            let name = if t == 0 { "`main`".to_string() } else { format!("task {}", task.thread) };
            let what = match &task.wait {
                Some(Wait::Task(other)) => format!("waits for task {} to finish", self.tasks[*other].thread),
                Some(Wait::Locks(_)) => "waits for a lock".to_string(),
                None if task.pinned || task.nested > 0 => "waits in a destructor or initializer".to_string(),
                None => "waits".to_string(),
            };
            let held = match task.held.len() {
                0 => String::new(),
                n => format!(", holding {n} lock(s)"),
            };
            lines.push(format!("  {name} {what}{held}"));
        }
        Stop::Deadlock(format!("every task waits, and none can go on:\n{}", lines.join("\n")))
    }

    /// The first steps of a started task: its `@tls` globals are initialized, and a task of a serial executor holds
    /// it like a lock.
    fn begin_task(&mut self) -> Run<()> {
        if self.task().serial {
            self.hold()?;
        }
        self.init_tls_globals()
    }

    /// The task's last frame returned: its `@tls` globals are destroyed, its result is kept for the join, and its
    /// executor runs the next task.
    fn finish_task(&mut self) -> Run<()> {
        if self.current == 0 {
            // `main` returned: the result stays for the end of the program
            self.task_mut().state = TaskState::Done;
            return Ok(());
        }
        let (value, _) = self.returned.take().unwrap_or((Val::Zst, None));
        self.drop_tls_globals()?;
        if self.task().serial {
            self.unhold();
        }
        let task = self.task_mut();
        task.result = Some(value);
        task.state = TaskState::Done;
        let executor = task.executor.take();
        if let Some(e) = executor
            && let Some(ex) = self.executors.get_mut(e)
        {
            ex.running = ex.running.saturating_sub(1);
        }
        Ok(())
    }

    /// Starts the queued tasks for which their executors have a free thread, in the order they were queued.
    fn start_queued(&mut self) {
        for t in 0..self.tasks.len() {
            if let TaskState::Queued(e) = self.tasks[t].state
                && self.executors[e].running < self.executors[e].threads
            {
                self.executors[e].running += 1;
                self.tasks[t].state = TaskState::Started;
            }
        }
    }
}
