//! The evaluation of MIR: the machine state (memory, call stack, globals) and the loop that executes statements and
//! terminators.
//!
//! The call stack is explicit ([`Frame`]): a call pushes a frame and a return pops it, so deep recursion of the
//! interpreted program never deepens the host's stack (which is small in the browser). The machine re-enters its
//! loop only where the runtime calls into the program: `main`, the initializers of globals, entry hooks, and the
//! implicit destructors a destruction runs ([`Machine::call_nested`]).
//!
//! Every local with a value lives in the frame's part of the stack allocation, at the offset its
//! [`FrameLayout`] gives it; places are addresses in [`Memory`](super::memory::Memory).
//!
//! **Files:** `places` (addresses of places), `operands` (reading and writing values, constants, links, slices,
//! optionals), `rvalues` (assignments), `arith` (operators and casts), `calls` (calls, returns, the entry), `drops`
//! (destruction), `intrinsics` (printing, growable arrays, `replace`, `swap`), `format` (the runtime's formatting of
//! numbers), `cix` (the `cix` intrinsics), `checks` (runtime operations and check failures), `links` (link counts and
//! roots), `parts` (the parts of values), `scheduler` (tasks and their turns), `tasks` (starting and joining tasks),
//! `locks` (`lock` blocks), `isolation` (the isolation check), `traces` (error traces), `stack` (the stack checks),
//! `watch` (the conditions of a function, evaluated while it runs), `audit` (the audit of the link counts).

mod arith;
mod audit;
mod calls;
mod checks;
mod cix;
mod drops;
mod entry;
mod fast;
mod format;
mod intrinsics;
mod isolation;
mod links;
mod locks;
mod operands;
mod parts;
mod places;
mod followed;
mod proofs;
mod rvalues;
mod scheduler;
mod stack;
mod tasks;
mod traces;
mod watch;

use std::rc::Rc;

use super::host::{Host, TextBuffers};
use super::layout::TypeLayouts;
use super::limits::{Limits, Run, Stop, steps_exhausted};
use super::memory::{Addr, Fault, Memory};
use super::roots::Roots;
use self::fast::Fast;
use crate::datastructures::ir::mir::{BasicBlock, BlockId, Body, InstrId, Local, Place, Statement, StatementKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::stack::StackPlan;
use crate::datastructures::types::sigs::Typed;
use crate::passes::llvm::layout::padded;
use crate::passes::resolver::Program;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};
use crate::utils::items;

pub(crate) use self::places::{PlaceRef, PlaceTy};
pub use self::watch::Broken;

/// Where the locals of a body lie in its frame.
#[derive(Debug)]
pub(crate) struct FrameLayout {
    /// the offset of every local with a value (`None`: no storage)
    offsets: Vec<Option<u64>>,
    /// the locals stored as roots of their own (`c_parts`'s headered locals), with their offsets and sizes
    roots: Vec<(Local, u64, u64)>,
    /// the bytes of the frame (a multiple of [`FRAME_ALIGN`])
    size: u64,
    /// the module of the body's function
    module: ModuleId,
    /// the body as the fast path executes it
    fast: fast::FastBody,
}

/// The view state of unlocked shared-mutable storage (`OOFRT_SMU_UNLOCKED`).
pub(crate) const SMU_UNLOCKED: i64 = 1 << 62;

/// The alignment of every frame: enough for every value.
const FRAME_ALIGN: u64 = 16;

/// Where a call returns to: the caller's destination place and the block it continues with.
#[derive(Debug, Clone, Copy)]
pub(crate) struct ReturnTo<'a> {
    destination: &'a Place,
    target: BlockId,
}

/// The hidden arguments of an implicit destructor (`c_parts::symbols::ORIGINAL_PARAM`): the address of the value
/// being destroyed (the receiver is a copy of it), and whether the destructor unpacked its receiver.
#[derive(Debug, Clone, Copy)]
pub(crate) struct DestructorArgs {
    pub(crate) original: Addr,
    pub(crate) unpacked: bool,
}

/// The activation of a body.
#[derive(Debug)]
pub(crate) struct Frame<'a> {
    pub(crate) body: &'a Body,
    /// the module of the body's function (where its panics are located)
    pub(crate) module: ModuleId,
    /// the stack offset of the frame
    base: u64,
    layout: Rc<FrameLayout>,
    block: usize,
    stmt: usize,
    /// `None` for a frame the runtime started (the entry, initializers, destructors): its result is left in
    /// [`Machine::returned`]
    return_to: Option<ReturnTo<'a>>,
    pub(crate) destructor: Option<DestructorArgs>,
    /// the lending flags of the body's link parameters (`Body::lending_flags`, D193), set by the caller
    pub(crate) lending: Vec<(Local, bool)>,
    /// the site of the last relocation check the frame ran: the growths without a site of their own report it,
    /// as the C code of a function does (`c_parts`'s `relocation_site`)
    pub(crate) last_r_site: Option<InstrId>,
}

/// The state of an interpreted program.
pub struct Machine<'a> {
    pub(crate) program: &'a Program,
    pub(crate) typed: &'a Typed,
    pub(crate) bodies: &'a FxHashMap<DefId, Body>,
    pub(crate) layouts: TypeLayouts<'a>,
    pub(crate) mem: Memory,
    pub(crate) host: &'a mut dyn Host,
    pub(crate) texts: TextBuffers,
    /// the storage roots and their link counts and views
    pub(crate) roots: Roots,
    /// the frames of the running task
    frames: Vec<Frame<'a>>,
    /// the tasks of the program (`main` first)
    pub(crate) tasks: Vec<scheduler::Task<'a>>,
    /// the running task
    pub(crate) current: scheduler::TaskId,
    pub(crate) scheduler: scheduler::Scheduler,
    /// the executors of `std.thread`
    pub(crate) executors: Vec<scheduler::Executor>,
    /// the running task gave up its turn in the last step (it waits)
    pub(crate) yielded: bool,
    /// whether a global gets its value when it is first named ([`super::Config::lazy_globals`])
    pub(crate) lazy_globals: bool,
    /// whether error traces are recorded (`--error-traces`, the default)
    pub(crate) error_traces: bool,
    /// the error trace sites recorded so far, by their numbers
    pub(crate) trace_sites: Vec<traces::TraceSite>,
    /// the in-memory file system of the run
    pub(crate) files: super::host::files::FileSystem,
    /// the clock and random source of the run
    pub(crate) system: super::host::System,
    /// the standard streams the program closed and the first failed `try_` print
    pub(crate) streams: super::host::Streams,
    /// the number of every recorded site: its function, its offset and how the error leaves there
    pub(crate) trace_numbers: FxHashMap<(DefId, usize, u8), u32>,
    frame_layouts: FxHashMap<DefId, Rc<FrameLayout>>,
    /// the buffer of the argument values of a call (reused)
    argument_buffer: Vec<super::values::Val>,
    /// the buffer of the argument bits of a call on the fast path (reused)
    argument_bits: Vec<u64>,
    /// the functions that are implicit destructors (no call may name them; looked up on every call)
    implicit_destructors: FxHashSet<DefId>,
    limits: Limits,
    /// the stack checks hybrid borrow checking decided on (`stack`)
    stack_plan: &'a StackPlan,
    /// the command-line arguments, the program's name first
    pub(crate) args: Vec<String>,
    steps: u64,
    /// the storage of every global with a value
    globals: FxHashMap<DefId, Addr>,
    /// the static storage of every string literal used so far
    literals: FxHashMap<Vec<u8>, Addr>,
    /// the address of every function whose address was taken
    functions: FxHashMap<DefId, Addr>,
    /// the static empty growable array of the runtime (`c_parts::EMPTY_BUFFER`)
    empty_buffer: Option<Addr>,
    /// the result of the last frame the runtime started, with the destructor arguments it ended with
    returned: Option<(super::values::Val, Option<DestructorArgs>)>,
    /// the active nested runs of all tasks ([`Machine::call_nested`])
    nested_runs: u32,
    /// the span of the statement or terminator being executed
    span: Span,
    /// whether the current frame executes its block's terminator (else the statement before `Frame::stmt`)
    at_terminator: bool,
    /// the test of the claims of static proofs, if the run does it (`--assert-proofs`)
    pub(crate) proofs: Option<Box<proofs::Proofs>>,
    /// the analysis that follows the run, if one does (`followed`)
    follower: Option<&'a mut (dyn crate::datastructures::followed_run::Follower + 'a)>,
    /// the function whose conditions the run evaluates, if any
    watch: Option<Box<watch::Watch>>,
    /// the instrumentation of the program if the run audits its link counts (`audit`)
    audit: Option<crate::datastructures::instrumentation::HbcMode>,
    /// the number of roots whose count fell below zero in an audited run of the optimized instrumentation
    counts_below_zero: usize,
}

impl<'a> Machine<'a> {
    pub(crate) fn new(
        program: &'a Program,
        typed: &'a Typed,
        bodies: &'a FxHashMap<DefId, Body>,
        layouts: TypeLayouts<'a>,
        stack_plan: &'a StackPlan,
        host: &'a mut dyn Host,
        config: &super::Config,
    ) -> Machine<'a> {
        let mut mem = Memory::new();
        if config.audit_links.is_some() {
            mem.audit_links();
        }
        Machine {
            program,
            typed,
            bodies,
            layouts,
            mem,
            host,
            texts: TextBuffers::default(),
            roots: Roots::default(),
            frames: Vec::new(),
            tasks: vec![scheduler::Task::main()],
            current: 0,
            scheduler: scheduler::Scheduler::new(config.schedule_seed),
            executors: Vec::new(),
            yielded: false,
            lazy_globals: config.lazy_globals,
            error_traces: !config.no_error_traces,
            trace_sites: Vec::new(),
            trace_numbers: FxHashMap::default(),
            files: Default::default(),
            system: Default::default(),
            streams: Default::default(),
            frame_layouts: FxHashMap::default(),
            argument_buffer: Vec::new(),
            argument_bits: Vec::new(),
            implicit_destructors: typed.destructors().filter(|(_, d)| d.implicit).map(|(_, d)| d.def).collect(),
            limits: config.limits,
            stack_plan,
            args: config.args.clone(),
            steps: 0,
            globals: FxHashMap::default(),
            literals: FxHashMap::default(),
            functions: FxHashMap::default(),
            empty_buffer: None,
            returned: None,
            nested_runs: 0,
            span: Span::default(),
            at_terminator: false,
            proofs: config.proofs.clone().map(|claims| Box::new(proofs::Proofs::new(claims))),
            follower: None,
            watch: None,
            audit: config.audit_links,
            counts_below_zero: 0,
        }
    }

    /// The frame being executed.
    #[inline]
    pub(crate) fn frame(&self) -> &Frame<'a> {
        self.frames.last().expect("a frame")
    }

    pub(crate) fn frame_mut(&mut self) -> &mut Frame<'a> {
        self.frames.last_mut().expect("a frame")
    }

    /// The address of the local `l` of the current frame (the frame's start for a local without storage).
    #[inline]
    pub(crate) fn local_addr(&self, l: Local) -> Addr {
        let f = self.frame();
        let offset = f.layout.offsets.get(l.0 as usize).copied().flatten().unwrap_or(0);
        Addr::new(self.mem.stack(), f.base + offset)
    }

    /// The frame layout of `body`, computed once.
    pub(crate) fn frame_layout(&mut self, body: &Body) -> Rc<FrameLayout> {
        if let Some(l) = self.frame_layouts.get(&body.owner) {
            return l.clone();
        }
        let headered = self.layouts.cx.headered_locals(body);
        let mut size = 0u64;
        let mut offsets = Vec::with_capacity(body.locals.len());
        for decl in &body.locals {
            let layout = self.layouts.layout(decl.ty);
            if layout.size == 0 {
                offsets.push(None);
                continue;
            }
            // the sizes of several large locals may not fit together: they saturate, and no stack holds the frame
            size = padded(size, layout.align.max(1));
            offsets.push(Some(size));
            size = size.saturating_add(layout.size);
        }
        let mut roots: Vec<(Local, u64, u64)> = headered
            .into_iter()
            .filter_map(|l| Some((l, offsets[l.0 as usize]?, self.layouts.size(body.local(l).ty))))
            .collect();
        roots.sort_by_key(|(l, ..)| *l);
        let module = items::def_module(self.program, body.owner);
        let watched = self.is_watched(body.owner);
        let flags = fast::Flags { rootless: roots.is_empty(), watched, audited: self.audit.is_some() };
        let fast = fast::decode_body((&mut self.layouts, &self.typed.common), body, &offsets, flags);
        let layout = Rc::new(FrameLayout { offsets, roots, size: padded(size, FRAME_ALIGN), module, fast });
        self.frame_layouts.insert(body.owner, layout.clone());
        layout
    }

    /// Pushes a frame for `body` with zeroed locals; the caller then stores the arguments.
    pub(crate) fn push_frame(&mut self, body: &'a Body, return_to: Option<ReturnTo<'a>>) -> Run<()> {
        let layout = self.frame_layout(body);
        let base = self.mem.stack_len();
        let end = base.saturating_add(layout.size);
        let used = end.saturating_add(self.nested_bytes());
        self.check_stack_on_entry(body.owner, used)?;
        if used > self.limits.stack_bytes {
            let mib = self.limits.stack_bytes >> 20;
            return Err(Stop::Limit(format!(
                "stopped: the interpreter's stack ({mib} MiB) is exhausted after {} nested calls",
                self.frames.len()
            )));
        }
        self.mem.resize_stack(end);
        for (l, offset, size) in &layout.roots {
            self.enter_local_root(Addr::new(self.mem.stack(), base + offset), *size, self.local_views(body, *l));
        }
        let (module, lending) = (layout.module, Vec::new());
        if let Some(follower) = &mut self.follower {
            follower.entered(body, return_to.is_some());
        }
        self.frames.push(Frame { body, module, base, layout, block: 0, stmt: 0, return_to, destructor: None, lending, last_r_site: None });
        Ok(())
    }

    /// The initial view state of the local `l` stored as a root: unlocked shared-mutable storage, or no views.
    fn local_views(&self, body: &Body, l: Local) -> i64 {
        if body.local(l).sync { SMU_UNLOCKED } else { 0 }
    }

    /// `StorageLive(l)`: the local's storage starts anew; a local stored as a root starts without links or views.
    fn storage_live(&mut self, l: Local) {
        let f = self.frame();
        if let Some((_, offset, size)) = f.layout.roots.iter().find(|(r, ..)| *r == l) {
            let (at, size, views) = (f.base + offset, *size, self.local_views(f.body, l));
            self.enter_local_root(Addr::new(self.mem.stack(), at), size, views);
        }
    }

    /// Pops the current frame and releases its stack.
    fn pop_frame(&mut self) -> Frame<'a> {
        let frame = self.frames.pop().expect("a frame");
        if let Some(follower) = &mut self.follower {
            follower.left();
        }
        // only the frame's own locals are roots in its part of the stack (the frames above it are gone)
        if !frame.layout.roots.is_empty() {
            self.roots.leave_frames_from(Addr::new(self.mem.stack(), frame.base));
        }
        self.mem.resize_stack(frame.base);
        frame
    }

    /// Runs until the call stack is back to `depth` frames.
    pub(crate) fn run_until(&mut self, depth: usize) -> Run<()> {
        while self.frames.len() > depth {
            self.step()?;
        }
        Ok(())
    }

    /// Executes the next statement or terminator of the current frame. Statements without effect are passed over
    /// on the way; they are no steps of their own.
    fn step(&mut self) -> Run<()> {
        self.steps += 1;
        if self.steps > self.limits.steps {
            return Err(steps_exhausted(self.limits.steps));
        }
        let f = self.frame();
        let (body, block, mut stmt) = (f.body, f.block, f.stmt);
        // the frame keeps its layout alive; the clone lets the decoded operation be used while the machine changes
        let layout = Rc::clone(&f.layout);
        let fast = &layout.fast.statements[block];
        while fast.get(stmt) == Some(&Fast::Skip) {
            stmt += 1;
        }
        let bb: &'a BasicBlock = &body.blocks[block];
        if self.follower.is_some() {
            self.span = bb.statements.get(stmt).map_or(bb.terminator.origin.span, |st| st.origin.span);
            self.show_follower(stmt)?;
        }
        match bb.statements.get(stmt) {
            Some(st) => {
                self.span = st.origin.span;
                self.at_terminator = false;
                self.frame_mut().stmt = stmt + 1;
                match &fast[stmt] {
                    op @ (Fast::Copy { .. } | Fast::Int { .. }) if self.fast(op, st)? => Ok(()),
                    _ => self.statement(st),
                }
            }
            None => {
                self.frame_mut().stmt = stmt;
                self.span = bb.terminator.origin.span;
                self.at_terminator = true;
                self.terminator(&bb.terminator)
            }
        }
    }

    /// Continues the current frame at the start of block `b`.
    pub(crate) fn goto(&mut self, b: BlockId) {
        let f = self.frame_mut();
        f.block = b.0 as usize;
        f.stmt = 0;
    }

    /// Executes the statement `st`.
    fn statement(&mut self, st: &'a Statement) -> Run<()> {
        let span = st.origin.span;
        match &st.kind {
            StatementKind::Assign(place, rv) => self.assign_statement(place, rv, span),
            StatementKind::SetNone(place) => self.set_none(place),
            StatementKind::Drop(place) => self.drop_place(place),
            StatementKind::DestroyGroup { places, partial, check } => self.destroy_group(places, partial, *check),
            StatementKind::Rt(op) => self.rt_op(op, span),
            StatementKind::ReleaseLocks { targets } => self.release_locks(targets),
            StatementKind::ReleaseInner { .. } => {
                self.release_inner();
                Ok(())
            }
            StatementKind::StorageLive(l) => {
                self.storage_live(*l);
                Ok(())
            }
            StatementKind::CondObligation(o) => {
                self.watch_obligation(o, span);
                Ok(())
            }
            _ => unreachable!("`step` passes over statements without effect"),
        }
    }

    /// The run stops: the construct `what` is not supported yet (named with the function it is in).
    pub(crate) fn unsupported(&self, what: &str) -> Stop {
        let function = self.frames.last().map(|f| items::item_path(self.program, f.body.owner));
        match function {
            Some(f) => Stop::Unsupported(format!("{what} (in `{f}`)")),
            None => Stop::Unsupported(what.to_string()),
        }
    }

    /// The run stops on a memory fault (undefined behaviour), located at the current statement.
    pub(crate) fn fault(&self, fault: Fault) -> Stop {
        Stop::Fault(format!("{}{}", fault.0, self.location()))
    }

    /// Where the run is, as the line that ends a message of the interpreter: the current statement and its function
    /// (nothing outside of any function).
    pub(crate) fn location(&self) -> String {
        let at = self.frames.last().map(|f| {
            let (file, line, col) = items::location(self.program, f.module, self.span.lo);
            format!("\n  at {file}:{line}:{col} in {}", items::item_path(self.program, f.body.owner))
        });
        at.unwrap_or_default()
    }

    /// The panic of the program with `msg` at `span` of the current function, as `oofrt_panic` writes it.
    pub(crate) fn panic_at(&self, msg: &str, span: Span) -> Stop {
        let (file, line, col) = items::location(self.program, self.frame().module, span.lo);
        Stop::Panic(format!("panic: {msg}\n  at {file}:{line}:{col}\n"))
    }

    /// Stops the run if `bytes` more of heap objects would exceed the heap limit.
    pub(crate) fn check_heap(&self, bytes: u64) -> Run<()> {
        if self.mem.heap_bytes().saturating_add(bytes) > self.limits.heap_bytes {
            let mib = self.limits.heap_bytes >> 20;
            return Err(Stop::Limit(format!("stopped: the program needs more than the interpreter's {mib} MiB of heap")));
        }
        Ok(())
    }

    /// Whether the heap has room for `bytes` more, for an allocation that may fail. At compile time a full heap
    /// stops the evaluation: how much memory there is, only the run of the program knows.
    pub(crate) fn heap_has_room(&self, bytes: u64) -> Run<bool> {
        match self.check_heap(bytes) {
            Err(stop) if self.host.is_compile_time() => Err(stop),
            room => Ok(room.is_ok()),
        }
    }

    /// The panic of the runtime when no memory is left (`oofrt_check_oom`).
    pub(crate) fn out_of_memory(&self) -> Stop {
        self.runtime_panic("out of memory")
    }

    /// A panic of the runtime itself (`oofrt_panic` with the location `<runtime>`).
    pub(crate) fn runtime_panic(&self, msg: &str) -> Stop {
        Stop::Panic(format!("panic: {msg}\n  at <runtime>:0:0\n"))
    }

    /// The steps executed so far.
    pub fn steps(&self) -> u64 {
        self.steps
    }
}

/// Converts a memory fault into a stop of the run, located by the machine.
pub(crate) trait OrFault<T> {
    fn or_fault(self, m: &Machine) -> Run<T>;
}

impl<T> OrFault<T> for Result<T, Fault> {
    fn or_fault(self, m: &Machine) -> Run<T> {
        self.map_err(|f| m.fault(f))
    }
}
