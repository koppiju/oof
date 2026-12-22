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
//! numbers), `cix` (the `cix` intrinsics), `checks` (runtime operations and check failures).

mod arith;
mod calls;
mod checks;
mod cix;
mod drops;
mod format;
mod intrinsics;
mod operands;
mod places;
mod rvalues;

use std::rc::Rc;

use super::host::{Host, TextBuffers};
use super::layout::TypeLayouts;
use super::limits::{Limits, Run, Stop, steps_exhausted};
use super::memory::{Addr, Fault, Memory};
use crate::datastructures::ir::mir::{BasicBlock, BlockId, Body, Local, Place, Statement, StatementKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::sigs::Typed;
use crate::passes::resolver::Program;
use crate::utils::fx_hash::FxHashMap;
use crate::utils::items;

pub(crate) use self::places::{PlaceRef, PlaceTy};

/// Where the locals of a body lie in its frame.
#[derive(Debug)]
pub(crate) struct FrameLayout {
    /// the offset of every local with a value (`None`: no storage)
    offsets: Vec<Option<u64>>,
    /// the bytes of the frame (a multiple of [`FRAME_ALIGN`])
    size: u64,
}

/// The alignment of every frame: enough for every value.
const FRAME_ALIGN: u64 = 16;

/// Where a call returns to: the caller's destination place and the block it continues with.
#[derive(Debug, Clone, Copy)]
pub(crate) struct ReturnTo<'a> {
    destination: &'a Place,
    target: BlockId,
}

/// The hidden arguments of an implicit destructor (`codegen::symbols::ORIGINAL_PARAM`): the address of the value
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
    frames: Vec<Frame<'a>>,
    frame_layouts: FxHashMap<DefId, Rc<FrameLayout>>,
    limits: Limits,
    /// the command-line arguments, the program's name first
    pub(crate) args: Vec<String>,
    steps: u64,
    /// the storage of every global with a value
    globals: FxHashMap<DefId, Addr>,
    /// the static storage of every string literal used so far
    literals: FxHashMap<Vec<u8>, Addr>,
    /// the address of every function whose address was taken
    functions: FxHashMap<DefId, Addr>,
    /// the static empty growable array of the runtime (`codegen::EMPTY_BUFFER`)
    empty_buffer: Option<Addr>,
    /// the result of the last frame the runtime started, with the destructor arguments it ended with
    returned: Option<(super::values::Val, Option<DestructorArgs>)>,
    /// the span of the statement or terminator being executed
    span: Span,
}

impl<'a> Machine<'a> {
    pub(crate) fn new(
        program: &'a Program,
        typed: &'a Typed,
        bodies: &'a FxHashMap<DefId, Body>,
        layouts: TypeLayouts<'a>,
        host: &'a mut dyn Host,
        config: &super::Config,
    ) -> Machine<'a> {
        Machine {
            program,
            typed,
            bodies,
            layouts,
            mem: Memory::new(),
            host,
            texts: TextBuffers::default(),
            frames: Vec::new(),
            frame_layouts: FxHashMap::default(),
            limits: config.limits,
            args: config.args.clone(),
            steps: 0,
            globals: FxHashMap::default(),
            literals: FxHashMap::default(),
            functions: FxHashMap::default(),
            empty_buffer: None,
            returned: None,
            span: Span::default(),
        }
    }

    /// The frame being executed.
    pub(crate) fn frame(&self) -> &Frame<'a> {
        self.frames.last().expect("a frame")
    }

    fn frame_mut(&mut self) -> &mut Frame<'a> {
        self.frames.last_mut().expect("a frame")
    }

    /// The address of the local `l` of the current frame (the frame's start for a local without storage).
    pub(crate) fn local_addr(&self, l: Local) -> Addr {
        let f = self.frame();
        let offset = f.layout.offsets.get(l.0 as usize).copied().flatten().unwrap_or(0);
        Addr::new(Memory::STACK, f.base + offset)
    }

    /// The frame layout of `body`, computed once.
    fn frame_layout(&mut self, body: &Body) -> Rc<FrameLayout> {
        if let Some(l) = self.frame_layouts.get(&body.owner) {
            return l.clone();
        }
        let mut size = 0u64;
        let mut offsets = Vec::with_capacity(body.locals.len());
        for decl in &body.locals {
            let layout = self.layouts.layout(decl.ty);
            if layout.size == 0 {
                offsets.push(None);
                continue;
            }
            size = size.next_multiple_of(layout.align.max(1));
            offsets.push(Some(size));
            size += layout.size;
        }
        let layout = Rc::new(FrameLayout { offsets, size: size.next_multiple_of(FRAME_ALIGN) });
        self.frame_layouts.insert(body.owner, layout.clone());
        layout
    }

    /// Pushes a frame for `body` with zeroed locals; the caller then stores the arguments.
    pub(crate) fn push_frame(&mut self, body: &'a Body, return_to: Option<ReturnTo<'a>>) -> Run<()> {
        let layout = self.frame_layout(body);
        let base = self.mem.stack_len();
        let end = base + layout.size;
        if end > self.limits.stack_bytes {
            let mib = self.limits.stack_bytes >> 20;
            return Err(Stop::Limit(format!(
                "stopped: the interpreter's stack ({mib} MiB) is exhausted after {} nested calls",
                self.frames.len()
            )));
        }
        self.mem.resize_stack(end);
        let module = items::def_module(self.program, body.owner);
        self.frames.push(Frame { body, module, base, layout, block: 0, stmt: 0, return_to, destructor: None });
        Ok(())
    }

    /// Pops the current frame and releases its stack.
    fn pop_frame(&mut self) -> Frame<'a> {
        let frame = self.frames.pop().expect("a frame");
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

    /// Executes the next statement or terminator of the current frame.
    fn step(&mut self) -> Run<()> {
        self.steps += 1;
        if self.steps > self.limits.steps {
            return Err(steps_exhausted(self.limits.steps));
        }
        let (body, block, stmt) = {
            let f = self.frame();
            (f.body, f.block, f.stmt)
        };
        let bb: &'a BasicBlock = &body.blocks[block];
        match bb.statements.get(stmt) {
            Some(st) => {
                self.span = st.origin.span;
                self.frame_mut().stmt += 1;
                self.statement(st)
            }
            None => {
                self.span = bb.terminator.origin.span;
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
            StatementKind::DestroyGroup { places, partial, .. } => self.destroy_group(places, partial),
            StatementKind::Rt(op) => self.rt_op(op, span),
            StatementKind::ReleaseLocks { targets } if targets.is_empty() => Ok(()),
            StatementKind::ReleaseLocks { .. } | StatementKind::ReleaseInner { .. } => {
                Err(self.unsupported("the locks of `lock` blocks on shared-mutable storage"))
            }
            // storage of locals is the frame's for the whole call; obligations are removed by hybrid borrow checking
            StatementKind::StorageLive(_)
            | StatementKind::StorageDead(_)
            | StatementKind::EmptyObligation(_)
            | StatementKind::CondObligation(_)
            | StatementKind::Nop => Ok(()),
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
        let at = self.frames.last().map(|f| {
            let span = self.span;
            let (file, line, col) = items::location(self.program, f.module, span.lo);
            format!("\n  at {file}:{line}:{col} in {}", items::item_path(self.program, f.body.owner))
        });
        Stop::Fault(format!("{}{}", fault.0, at.unwrap_or_default()))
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

    /// The panic of the runtime when no memory is left (`oofrt_check_oom`).
    pub(crate) fn out_of_memory(&self) -> Stop {
        Stop::Panic("panic: out of memory\n  at <runtime>:0:0\n".to_string())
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
