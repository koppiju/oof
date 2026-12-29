//! Stack bounds of the generated code (book: `hbc/stack.md`, "Bounds").
//!
//! clang reports the frame size of every function it compiled and the calls between them (`clang.rs`). On this call graph — the one that runs: after inlining, with the runtime and the
//! compiler-generated glue — the *need* of a function is its frame plus the largest need of a function it calls
//! ([`Frames::need`]):
//!
//! - a call of a function that checks the stack ([`Symbols::checked`]) needs only the frame of that function: the
//!   check passes only if the *reserve* remains below that frame, and the reserve is the largest need of a checking
//!   function ([`analyze`]);
//! - a recursion whose depth is proven ([`Symbols::recursions`]) needs the frames of all its functions once per
//!   round (in a round every function of the recursion has at most one activation);
//! - a recursion bounded by the input ([`Symbols::measured`]) is entered only by calls that check the stack before:
//!   such a call needs nothing (like the call of a checking function, which needs its frame only); the check asks for
//!   a budget ([`analyze`]): per round, the frames of all the recursion's functions; once, the largest frame of a
//!   caller and the largest need of what the recursion calls;
//! - a function the C compiler did not compile (the C library, `extern` functions) needs the size
//!   its declaration states ([`Symbols::foreign_sizes`]), else the allowance [`EXTERNAL_FRAMES`], and if it may call back into the program ([`Symbols::calling_back`]), the largest need of a
//!   function it may call (a call through a pointer counts the same for the foreign functions the pointer may hold,
//!   [`Symbols::foreign_targets`]);
//! - every other cycle, a frame of unbounded size and a call through a pointer with unknown targets have no bound
//!   ([`Unbounded`]): the entry points that reach them are reported as not bounded.
//!
//! So the bound of an entry point holds for the generated code whatever the MIR-level analysis (`hbc::stack`) saw:
//! a cycle it missed (in glue, in the runtime) makes the bound fail here instead of being wrong.
//!
//! *Calls through pointers.* The call graph of the C compiler does not name their targets. The targets are known
//! per caller ([`Frames::pointer_callees`]): a function of the program calls one of [`Symbols::pointer_targets`];
//! the runtime calls the callbacks named in [`RUNTIME_CALLBACKS`] (among them the work items of destruction and of
//! the walks over owned values, `work_list.rs`).

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;

use super::units::{DataDef, DataLinkage};
use super::work_list;
use crate::datastructures::stack::{EXTERNAL_FRAMES, EntryStack, StackPlan, StackUse};
use crate::datastructures::types::def::DefId;

/// The stack a function of a recursion bounded by the input is assumed to need per activation where the build
/// computes no bound (the counterpart of the default reserve of the stack checks, `OOFRT_STACK_DEFAULT_RESERVE`).
pub const DEFAULT_ACTIVATION: u64 = 1024;

/// The node of the C compiler's call graph that stands for the unknown target of a call through a pointer.
pub const POINTER_CALL: &str = "__indirect_call";

/// The function of the runtime that runs every task, on whichever thread (D232): it calls the thread hooks and the
/// task's entry. What runs below it (the thread's start, the loop of an executor's thread) is outside of the frames of
/// the program, covered by the runtime's own allowance.
const THREAD_MAIN: &str = "oofrt_run_task";

/// The hooks every thread runs when it starts and before it ends (`c_parts::globals`).
const THREAD_HOOKS: [&str; 2] = ["oof_init_tls", "oof_drop_tls"];

/// Whether the function with the given C name may be the target of a call through a pointer.
type Callable = fn(&str) -> bool;

/// The functions of the runtime that call through a pointer, with which functions they may call.
const RUNTIME_CALLBACKS: [(&str, Callable); 3] = [
    ("oofrt_update_views", |f| f.starts_with("oofrt_add_") || f.starts_with("oofrt_remove_")),
    ("oofrt_check_interleaved", |f| f.starts_with("oof_within_")),
    ("oofrt_work_run", work_list::is_work_item),
];

/// The C name of the function with the MIR body of `def`.
pub(crate) fn body_symbol(def: DefId) -> String {
    format!("oof_f_{}", def.0)
}

/// The C name of the entry function of the context lifted into `func`.
pub(crate) fn context_entry(func: DefId) -> String {
    format!("oof_ctx_run_{}", func.0)
}

/// The C name of the budget (`size_t[2]`: bytes per round, bytes once) of the checks before the calls that enter the
/// measured recursion number `k` of the stack plan.
pub(crate) fn need_budget_symbol(k: usize) -> String {
    format!("oof_stack_need_{k}")
}

/// The weak definition of the budget of the measured recursion number `k` (of `funcs` functions) that holds where the
/// build computes none: [`DEFAULT_ACTIVATION`] per function and round, the default reserve once.
pub(crate) fn default_need_budget(k: usize, funcs: usize) -> DataDef {
    DataDef {
        decl: format!("const size_t {}[2]", need_budget_symbol(k)),
        init: Some(format!("{{{}, OOFRT_STACK_DEFAULT_RESERVE}}", DEFAULT_ACTIVATION * funcs as u64)),
        linkage: DataLinkage::Weak,
    }
}

/// The C name of the constant that holds the stack bound of the context lifted into `func`.
pub(crate) fn context_symbol(func: DefId) -> String {
    format!("oof_stack_ctx_{}", func.0)
}

/// What the bound computation knows about the functions of the program, by their C names.
#[derive(Debug, Clone, Default)]
pub struct Symbols {
    /// the functions that check the stack when they are entered
    pub checked: BTreeSet<String>,
    /// the recursions whose depth is proven: their functions, with the largest number of nested rounds
    pub recursions: Vec<(BTreeSet<String>, u64)>,
    /// the functions a call through a pointer in the program may reach
    pub pointer_targets: BTreeSet<String>,
    /// the foreign functions among those (the runtime may define some of them)
    pub foreign_targets: BTreeSet<String>,
    /// the stack sizes stated by the declarations of foreign functions
    pub foreign_sizes: BTreeMap<String, u64>,
    /// the foreign functions that may call back into the program, and the functions they may call
    pub calling_back: BTreeSet<String>,
    pub called_back: BTreeSet<String>,
    /// the recursions bounded by the input, by their index in the stack plan
    pub measured: Vec<Measured>,
    /// the contexts: entry function, bound constant and the name shown in reports
    pub contexts: Vec<Context>,
}

/// A recursion bounded by the input: entered only by calls that check the stack before.
#[derive(Debug, Clone, Default)]
pub struct Measured {
    pub functions: BTreeSet<String>,
    /// the functions with a check before a call of one of `functions`
    pub callers: BTreeSet<String>,
}

/// A context of the program.
#[derive(Debug, Clone)]
pub struct Context {
    pub entry: String,
    pub bound_symbol: String,
    pub shown: String,
}

impl Symbols {
    /// The symbols of the plan `plan`; `shown` names a context in reports.
    pub fn of(plan: &StackPlan, shown: &dyn Fn(DefId) -> String) -> Symbols {
        Symbols {
            checked: plan.checks.iter().map(|c| body_symbol(c.func)).collect(),
            recursions: plan.bounded.iter().map(|b| (b.funcs.iter().map(|f| body_symbol(*f)).collect(), b.depth)).collect(),
            pointer_targets: plan.pointer_targets.iter().map(|f| body_symbol(*f)).collect(),
            foreign_targets: plan.foreign_targets.clone(),
            foreign_sizes: plan.foreign_sizes.clone(),
            calling_back: plan.calling_back.clone(),
            called_back: plan.called_back.iter().map(|f| body_symbol(*f)).collect(),
            measured: plan
                .measured
                .iter()
                .map(|m| Measured {
                    functions: m.funcs.iter().map(|f| body_symbol(*f)).collect(),
                    callers: m.entries.iter().map(|e| body_symbol(e.caller)).collect(),
                })
                .collect(),
            contexts: plan
                .contexts
                .iter()
                .map(|f| Context { entry: context_entry(*f), bound_symbol: context_symbol(*f), shown: shown(*f) })
                .collect(),
        }
    }
}

/// Why a function has no stack bound.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Unbounded {
    /// the functions call each other in a cycle without a stack check
    Cycle(Vec<String>),
    /// the frame of the function has no constant bound
    DynamicFrame(String),
    /// the function calls through a pointer whose targets are not known
    UnknownCall(String),
    /// the function is not part of the generated code the C compiler reported
    Missing(String),
    /// the function belongs to a recursion bounded by the input, and is called without a check before the call
    ByInput(String),
}

impl std::fmt::Display for Unbounded {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Unbounded::Cycle(path) => write!(f, "recursion without a stack check: {}", path.join(" -> ")),
            Unbounded::DynamicFrame(name) => write!(f, "the frame of {name} has no constant size"),
            Unbounded::UnknownCall(name) => write!(f, "{name} calls through a pointer with unknown targets"),
            Unbounded::Missing(name) => write!(f, "the C compiler reported no frame for {name}"),
            Unbounded::ByInput(name) => write!(f, "{name} recurses as deep as its input, but no check precedes this call"),
        }
    }
}

/// A function of the generated code.
#[derive(Debug, Clone, Default)]
struct Frame {
    /// the size of its frame (`None`: the C compiler did not compile the function)
    bytes: Option<u64>,
    /// the size is not a bound
    dynamic: bool,
    callees: BTreeSet<String>,
}

/// The frames and calls of the generated code, by the node names of the C compiler's call graph: the name of a
/// function, preceded by `file:` if it is local to its file.
#[derive(Debug, Clone, Default)]
pub struct Frames {
    frames: BTreeMap<String, Frame>,
}

/// The name of the function of a node: without the file of a local function and without the suffix of a copy the
/// C compiler specialized (`.constprop.0`).
fn function_name(node: &str) -> &str {
    let name = node.rsplit(':').next().unwrap_or(node);
    name.split('.').next().unwrap_or(name)
}

impl Frames {
    /// Whether a function calls `function` by its name.
    fn calls(&self, function: &str) -> bool {
        self.frames.values().any(|f| f.callees.contains(function))
    }

    /// The frames in a text form that [`Frames::parse`] reads back (the runtime cache keeps those of the runtime):
    /// one function per line, `node<TAB>bytes<TAB>kind<TAB>callees`, where the bytes are `-` if unknown, the kind is
    /// `dynamic` or `static`, and the callees are separated by spaces.
    pub fn text(&self) -> String {
        let mut out = String::new();
        for (node, frame) in &self.frames {
            let bytes = frame.bytes.map_or_else(|| "-".to_string(), |b| b.to_string());
            let kind = if frame.dynamic { "dynamic" } else { "static" };
            let callees: Vec<&str> = frame.callees.iter().map(String::as_str).collect();
            let _ = writeln!(out, "{node}\t{bytes}\t{kind}\t{}", callees.join(" "));
        }
        out
    }

    /// Adds the functions of `text`, written by [`Frames::text`].
    pub fn parse(&mut self, text: &str) {
        for line in text.lines() {
            let mut fields = line.split('\t');
            let (Some(node), Some(bytes), Some(kind)) = (fields.next(), fields.next(), fields.next()) else { continue };
            let callees = fields.next().unwrap_or("").split(' ').filter(|c| !c.is_empty()).map(str::to_string);
            self.add(node, bytes.parse().ok(), kind == "dynamic", callees);
        }
    }

    /// Adds the function `name` with a frame of `bytes` (`None`: not compiled by the reporting compiler; `dynamic`:
    /// the size is not a bound) and the calls to `callees` (a call through a pointer is [`POINTER_CALL`]). A function
    /// added twice holds the frames of both (a function and its adapter, which run together) and all their calls.
    pub fn add(&mut self, name: &str, bytes: Option<u64>, dynamic: bool, callees: impl IntoIterator<Item = String>) {
        let frame = self.frames.entry(name.to_string()).or_default();
        frame.bytes = match (frame.bytes, bytes) {
            (Some(a), Some(b)) => Some(a.saturating_add(b)),
            (a, b) => a.or(b),
        };
        frame.dynamic |= dynamic;
        frame.callees.extend(callees);
    }

    /// Adds the functions and calls of `other`.
    pub fn extend(&mut self, other: Frames) {
        for (name, frame) in other.frames {
            self.add(&name, frame.bytes, frame.dynamic, frame.callees);
        }
    }

    /// Whether no function was read.
    pub fn is_empty(&self) -> bool {
        self.frames.is_empty()
    }

    /// The nodes of the functions named `name`.
    fn named(&self, name: &str) -> Vec<&String> {
        self.frames.keys().filter(|node| function_name(node) == name).collect()
    }

    /// The nodes of the foreign function `name`: the name itself if the generated code does not define the function
    /// ([`Needs::need`] then counts the allowance and what it calls back).
    fn nodes_of(&self, name: &str) -> Vec<String> {
        let nodes = self.named(name);
        if nodes.is_empty() { vec![name.to_string()] } else { nodes.into_iter().cloned().collect() }
    }

    /// The functions the call through a pointer in `caller` may reach, if they are known.
    fn pointer_callees(&self, caller: &str, symbols: &Symbols) -> Option<Vec<String>> {
        let name = function_name(caller);
        if name.starts_with("oof_f_") {
            let own = symbols.pointer_targets.iter().flat_map(|t| self.named(t)).cloned();
            return Some(own.chain(symbols.foreign_targets.iter().flat_map(|t| self.nodes_of(t))).collect());
        }
        let (_, callable) = RUNTIME_CALLBACKS.iter().find(|(f, _)| *f == name)?;
        Some(self.frames.keys().filter(|node| callable(function_name(node))).cloned().collect())
    }
}

/// The computation of the needs over [`Frames`].
struct Needs<'f> {
    frames: &'f Frames,
    symbols: &'f Symbols,
    /// the functions whose need is being computed, in call order
    path: Vec<String>,
    done: HashMap<String, Result<u64, Unbounded>>,
}

impl<'f> Needs<'f> {
    fn checked(&self, node: &str) -> bool {
        self.symbols.checked.contains(function_name(node))
    }

    /// The recursion bounded by the input that `node` belongs to.
    fn measured(&self, node: &str) -> Option<&Measured> {
        self.symbols.measured.iter().find(|m| m.functions.contains(function_name(node)))
    }

    /// Whether the call of `callee` in `caller` enters a recursion bounded by the input after a check: the check
    /// covers what the recursion needs.
    fn covered(&self, caller: &str, callee: &str) -> bool {
        self.measured(callee).is_some_and(|m| m.callers.contains(function_name(caller)))
    }

    /// The budget of the checks before the calls that enter the recursion `m`: per round the frames of all its
    /// functions (and their copies), once the largest frame of a checking caller and the largest need of a function
    /// the recursion calls.
    fn budget(&mut self, m: &Measured) -> Result<[u64; 2], Unbounded> {
        let frames = self.frames;
        let group: Vec<&String> = m.functions.iter().flat_map(|f| frames.named(f)).collect();
        let mut unit: u64 = 0;
        let mut below = 0;
        for node in &group {
            let frame = &frames.frames[*node];
            if frame.dynamic {
                return Err(Unbounded::DynamicFrame(function_name(node).to_string()));
            }
            unit = unit.saturating_add(frame.bytes.unwrap_or(0));
            let outside: Vec<&String> = frame.callees.iter().filter(|c| !group.contains(c) && !self.covered(node, c)).collect();
            for callee in outside {
                below = below.max(self.callee_need(node, callee)?);
            }
        }
        let callers = m.callers.iter().flat_map(|c| frames.named(c));
        let caller = callers.filter_map(|c| frames.frames[c].bytes).max().unwrap_or(0);
        Ok([unit, caller.saturating_add(below)])
    }

    /// The stack the call of `callee` in `node` needs ([`POINTER_CALL`]: the largest of the targets).
    fn callee_need(&mut self, node: &str, callee: &str) -> Result<u64, Unbounded> {
        if callee != POINTER_CALL {
            return self.call(callee);
        }
        let unknown = || Unbounded::UnknownCall(function_name(node).to_string());
        let mut most = 0;
        for target in self.frames.pointer_callees(node, self.symbols).ok_or_else(unknown)? {
            most = most.max(self.call(&target)?);
        }
        Ok(most)
    }

    /// The stack the call of `node` needs until it returns or its stack check runs: only its frame if it checks
    /// the stack (the reserve covers what follows), else its [`Needs::need`].
    fn call(&mut self, node: &str) -> Result<u64, Unbounded> {
        match self.frames.frames.get(node).and_then(|f| f.bytes) {
            Some(bytes) if self.checked(node) => Ok(bytes),
            _ => self.need(node),
        }
    }

    /// The stack `node` needs from its call to its return, its frame included, where the calls of checking
    /// functions count as [`Needs::call`] says.
    fn need(&mut self, node: &str) -> Result<u64, Unbounded> {
        if let Some(known) = self.done.get(node) {
            return known.clone();
        }
        if let Some(from) = self.path.iter().position(|f| f == node) {
            let mut cycle: Vec<String> = self.path[from..].iter().map(|f| function_name(f).to_string()).collect();
            cycle.push(function_name(node).to_string());
            return Err(Unbounded::Cycle(cycle));
        }
        self.path.push(node.to_string());
        let need = self.need_on_path(node);
        self.path.pop();
        self.done.insert(node.to_string(), need.clone());
        need
    }

    fn need_on_path(&mut self, node: &str) -> Result<u64, Unbounded> {
        let frames = self.frames;
        let Some(frame) = frames.frames.get(node).filter(|f| f.bytes.is_some()) else {
            let mut below = 0;
            for callback in self.callbacks(node) {
                below = below.max(self.call(callback)?);
            }
            let own = self.symbols.foreign_sizes.get(node).copied().unwrap_or(EXTERNAL_FRAMES);
            return Ok(own.saturating_add(below));
        };
        if frame.dynamic {
            return Err(Unbounded::DynamicFrame(function_name(node).to_string()));
        }
        if self.measured(node).is_some() {
            return Err(Unbounded::ByInput(function_name(node).to_string()));
        }
        // the copies of the functions of a recursion with a proven depth: together they hold one round
        let recursion = self.symbols.recursions.iter().find(|(funcs, _)| funcs.contains(function_name(node)));
        let depth = recursion.map(|(_, depth)| *depth);
        let group: Vec<&String> = recursion.map_or_else(Vec::new, |(funcs, _)| funcs.iter().flat_map(|f| frames.named(f)).collect());
        let mut own = frame.bytes.unwrap_or(0);
        let mut callees: BTreeSet<&String> = frame.callees.iter().collect();
        if let Some(depth) = depth {
            // (an upper bound: where the sum or the product leaves `u64` it stays the largest value, never a wrapped
            // small one)
            let activation = group.iter().filter_map(|g| frames.frames[*g].bytes).fold(0u64, u64::saturating_add);
            own = activation.saturating_mul(depth);
            callees = group.iter().flat_map(|g| &frames.frames[*g].callees).filter(|c| !group.contains(c)).collect();
            if let Some(dynamic) = group.iter().find(|g| frames.frames[**g].dynamic) {
                return Err(Unbounded::DynamicFrame(function_name(dynamic).to_string()));
            }
        }
        let mut below = 0;
        let uncovered: Vec<&String> = callees.into_iter().filter(|c| !self.covered(node, c)).collect();
        for callee in uncovered {
            below = below.max(self.callee_need(node, callee)?);
        }
        Ok(own.saturating_add(below))
    }

    /// The functions of the program that the foreign function `node` may call.
    fn callbacks(&self, node: &str) -> Vec<&'f String> {
        let (frames, symbols) = (self.frames, self.symbols);
        match symbols.calling_back.contains(function_name(node)) {
            true => symbols.called_back.iter().flat_map(|f| frames.named(f)).collect(),
            false => Vec::new(),
        }
    }

    /// Whether `node` reaches a function that checks the stack.
    fn reaches_check(&self, node: &str) -> bool {
        let mut seen: BTreeSet<&str> = BTreeSet::new();
        let mut todo = vec![node];
        while let Some(n) = todo.pop() {
            if !seen.insert(n) {
                continue;
            }
            if self.checked(n) || self.symbols.measured.iter().any(|m| m.callers.contains(function_name(n))) {
                return true;
            }
            todo.extend(self.callbacks(n).into_iter().map(String::as_str));
            let Some(frame) = self.frames.frames.get(n) else { continue };
            todo.extend(frame.callees.iter().map(String::as_str));
            if frame.callees.contains(POINTER_CALL) {
                todo.extend(self.symbols.pointer_targets.iter().flat_map(|t| self.frames.named(t)).map(String::as_str));
            }
        }
        false
    }

    /// The bound of the entry point shown as `entry`, which runs the functions `nodes` one after the other on top
    /// of `base` bytes. An entry point without a function in the call graph has no bound.
    fn entry(&mut self, entry: &str, base: u64, nodes: &[&String]) -> EntryStack {
        let mut bytes: Result<u64, Unbounded> = match nodes {
            [] => Err(Unbounded::Missing(entry.to_string())),
            _ => Ok(0),
        };
        for node in nodes {
            bytes = bytes.and_then(|b| Ok(b.max(self.need(node)?)));
        }
        EntryStack {
            entry: entry.to_string(),
            bytes: bytes.as_ref().ok().map(|b| b.saturating_add(base)),
            checked: nodes.iter().any(|n| self.reaches_check(n)),
            unbounded: bytes.err().map(|why| why.to_string()),
        }
    }
}

/// The stack needs of the functions of a program: the building block of the bounds of entry points. An entry
/// point that runs on a stack of its own needs [`StackNeeds::of`] its function; entry points that interrupt each
/// other on one stack need the sum that [`nested`] computes from the needs of their functions.
pub struct StackNeeds<'f> {
    needs: Needs<'f>,
}

impl<'f> StackNeeds<'f> {
    pub fn new(frames: &'f Frames, symbols: &'f Symbols) -> StackNeeds<'f> {
        StackNeeds { needs: Needs { frames, symbols, path: Vec::new(), done: HashMap::new() } }
    }

    /// The stack the function with the C name `function` needs from its call to its return (up to the stack
    /// checks it reaches): the largest need of its copies. `Err` says why there is no bound.
    pub fn of(&mut self, function: &str) -> Result<u64, Unbounded> {
        let nodes = self.needs.frames.named(function);
        if nodes.is_empty() {
            return Err(Unbounded::Missing(function.to_string()));
        }
        nodes.into_iter().try_fold(0, |most, node| Ok(most.max(self.needs.need(node)?)))
    }

    /// Whether `function` reaches a stack check: its need then holds only up to that check.
    pub fn reaches_check(&self, function: &str) -> bool {
        self.needs.frames.named(function).iter().any(|n| self.needs.reaches_check(n))
    }
}

/// The stack that entry points need which interrupt each other on one stack: `base` is the need of the code at
/// the bottom, `levels[p]` the largest need of an entry point of priority `p`. An entry point only interrupts code
/// of a lower priority, so at most one per priority is active at a time and the needs add up (Lean:
/// `StackBounds.shared_stack`).
pub fn nested(base: u64, levels: &[u64]) -> u64 {
    levels.iter().fold(base, |sum, level| sum.saturating_add(*level))
}

/// The stack bounds of the program with the frames `frames`: of `main`, of every context of `symbols` and the
/// reserve of the stack checks. A context runs below the thread function of the runtime, which also runs what it
/// calls itself and the thread hooks.
pub fn analyze(frames: &Frames, symbols: &Symbols) -> StackUse {
    let mut needs = Needs { frames, symbols, path: Vec::new(), done: HashMap::new() };
    let mut entries = vec![needs.entry("main", 0, &frames.named("main"))];
    let thread_main = frames.named(THREAD_MAIN);
    let thread: u64 = thread_main.iter().filter_map(|n| frames.frames[*n].bytes).max().unwrap_or(0);
    let mut around: Vec<&String> = THREAD_HOOKS.iter().flat_map(|hook| frames.named(hook)).collect();
    around.extend(thread_main.iter().flat_map(|n| &frames.frames[*n].callees).filter(|c| *c != POINTER_CALL));
    for context in &symbols.contexts {
        let mut run = frames.named(&context.entry);
        if !run.is_empty() {
            run.extend(&around);
        }
        entries.push(needs.entry(&context.shown, thread, &run));
    }
    let checking: Vec<&String> = frames.frames.keys().filter(|n| needs.checked(n)).collect();
    let reserve = checking.iter().try_fold(0u64, |most, node| Ok::<_, Unbounded>(most.max(needs.need(node)?)));
    let budgets = symbols.measured.iter().map(|m| needs.budget(m).ok()).collect();
    let stated = symbols.foreign_sizes.iter().filter(|(name, _)| frames.calls(name)).map(|(_, size)| *size).max();
    let reserve = reserve.ok().filter(|_| !checking.is_empty());
    StackUse { entries, reserve, external: EXTERNAL_FRAMES, stated, budgets }
}

/// The C definitions of the constants of the runtime and of the generated code that hold the bounds of `stack`
/// (`oofrt.h`, "stack"), linked into every program. The reserve
/// of the stack checks is defined only here (the computed one, else the default of the runtime); the bounds of the
/// contexts replace the weak definitions of the generated code that say "unknown". The stack of a context that
/// reaches a stack check stays at the default size: how deep it recurses is not known.
pub fn definitions(stack: &StackUse, symbols: &Symbols) -> String {
    let mut out = String::from("/* generated by oofc: stack bounds */\n#include \"oofrt.h\"\n");
    let reserve = stack.reserve.map_or_else(|| "OOFRT_STACK_DEFAULT_RESERVE".into(), |r| r.to_string());
    let _ = writeln!(out, "const size_t oofrt_stack_reserve = {reserve};");
    for (k, budget) in stack.budgets.iter().enumerate() {
        if let Some([unit, base]) = budget {
            let _ = writeln!(out, "const size_t {}[2] = {{{unit}, {base}}};", need_budget_symbol(k));
        }
    }
    // the first entry is `main`, whose stack the system sizes
    for (context, entry) in symbols.contexts.iter().zip(stack.entries.iter().skip(1)) {
        if let Some(bytes) = entry.bytes.filter(|_| !entry.checked) {
            let _ = writeln!(out, "const size_t {} = {bytes};", context.bound_symbol);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_foreign_function_counts_with_the_size_it_states() {
        let frames = call_graph(&[("main", 16)], &[("main", "deep"), ("main", "other")]);
        let sizes = |size: u64| Symbols { foreign_sizes: [("deep".to_string(), size)].into(), ..Symbols::default() };
        let large = analyze(&frames, &sizes(256_000));
        assert_eq!((large.entries[0].bytes, large.stated), (Some(16 + 256_000), Some(256_000)));
        // (the other function still counts with the allowance)
        assert_eq!(analyze(&frames, &sizes(100)).entries[0].bytes, Some(16 + EXTERNAL_FRAMES));
        let unused = Symbols { foreign_sizes: [("absent".to_string(), 256_000)].into(), ..Symbols::default() };
        assert_eq!(analyze(&frames, &unused).stated, None);
    }

    /// The frames of the functions `nodes` (name, frame size; 0: not compiled) with the calls `edges`.
    fn call_graph(nodes: &[(&str, u64)], edges: &[(&str, &str)]) -> Frames {
        let mut frames = Frames::default();
        for (name, bytes) in nodes {
            let callees = edges.iter().filter(|(from, _)| from == name).map(|(_, to)| to.to_string());
            frames.add(name, (*bytes != 0).then_some(*bytes), false, callees);
        }
        for (from, to) in edges.iter().filter(|(from, _)| !nodes.iter().any(|(n, _)| n == from)) {
            frames.add(from, None, false, [to.to_string()]);
        }
        frames
    }

    fn symbols(checked: &[&str], recursions: &[(&[&str], u64)]) -> Symbols {
        let functions = |fs: &[&str]| fs.iter().map(|s| s.to_string()).collect();
        Symbols {
            checked: checked.iter().map(|s| s.to_string()).collect(),
            recursions: recursions.iter().map(|(fs, d)| (functions(fs), *d)).collect(),
            ..Symbols::default()
        }
    }

    #[test]
    fn the_frames_text_reads_back() {
        let mut frames = Frames::default();
        frames.add("a.opt.ll:f", Some(48), false, ["free".to_string(), "g".to_string()]);
        frames.add("g", Some(32), true, []);
        frames.add("free", None, false, []);
        let mut read = Frames::default();
        read.parse(&frames.text());
        assert_eq!(read.text(), frames.text());
        let f = &read.frames["a.opt.ll:f"];
        assert_eq!((f.bytes, f.dynamic, f.callees.len()), (Some(48), false, 2));
        assert!(read.frames["g"].dynamic);
        assert_eq!(read.frames["free"].bytes, None);
    }

    #[test]
    fn the_bound_of_a_call_tree_is_its_deepest_path() {
        let frames = call_graph(&[("main", 16), ("a", 100), ("b", 40), ("c", 80)], &[("main", "a"), ("main", "b"), ("b", "c")]);
        let stack = analyze(&frames, &Symbols::default());
        assert_eq!(stack.entries[0].bytes, Some(16 + 40 + 80));
        assert!(stack.proven());
        assert_eq!(stack.reserve, None);
    }

    #[test]
    fn functions_the_c_compiler_did_not_compile_get_the_allowance() {
        let frames = call_graph(&[("main", 16), ("printf", 0)], &[("main", "printf")]);
        assert_eq!(analyze(&frames, &Symbols::default()).entries[0].bytes, Some(16 + EXTERNAL_FRAMES));
    }

    #[test]
    fn recursion_without_a_check_has_no_bound() {
        let frames = call_graph(&[("main", 16), ("oof_free_1", 32), ("oof_free_2", 32)], &[
            ("main", "oof_free_1"),
            ("oof_free_1", "oof_free_2"),
            ("oof_free_2", "oof_free_1"),
        ]);
        let stack = analyze(&frames, &Symbols::default());
        assert_eq!(stack.entries[0].bytes, None);
        let why = stack.entries[0].unbounded.clone().unwrap();
        assert_eq!(why, "recursion without a stack check: oof_free_1 -> oof_free_2 -> oof_free_1");
        assert!(!stack.proven());
    }

    #[test]
    fn a_stack_check_bounds_the_code_between_two_checks() {
        // main -> f (checks) -> g -> f, g -> leaf
        let frames = call_graph(&[("main", 16), ("oof_f_1", 48), ("oof_f_2", 64), ("leaf", 200)], &[
            ("main", "oof_f_1"),
            ("oof_f_1", "oof_f_2"),
            ("oof_f_2", "oof_f_1"),
            ("oof_f_2", "leaf"),
        ]);
        let stack = analyze(&frames, &symbols(&["oof_f_1"], &[]));
        // up to the check: the frames of main and of the checking function
        assert_eq!(stack.entries[0].bytes, Some(16 + 48));
        assert!(stack.entries[0].checked && !stack.proven());
        // after a passing check: f, g, and the larger of the leaf and the next frame of f
        assert_eq!(stack.reserve, Some(48 + 64 + 200));
    }

    #[test]
    fn a_proven_depth_multiplies_the_frames_of_all_copies() {
        let frames = call_graph(&[("main", 16), ("oof_f_1", 48), ("oof_f_1.part.0", 32), ("leaf", 100)], &[
            ("main", "oof_f_1"),
            ("oof_f_1", "oof_f_1.part.0"),
            ("oof_f_1.part.0", "oof_f_1"),
            ("oof_f_1.part.0", "leaf"),
        ]);
        let stack = analyze(&frames, &symbols(&[], &[(&["oof_f_1"], 10)]));
        assert_eq!(stack.entries[0].bytes, Some(16 + 10 * (48 + 32) + 100));
        assert!(stack.proven());
    }

    #[test]
    fn a_proven_mutual_recursion_needs_the_frames_of_all_its_functions_per_round() {
        let frames = call_graph(&[("main", 16), ("oof_f_1", 48), ("oof_f_2", 32), ("leaf", 100), ("other", 200)], &[
            ("main", "oof_f_1"),
            ("oof_f_1", "oof_f_2"),
            ("oof_f_2", "oof_f_1"),
            ("oof_f_2", "leaf"),
            ("main", "other"),
        ]);
        let stack = analyze(&frames, &symbols(&[], &[(&["oof_f_1", "oof_f_2"], 4)]));
        assert_eq!(stack.entries[0].bytes, Some(16 + 4 * (48 + 32) + 100));
        assert!(stack.proven());
    }

    /// Frames whose sum leaves `u64` give the largest bound, not the low bits of the sum.
    #[test]
    fn the_frames_of_a_round_never_add_up_to_a_small_bound() {
        let huge = 1 << 63;
        let frames = call_graph(&[("main", 16), ("oof_f_1", huge), ("oof_f_2", huge)], &[
            ("main", "oof_f_1"),
            ("oof_f_1", "oof_f_2"),
            ("oof_f_2", "oof_f_1"),
        ]);
        let stack = analyze(&frames, &symbols(&[], &[(&["oof_f_1", "oof_f_2"], 1)]));
        assert_eq!(stack.entries[0].bytes, Some(u64::MAX));
    }

    #[test]
    fn a_recursion_bounded_by_the_input_is_budgeted_by_the_checks_before_its_calls() {
        // main -> f_1 (checks before calling f_2) -> f_2 -> f_2, f_2 -> leaf; main -> f_3 -> f_2 without a check
        let nodes = [("main", 16), ("oof_f_1", 40), ("oof_f_2", 48), ("leaf", 100), ("oof_f_3", 8)];
        let calls = [("main", "oof_f_1"), ("oof_f_1", "oof_f_2"), ("oof_f_2", "oof_f_2"), ("oof_f_2", "leaf")];
        let measured = Measured { functions: ["oof_f_2".to_string()].into(), callers: ["oof_f_1".to_string()].into() };
        let known = Symbols { measured: vec![measured], ..Symbols::default() };
        let stack = analyze(&call_graph(&nodes, &calls), &known);
        assert_eq!(stack.entries[0].bytes, Some(16 + 40));
        assert!(stack.entries[0].checked && !stack.proven());
        assert_eq!(stack.budgets, vec![Some([48, 40 + 100])]);
        assert!(definitions(&stack, &known).contains("const size_t oof_stack_need_0[2] = {48, 140};"));
        let unchecked = analyze(&call_graph(&nodes, &[("main", "oof_f_3"), ("oof_f_3", "oof_f_2")]), &known);
        assert_eq!(unchecked.entries[0].unbounded.as_deref(), Some("oof_f_2 recurses as deep as its input, but no check precedes this call"));
    }

    #[test]
    fn calls_through_pointers_reach_the_known_targets_only() {
        let nodes = [("main", 16), ("oof_f_1", 48), ("oof_f_2", 400), ("oofrt_x", 8)];
        let frames = call_graph(&nodes, &[("main", "oof_f_1"), ("oof_f_1", POINTER_CALL), ("main", "oofrt_x"), ("oofrt_x", POINTER_CALL)]);
        let mut known = Symbols::default();
        known.pointer_targets.insert("oof_f_2".to_string());
        let mut needs = StackNeeds::new(&frames, &known);
        assert_eq!(needs.of("oof_f_1"), Ok(48 + 400));
        assert_eq!(needs.of("oofrt_x"), Err(Unbounded::UnknownCall("oofrt_x".to_string())));
        assert_eq!(needs.of("absent"), Err(Unbounded::Missing("absent".to_string())));
    }

    #[test]
    fn foreign_functions_need_what_they_may_call_back() {
        let nodes = [("main", 16), ("oof_f_1", 48), ("oof_f_2", 400)];
        let frames = call_graph(&nodes, &[("main", "oof_f_1"), ("oof_f_1", "qsort"), ("oof_f_2", "memcmp")]);
        let mut known = Symbols::default();
        known.called_back.insert("oof_f_2".to_string());
        assert_eq!(StackNeeds::new(&frames, &known).of("main"), Ok(16 + 48 + EXTERNAL_FRAMES));
        known.calling_back.insert("qsort".to_string());
        assert_eq!(StackNeeds::new(&frames, &known).of("main"), Ok(16 + 48 + EXTERNAL_FRAMES + 400 + EXTERNAL_FRAMES));
    }

    #[test]
    fn a_pointer_that_may_hold_a_foreign_function_needs_the_allowance_and_what_it_calls_back() {
        let nodes = [("main", 16), ("oof_f_1", 48), ("oof_f_2", 400)];
        let frames = call_graph(&nodes, &[("main", "oof_f_1"), ("oof_f_1", POINTER_CALL)]);
        let mut known = Symbols::default();
        known.foreign_targets.insert("strlen".to_string());
        assert_eq!(StackNeeds::new(&frames, &known).of("main"), Ok(16 + 48 + EXTERNAL_FRAMES));
        known.foreign_targets.insert("qsort".to_string());
        known.calling_back.insert("qsort".to_string());
        known.called_back.insert("oof_f_2".to_string());
        assert_eq!(StackNeeds::new(&frames, &known).of("main"), Ok(16 + 48 + EXTERNAL_FRAMES + 400));
    }

    #[test]
    fn the_work_list_reaches_the_work_items() {
        let nodes = [("main", 16), ("p.c:oof_free_3", 32), ("rt.c:oofrt_work_run", 48), ("p.c:oof_free_3_item", 64), ("p.c:oof_free_3_step", 80)];
        let calls = [
            ("main", "p.c:oof_free_3"),
            ("p.c:oof_free_3", "p.c:oof_free_3_step"),
            ("p.c:oof_free_3", "rt.c:oofrt_work_run"),
            ("rt.c:oofrt_work_run", POINTER_CALL),
            ("p.c:oof_free_3_item", "p.c:oof_free_3_step"),
        ];
        let stack = analyze(&call_graph(&nodes, &calls), &Symbols::default());
        assert_eq!(stack.entries[0].bytes, Some(16 + 32 + 48 + 64 + 80));
        assert!(stack.proven());
    }

    #[test]
    fn a_context_runs_below_the_thread_function() {
        let nodes = [("main", 16), ("rt.c:oofrt_run_task", 24), ("p.c:oof_ctx_run_7", 32), ("oof_f_7", 100), ("p.c:oof_init_tls", 8), ("rt.c:setup", 40)];
        let calls = [("p.c:oof_ctx_run_7", "oof_f_7"), ("rt.c:oofrt_run_task", POINTER_CALL), ("rt.c:oofrt_run_task", "rt.c:setup")];
        let frames = call_graph(&nodes, &calls);
        let mut known = Symbols::default();
        let context = Context { entry: context_entry(DefId(7)), bound_symbol: context_symbol(DefId(7)), shown: "worker".into() };
        known.contexts.push(context);
        let stack = analyze(&frames, &known);
        assert_eq!(stack.entries[1], EntryStack { entry: "worker".into(), bytes: Some(24 + 32 + 100), checked: false, unbounded: None });
        let c = definitions(&stack, &known);
        assert!(c.contains("const size_t oof_stack_ctx_7 = 156;") && !c.contains("main"), "{c}");
        assert!(c.contains("const size_t oofrt_stack_reserve = OOFRT_STACK_DEFAULT_RESERVE;"), "no check: {c}");
    }

    #[test]
    fn a_context_whose_entry_the_c_compiler_did_not_report_has_no_bound() {
        let frames = call_graph(&[("main", 16), ("rt.c:oofrt_run_task", 24)], &[]);
        let mut known = Symbols::default();
        known.contexts.push(Context { entry: context_entry(DefId(7)), bound_symbol: context_symbol(DefId(7)), shown: "worker".into() });
        let stack = analyze(&frames, &known);
        assert_eq!(stack.entries[1].bytes, None);
        assert!(!definitions(&stack, &known).contains("oof_stack_ctx_7"));
    }

    #[test]
    fn interrupting_entry_points_add_up_once_per_priority() {
        assert_eq!(nested(1000, &[200, 0, 350]), 1550);
        assert_eq!(nested(1000, &[]), 1000);
    }
}
