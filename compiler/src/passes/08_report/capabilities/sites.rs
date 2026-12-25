//! The sites of a body that a capability forbids (D170): what the function does *itself* that may wait, panic or
//! allocate. Calls of functions with bodies are not sites; [`super`] follows them. Everything is read from the
//! final bodies, after hybrid borrow checking erased what it proved, so a check that the analysis removed or a
//! `lock` block that it erased or lowered to an atomic access is no site.

use std::cell::{Cell, OnceCell, RefCell};

use super::super::guard::tested_first;
use super::super::operation_text;
use super::super::wording::hints;
use crate::datastructures::capabilities::Capability::{self, NoAlloc, NoPanic, NoWait};
use crate::datastructures::instrumentation::{Classified, Remedy, Verdict};
use crate::datastructures::ir::ast::{BinOp, UnOp};
use crate::datastructures::ir::hir::{Coercion, ExprKind, Intrinsic};
use crate::datastructures::ir::mir::{
    Body, Callee, InstrId, Place, RtKind, RtOpKind, Rvalue, StatementKind, TerminatorKind, UNWRAPPED_NONE,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::hbc::preconditions::Advice;
use crate::passes::hbc::HbcOutput;
use crate::passes::hbc::preconditions::arithmetic::Arithmetic;
use crate::passes::hbc::ranges::OverflowProver;
use crate::passes::hbc::summaries::destroyed_places;
use crate::passes::hbc::targets::OUTSIDE_TARGET_SET;
use crate::passes::hbc::types::TypeRel;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};
use crate::utils::items::item_path;

/// Something a function does itself that the capability `cap` forbids, with what it is (a label text: "acquires a
/// lock that another thread may hold").
#[derive(Debug, Clone)]
pub(crate) struct Site {
    pub cap: Capability,
    pub span: Span,
    pub what: String,
    /// what kind of site it is, for the remedy the error suggests ([`super::remedies`])
    pub kind: SiteKind,
    /// for an integer operation or a slice that may panic: its check and its position in the body, for
    /// [`Sites::advice`] and the notes of the language server (`report::checked_operations`)
    pub checked: Option<CheckedOperation>,
    /// the statement or terminator of the body that is the site (`None` for the stack check at the function's entry
    /// and before calls), by which `oofc check-fn` finds the site where a run stopped
    pub at: Option<At>,
}

/// A position in a body: the statement `statement` of the block `block`, or its terminator (`statement: None`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) struct At {
    pub block: usize,
    pub statement: Option<usize>,
}

/// What a [`Site`] does, as far as the remedy depends on it: one kind per way to remove the site.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum SiteKind {
    /// the function checks the stack when it is entered (an unbounded recursion)
    StackCheck,
    /// an integer operation or a slice whose check remains
    Operation(OperationCheck),
    /// `new`
    New,
    /// a `push` that may grow its growable array
    Push,
    /// the fallible growth `try_push`, `try_reserve` (allocates, does not panic)
    FallibleGrowth,
    /// an implicit conversion to a growable array
    ToGrowable,
    /// a list literal passed to an implicit constructor
    ListLiteral,
    /// the destruction of a recursive structure, which may grow the runtime's work list
    RecursiveDestruction,
    /// the registration of an exposed address
    Expose,
    /// a contended `lock` block (also an inner lock of `sync` storage)
    Lock,
    /// a runtime check that the analysis kept (the instrumentation site `id`), with the first hint of its report entry
    /// (`wording::hints`), if any
    RuntimeCheck { id: InstrId, hint: Option<String> },
    /// a join or cancel of a task
    Join,
    /// formatted output (`io::print`, `io::println`)
    Print,
    /// a task start (`context` block)
    Spawn,
    /// a call of a foreign function that does not declare the capability, by its name
    Foreign(String),
    /// a call through a function pointer whose type does not promise the capability
    Indirect,
    /// `x?!` on an optional that may be `none`
    Unwrap,
    /// another unconditional panic (a failed `assume`)
    Panic,
    /// `f()!!`: a panic if the call fails
    UnhandledError,
    /// `oof e!!`: a panic with an error
    PanicWithError,
}

/// An operation that panics when its check fails: the statement `statement` of the block `block`.
#[derive(Debug, Clone, Copy)]
pub(crate) struct CheckedOperation {
    pub check: OperationCheck,
    pub block: usize,
    pub statement: usize,
}

/// What the check of an integer operation or a slice excludes. These checks are no instrumentation sites: hybrid borrow
/// checking turns the operations it proves into unchecked ones (`hbc::ranges`, `hbc::conditions`, `hbc::bounds`), and
/// the report lists the arithmetic ones that remain (`report::checked_operations`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum OperationCheck {
    /// `+`, `-`, `*`: a result outside the range of the type
    Overflow(BinOp),
    /// `/`, `%`: the divisor 0, and `MIN / -1` of a signed type
    Division(BinOp),
    /// `<<`, `>>`: an amount that is negative or not smaller than the width of the type
    ShiftAmount(BinOp),
    /// `-x` of a signed type: `-MIN`
    Negation,
    /// `a[lo..hi]`: bounds with `lo > hi` or `hi > a.len`
    SliceBounds,
}

impl OperationCheck {
    /// The site text: "an integer overflow is not excluded".
    fn what(self) -> &'static str {
        match self {
            OperationCheck::Overflow(_) => "an integer overflow is not excluded",
            OperationCheck::Division(_) => "a division by zero (or an overflow) is not excluded",
            OperationCheck::ShiftAmount(_) => "the shift amount may be out of range",
            OperationCheck::Negation => "an integer overflow is not excluded (negation)",
            OperationCheck::SliceBounds => "the bounds of the slice are not proven",
        }
    }
}

/// Finds the sites of bodies.
pub(crate) struct Sites<'a> {
    rel: &'a TypeRel<'a>,
    entries: FxHashMap<InstrId, &'a Classified>,
    /// the functions that check the stack when they are entered (heads of unbounded recursions)
    stack_checks: FxHashSet<DefId>,
    /// the calls that check the stack before they enter a recursion bounded by the input, by caller
    stack_needs: FxHashMap<DefId, Vec<Span>>,
    /// whether destroying a value of a type may use the runtime's work list (cache of [`Sites::uses_work_list`])
    work_list: RefCell<FxHashMap<TyId, bool>>,
    /// the bodies of the program, for the search of missing preconditions (D242)
    bodies: &'a FxHashMap<DefId, Body>,
    /// the range summaries of hybrid borrow checking, if it kept them (optimized mode), for the search
    overflow: Option<&'a OverflowProver>,
    /// the search, created when the first advice is asked for
    arithmetic: OnceCell<Arithmetic<'a, 'a>>,
}

/// What is known about an integer operation that may panic ([`Sites::advice`]).
pub(crate) struct SiteAdvice {
    /// why the operation may panic
    pub why: String,
    /// the changes after which it cannot, the one that suits the code best first; at least one
    pub remedies: Vec<Remedy>,
    /// the condition that proves the operation where it holds right before it, if it can be written
    pub condition: Option<String>,
}

impl SiteAdvice {
    /// The changes as one text: "write `..`: .. Or add the precondition ..".
    pub fn hint(&self) -> String {
        let hints: Vec<&str> = self.remedies.iter().map(|r| r.hint.as_str()).collect();
        hints.join(" Or ")
    }
}

impl<'a> Sites<'a> {
    /// The sites of the final `bodies`, as hybrid borrow checking (`hbc`) left them.
    pub fn new(rel: &'a TypeRel<'a>, hbc: &'a HbcOutput, bodies: &'a FxHashMap<DefId, Body>) -> Sites<'a> {
        Sites {
            rel,
            entries: hbc.table.entries.iter().map(|e| (e.info.id, e)).collect(),
            stack_checks: hbc.stack.checks.iter().map(|c| c.func).collect(),
            stack_needs: hbc.stack.need_checks().fold(FxHashMap::default(), |mut m, (_, c)| {
                m.entry(c.caller).or_insert_with(Vec::new).push(c.span);
                m
            }),
            work_list: RefCell::new(FxHashMap::default()),
            bodies,
            overflow: hbc.overflow.as_ref(),
            arithmetic: OnceCell::new(),
        }
    }

    /// For an integer operation that may panic, the changes after which it cannot, with why it may panic without them:
    /// the test in front of it where it is part of a condition, and the missing precondition (D242).
    pub fn advice(&self, body: &Body, site: &Site) -> Option<SiteAdvice> {
        let op = site.checked?;
        let prover = || self.overflow.cloned().unwrap_or_else(|| OverflowProver::new(self.rel, self.bodies));
        let search = self.arithmetic.get_or_init(|| Arithmetic::new(self.rel, prover()));
        let Advice { why, mut remedy, alternative, condition } = search.missing(body, op.block, op.statement)?;
        let module = self.rel.tcx.program.module(self.rel.tcx.def_module(body.owner));
        let test = condition.as_ref().and_then(|c| tested_first(module, site.span, c));
        if let (None, Some(alternative)) = (&test, alternative) {
            remedy.hint = format!("{} {alternative}", remedy.hint);
        }
        let remedies = test.into_iter().chain([remedy]).collect();
        Some(SiteAdvice { why, remedies, condition: condition.map(|c| c.holds) })
    }

    /// The integer operations and slices of `body` whose checks remain (the sites of [`Sites::of`] with
    /// [`Site::checked`]), in the order of its blocks.
    pub fn checked_operations(&self, body: &Body) -> Vec<Site> {
        let mut out = Vec::new();
        for (b, bb) in body.blocks.iter().enumerate() {
            for (i, st) in bb.statements.iter().enumerate() {
                if let StatementKind::Assign(dest, rv) = &st.kind
                    && let Some(check) = self.operation_check(body, dest, rv)
                {
                    out.push(checked_site(check, b, i, operation_span(body, st.origin.span, rv)));
                }
            }
        }
        out
    }

    /// The sites of `body`, in the order of its blocks.
    pub fn of(&self, body: &Body) -> Vec<Site> {
        let implicit = self.implicit_allocations(body.owner);
        let reserved = super::spare::reserved_pushes(self.rel, body);
        // an implicit allocation is one site, however many pushes fill its growable array
        let mut reported = FxHashSet::default();
        let out = RefCell::new(Vec::new());
        // (the position of the statement or terminator being visited, which every site it adds is at)
        let here = Cell::new(None);
        let mut add = |cap, span, kind, what: String| {
            out.borrow_mut().push(Site { cap, span, what, kind, checked: None, at: here.get() })
        };
        if self.stack_checks.contains(&body.owner) {
            let what = "checks the stack when it is entered: it is part of a recursion whose depth is not proven bounded";
            add(NoPanic, body.span, SiteKind::StackCheck, what.into());
        }
        for span in self.stack_needs.get(&body.owner).into_iter().flatten() {
            let what = "checks the stack before the call: it enters a recursion whose depth is bounded by the input";
            add(NoPanic, *span, SiteKind::StackCheck, what.into());
        }
        for (b, bb) in body.blocks.iter().enumerate() {
            for (i, st) in bb.statements.iter().enumerate() {
                let span = st.origin.span;
                here.set(Some(At { block: b, statement: Some(i) }));
                match &st.kind {
                    StatementKind::Assign(dest, rv) => match self.operation_check(body, dest, rv) {
                        Some(check) => out.borrow_mut().push(checked_site(check, b, i, operation_span(body, span, rv))),
                        None if matches!(rv, Rvalue::New(_)) => {
                            alloc(&mut add, span, SiteKind::New, "allocates a heap object (`new`)".into())
                        }
                        None => {}
                    },
                    StatementKind::Rt(op) if op.test.is_none() => self.rt_op(op.id, &op.kind, span, &mut add),
                    StatementKind::DestroyGroup { check: Some(id), .. } => self.check(*id, span, &mut add),
                    _ => {}
                }
                for p in destroyed_places(&st.kind).map(|(ps, _)| ps).unwrap_or_default() {
                    if let Some(t) = self.rel.place_ty(&body.locals, p).filter(|t| self.uses_work_list(*t)) {
                        let what = format!(
                            "destroys a `{}`, a recursive structure: its destruction may grow the runtime's work \
                             list on the heap",
                            self.rel.name(t)
                        );
                        alloc(&mut add, span, SiteKind::RecursiveDestruction, what);
                    }
                }
            }
            let span = bb.terminator.origin.span;
            here.set(Some(At { block: b, statement: None }));
            match &bb.terminator.kind {
                TerminatorKind::Call { callee: Callee::Intrinsic { kind: Intrinsic::Push, site: None }, .. }
                    if let Some(&(kind, ty)) = implicit.get(&span) =>
                {
                    if reported.insert(span) {
                        let (site, what) = self.implicit_allocation(kind, ty);
                        alloc(&mut add, span, site, what);
                    }
                }
                // a push onto an array with room neither allocates nor panics; its checks remain sites
                TerminatorKind::Call { callee: callee @ Callee::Intrinsic { kind: Intrinsic::Push, .. }, .. }
                    if reserved.contains(&b) =>
                {
                    callee.sites().into_iter().for_each(|id| self.check(id, span, &mut add))
                }
                TerminatorKind::Call { callee, .. } => self.call(body, callee, span, &mut add),
                TerminatorKind::Panic(msg) if msg != OUTSIDE_TARGET_SET => {
                    let kind = if msg == UNWRAPPED_NONE { SiteKind::Unwrap } else { SiteKind::Panic };
                    add(NoPanic, span, kind, format!("panics: {msg}"))
                }
                TerminatorKind::PanicError { call, .. } => {
                    let kind = if call.is_some() { SiteKind::UnhandledError } else { SiteKind::PanicWithError };
                    add(NoPanic, span, kind, "panics if the error is not handled (`!!`)".into())
                }
                _ => {}
            }
        }
        out.into_inner()
    }

    /// The allocations the program does not write in the body of `f`: the implicit conversions to growable arrays
    /// and the list literals passed to implicit constructors (`Coercion::ToGrowable`, `Coercion::ImplicitInit`), by
    /// their span, with the kind and the type they produce. The pushes that fill their new growable arrays have the
    /// same span; where both share a span (a string literal converted to the `[char]` of an implicit constructor),
    /// the conversion to the growable array is the allocation.
    fn implicit_allocations(&self, f: DefId) -> FxHashMap<Span, (Coercion, TyId)> {
        let typed = self.rel.tcx.typed;
        let Some(hir) = typed.bodies.get(&f).or_else(|| typed.statics.get(&f).map(|(_, b)| b)) else {
            return FxHashMap::default();
        };
        let mut out = FxHashMap::default();
        for e in &hir.exprs {
            match e.kind {
                ExprKind::Coerce { kind: Coercion::ToGrowable, .. } => {
                    out.insert(e.span, (Coercion::ToGrowable, e.ty));
                }
                ExprKind::Coerce { kind: Coercion::ImplicitInit, .. } => {
                    out.entry(e.span).or_insert((Coercion::ImplicitInit, e.ty));
                }
                _ => {}
            }
        }
        out
    }

    /// The site of the implicit allocation `kind` producing a value of type `ty`, with what it does and how to
    /// avoid it.
    fn implicit_allocation(&self, kind: Coercion, ty: TyId) -> (SiteKind, String) {
        let name = self.rel.name(ty);
        match (kind, self.rel.kind(ty)) {
            (Coercion::ToGrowable, TyKind::Buffer(elem)) => (SiteKind::ToGrowable, format!(
                "the implicit conversion to a growable array `{name}` allocates a new buffer (a slice `[]{}` would \
                 take the value without a copy)",
                self.rel.name(*elem)
            )),
            _ => (SiteKind::ListLiteral, format!(
                "the list literal allocates a growable array with its elements for the implicit constructor of `{name}`"
            )),
        }
    }

    /// The check of the assignment of `rv` to `dest` if it is a checked integer operation or slice.
    fn operation_check(&self, body: &Body, dest: &Place, rv: &Rvalue) -> Option<OperationCheck> {
        let int_dest = || self.rel.place_ty(&body.locals, dest).is_some_and(|t| self.rel.is_int(t));
        match rv {
            Rvalue::Binary(op, ..) if int_dest() => match op {
                BinOp::Add | BinOp::Sub | BinOp::Mul => Some(OperationCheck::Overflow(*op)),
                BinOp::Div | BinOp::Rem => Some(OperationCheck::Division(*op)),
                BinOp::Shl | BinOp::Shr => Some(OperationCheck::ShiftAmount(*op)),
                _ => None,
            },
            Rvalue::Unary(UnOp::Neg, _) if int_dest() && self.signed(body, dest) => Some(OperationCheck::Negation),
            Rvalue::SliceOf { checked: true, .. } => Some(OperationCheck::SliceBounds),
            _ => None,
        }
    }

    fn signed(&self, body: &Body, place: &Place) -> bool {
        let t = self.rel.place_ty(&body.locals, place);
        matches!(t.map(|t| self.rel.kind(t)), Some(TyKind::Int(i)) if i.is_signed())
    }

    /// The sites of a runtime operation that the analysis kept.
    fn rt_op(&self, id: InstrId, op: &RtOpKind, span: Span, add: &mut dyn FnMut(Capability, Span, SiteKind, String)) {
        match op {
            RtOpKind::AcquireLocks { targets } if !targets.is_empty() => {
                let what = "acquires a lock that another thread may hold (a contended `lock` block)";
                add(NoWait, span, SiteKind::Lock, what.into())
            }
            // erased with their frame lock when nothing contends (`hbc::concurrency::locks`)
            RtOpKind::InnerMark { .. } | RtOpKind::InnerLock { .. } => {
                let why = "acquires an inner lock that another thread may hold (a `lock` block inside `sync` storage)";
                add(NoWait, span, SiteKind::Lock, why.into())
            }
            RtOpKind::Expose { .. } => {
                let what = "registers an exposed address: the runtime's registry may grow on the heap";
                alloc(add, span, SiteKind::Expose, what.into())
            }
            _ => self.check(id, span, add),
        }
    }

    /// The site of the instrumentation site `id` if it is a check (which panics when it fails), with the text and
    /// the first reason of its report entry.
    fn check(&self, id: InstrId, span: Span, add: &mut dyn FnMut(Capability, Span, SiteKind, String)) {
        if matches!(id.kind, RtKind::LinkCount | RtKind::ViewRegistration | RtKind::ParentUpdate | RtKind::LockAcquire) {
            return;
        }
        let Some(e) = self.entries.get(&id) else {
            let kind = SiteKind::RuntimeCheck { id, hint: None };
            return add(NoPanic, span, kind, format!("the runtime check {id} may fail"));
        };
        let reasons = match &e.verdict {
            Verdict::Residual(reasons) => reasons.as_slice(),
            _ => &[],
        };
        let reason = reasons.first().map(|r| format!(" ({})", r.detail)).unwrap_or_default();
        let hint = hints(id.kind, &e.info.description, reasons, &[]).into_iter().next();
        let what = format!(
            "the runtime {} check {id} may fail: {}{reason}",
            e.info.category,
            operation_text(&e.info.description)
        );
        add(NoPanic, e.info.origin.span, SiteKind::RuntimeCheck { id, hint }, what);
    }

    /// The sites of a call: intrinsics that wait or allocate, the checks they perform, context starts, foreign
    /// functions and calls through pointers without the capability.
    fn call(&self, body: &Body, callee: &Callee, span: Span, add: &mut dyn FnMut(Capability, Span, SiteKind, String)) {
        for id in callee.sites() {
            self.check(id, span, add);
        }
        match callee {
            Callee::Intrinsic { kind: Intrinsic::Join, .. } => {
                add(NoWait, span, SiteKind::Join, "waits for a task to end (`Future::join`)".into())
            }
            Callee::Intrinsic { kind: Intrinsic::Cancel, .. } => {
                add(NoWait, span, SiteKind::Join, "waits for a task to end (`Future::cancel`)".into())
            }
            Callee::Intrinsic { kind: Intrinsic::Push, .. } => {
                alloc(add, span, SiteKind::Push, "may grow a growable array (`push`)".into())
            }
            // the fallible growth reports no memory left as its result: it allocates, but does not panic
            Callee::Intrinsic { kind: Intrinsic::Reserve, .. } => {
                let what = "may grow a growable array (`try_push`, `try_reserve`)";
                add(NoAlloc, span, SiteKind::FallibleGrowth, what.into())
            }
            // a text buffer that cannot grow drops the rest and makes `.to_str()` panic when it ends (`text_finish`),
            // and the console's write errors are ignored or kept for `finish_try_print`: writing never panics
            Callee::Intrinsic { kind: Intrinsic::Print | Intrinsic::Println, .. } => {
                add(NoWait, span, SiteKind::Print, "writes formatted text, which may block on the console".into());
                add(NoAlloc, span, SiteKind::Print, "writes formatted text, which may grow a text buffer".into());
            }
            Callee::Spawn(_) => {
                let what = "spawns a task: starting a thread is a system call that may block";
                add(NoWait, span, SiteKind::Spawn, what.into());
                alloc(add, span, SiteKind::Spawn, "spawns a task, which allocates its record".into());
            }
            Callee::Fn(g) => {
                let Some(sig) = self.rel.tcx.typed.fns.get(g).filter(|s| s.is_extern) else { return };
                let name = item_path(self.rel.tcx.program, *g);
                for cap in Capability::EFFECTS.into_iter().filter(|c| !sig.caps.caps.contains(*c)) {
                    let what = format!("calls `{name}`, a foreign function not declared `{cap}`");
                    add(cap, span, SiteKind::Foreign(name.clone()), what);
                }
            }
            Callee::Indirect(op) => {
                let ty = op.place().and_then(|p| self.rel.place_ty(&body.locals, p));
                let caps = match ty.map(|t| self.rel.kind(t)) {
                    Some(TyKind::Fn(f)) => f.caps,
                    _ => Default::default(),
                };
                let name = ty.map(|t| self.rel.name(t)).unwrap_or_else(|| "fn".into());
                for cap in Capability::EFFECTS.into_iter().filter(|c| !caps.contains(*c)) {
                    let what = format!("calls through a pointer of type `{name}`, which does not promise `{cap}`");
                    add(cap, span, SiteKind::Indirect, what);
                }
            }
            Callee::Intrinsic { .. } => {}
        }
    }

    /// Whether destroying a value of type `t` may push work items onto the runtime's work list beyond its inline
    /// part: `t` reaches a recursive type (one that can contain itself through owners and growable arrays), whose
    /// destruction runs in constant stack space by deferring parts to the work list (book: `hbc/destruction.md`).
    fn uses_work_list(&self, t: TyId) -> bool {
        if let Some(&r) = self.work_list.borrow().get(&t) {
            return r;
        }
        let tcx = self.rel.tcx;
        let reaches = |from: TyId, to: TyId| {
            let mut seen = FxHashSet::default();
            let mut pending = tcx.children(from, true);
            while let Some(u) = pending.pop() {
                if u == to {
                    return true;
                }
                if seen.insert(u) {
                    pending.extend(tcx.children(u, true));
                }
            }
            false
        };
        let mut seen = FxHashSet::default();
        let mut pending = vec![t];
        let mut found = false;
        while let Some(u) = pending.pop() {
            if !seen.insert(u) {
                continue;
            }
            if reaches(u, u) {
                found = true;
                break;
            }
            pending.extend(tcx.children(u, true));
        }
        self.work_list.borrow_mut().insert(t, found);
        found
    }
}

/// The site of the statement `statement` of the block `block`, an operation whose check `check` remains.
fn checked_site(check: OperationCheck, block: usize, statement: usize, span: Span) -> Site {
    let checked = Some(CheckedOperation { check, block, statement });
    let at = Some(At { block, statement: Some(statement) });
    Site { cap: NoPanic, span, what: check.what().into(), kind: SiteKind::Operation(check), checked, at }
}

/// Where the operation `rv` of an assignment statement at `span` is: the operation itself for an arithmetic one
/// (`s + x` of `s = s + x`, [`Body::operation_spans`]), else the statement.
fn operation_span(body: &Body, span: Span, rv: &Rvalue) -> Span {
    match rv {
        Rvalue::Binary(..) | Rvalue::Unary(..) => body.operation_spans.get(&span).copied().unwrap_or(span),
        _ => span,
    }
}

/// An allocation site: it allocates, and panics when memory is exhausted.
fn alloc(add: &mut dyn FnMut(Capability, Span, SiteKind, String), span: Span, kind: SiteKind, what: String) {
    add(NoPanic, span, kind.clone(), format!("{what}; an allocation panics when memory is exhausted"));
    add(NoAlloc, span, kind, what);
}

