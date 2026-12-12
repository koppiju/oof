//! The sites of a body that a capability forbids (D170): what the function does *itself* that may wait, panic or
//! allocate. Calls of functions with bodies are not sites; [`super`] follows them. Everything is read from the
//! final bodies, after hybrid borrow checking erased what it proved, so a check that the analysis removed or a
//! `lock` block that it erased or lowered to an atomic access is no site.

use std::cell::{OnceCell, RefCell};

use super::super::operation_text;
use crate::datastructures::capabilities::Capability::{self, NoAlloc, NoPanic, NoWait};
use crate::datastructures::instrumentation::{Classified, InstrTable, Verdict};
use crate::datastructures::ir::ast::{BinOp, UnOp};
use crate::datastructures::ir::hir::{Coercion, ExprKind, Intrinsic};
use crate::datastructures::ir::mir::{
    Body, Callee, InstrId, Place, RtKind, RtOpKind, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::span::Span;
use crate::datastructures::stack::StackPlan;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::hbc::preconditions::Advice;
use crate::passes::hbc::preconditions::arithmetic::Arithmetic;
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
    /// for an integer operation or a slice that may panic: its check and its position in the body, for
    /// [`Sites::advice`] and the notes of the language server (`report::checked_operations`)
    pub checked: Option<CheckedOperation>,
}

/// An operation that panics when its check fails: the statement `statement` of the block `block`.
#[derive(Debug, Clone, Copy)]
pub(crate) struct CheckedOperation {
    pub check: OperationCheck,
    pub block: usize,
    pub statement: usize,
}

/// What the check of an integer operation or a slice excludes. These checks are no instrumentation sites, so the
/// instrumentation report does not list them: hybrid borrow checking turns the operations it proves into unchecked
/// ones (`hbc::ranges`, `hbc::conditions`, `hbc::bounds`).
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
    /// whether destroying a value of a type may use the runtime's work list (cache of [`Sites::uses_work_list`])
    work_list: RefCell<FxHashMap<TyId, bool>>,
    /// the bodies of the program, for the search of missing preconditions (D242)
    bodies: &'a FxHashMap<DefId, Body>,
    /// the search, created when the first advice is asked for
    arithmetic: OnceCell<Arithmetic<'a, 'a>>,
}

impl<'a> Sites<'a> {
    pub fn new(
        rel: &'a TypeRel<'a>,
        table: &'a InstrTable,
        stack: &StackPlan,
        bodies: &'a FxHashMap<DefId, Body>,
    ) -> Sites<'a> {
        Sites {
            rel,
            entries: table.entries.iter().map(|e| (e.info.id, e)).collect(),
            stack_checks: stack.checks.iter().map(|c| c.func).collect(),
            work_list: RefCell::new(FxHashMap::default()),
            bodies,
            arithmetic: OnceCell::new(),
        }
    }

    /// For an integer operation that may panic, the precondition after which it cannot, with why it may panic
    /// without it (D242).
    pub fn advice(&self, body: &Body, site: &Site) -> Option<Advice> {
        let op = site.checked?;
        self.arithmetic.get_or_init(|| Arithmetic::new(self.rel, self.bodies)).missing(body, op.block, op.statement)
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
        let mut add = |cap, span, what: String| out.borrow_mut().push(Site { cap, span, what, checked: None });
        if self.stack_checks.contains(&body.owner) {
            let what = "checks the stack when it is entered: it is part of a recursion whose depth is not proven bounded";
            add(NoPanic, body.span, what.into());
        }
        for (b, bb) in body.blocks.iter().enumerate() {
            for (i, st) in bb.statements.iter().enumerate() {
                let span = st.origin.span;
                match &st.kind {
                    StatementKind::Assign(dest, rv) => match self.operation_check(body, dest, rv) {
                        Some(check) => out.borrow_mut().push(checked_site(check, b, i, operation_span(body, span, rv))),
                        None if matches!(rv, Rvalue::New(_)) => {
                            alloc(&mut add, span, "allocates a heap object (`new`)".into())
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
                        alloc(&mut add, span, what);
                    }
                }
            }
            let span = bb.terminator.origin.span;
            match &bb.terminator.kind {
                TerminatorKind::Call { callee: Callee::Intrinsic { kind: Intrinsic::Push, site: None }, .. }
                    if let Some(&(kind, ty)) = implicit.get(&span) =>
                {
                    if reported.insert(span) {
                        alloc(&mut add, span, self.implicit_allocation_text(kind, ty));
                    }
                }
                // a push onto an array with room neither allocates nor panics; its checks remain sites
                TerminatorKind::Call { callee: callee @ Callee::Intrinsic { kind: Intrinsic::Push, .. }, .. }
                    if reserved.contains(&b) =>
                {
                    callee.sites().into_iter().for_each(|id| self.check(id, span, &mut add))
                }
                TerminatorKind::Call { callee, .. } => self.call(body, callee, span, &mut add),
                TerminatorKind::Panic(msg) if msg != OUTSIDE_TARGET_SET => add(NoPanic, span, format!("panics: {msg}")),
                TerminatorKind::PanicError { .. } => {
                    add(NoPanic, span, "panics if the error is not handled (`!!`)".into())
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

    /// What the implicit allocation `kind` producing a value of type `ty` does, with how to avoid it.
    fn implicit_allocation_text(&self, kind: Coercion, ty: TyId) -> String {
        let name = self.rel.name(ty);
        match (kind, self.rel.kind(ty)) {
            (Coercion::ToGrowable, TyKind::Buffer(elem)) => format!(
                "the implicit conversion to a growable array `{name}` allocates a new buffer (a slice `[]{}` would \
                 take the value without a copy)",
                self.rel.name(*elem)
            ),
            _ => format!(
                "the list literal allocates a growable array with its elements for the implicit constructor of `{name}`"
            ),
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
    fn rt_op(&self, id: InstrId, op: &RtOpKind, span: Span, add: &mut dyn FnMut(Capability, Span, String)) {
        match op {
            RtOpKind::AcquireLocks { targets } if !targets.is_empty() => {
                add(NoWait, span, "acquires a lock that another thread may hold (a contended `lock` block)".into())
            }
            // erased with their frame lock when nothing contends (`hbc::concurrency::locks`)
            RtOpKind::InnerMark { .. } | RtOpKind::InnerLock { .. } => {
                let why = "acquires an inner lock that another thread may hold (a `lock` block inside `sync` storage)";
                add(NoWait, span, why.into())
            }
            RtOpKind::Expose { .. } => {
                alloc(add, span, "registers an exposed address: the runtime's registry may grow on the heap".into())
            }
            _ => self.check(id, span, add),
        }
    }

    /// The site of the instrumentation site `id` if it is a check (which panics when it fails), with the text and
    /// the first reason of its report entry.
    fn check(&self, id: InstrId, span: Span, add: &mut dyn FnMut(Capability, Span, String)) {
        if matches!(id.kind, RtKind::LinkCount | RtKind::ViewRegistration | RtKind::ParentUpdate | RtKind::LockAcquire) {
            return;
        }
        let Some(e) = self.entries.get(&id) else {
            return add(NoPanic, span, format!("the runtime check {id} may fail"));
        };
        let reason = match &e.verdict {
            Verdict::Residual(reasons) => reasons.first().map(|r| format!(" ({})", r.detail)).unwrap_or_default(),
            _ => String::new(),
        };
        let what = format!(
            "the runtime {} check {id} may fail: {}{reason}",
            e.info.category,
            operation_text(&e.info.description)
        );
        add(NoPanic, e.info.origin.span, what);
    }

    /// The sites of a call: intrinsics that wait or allocate, the checks they perform, context starts, foreign
    /// functions and calls through pointers without the capability.
    fn call(&self, body: &Body, callee: &Callee, span: Span, add: &mut dyn FnMut(Capability, Span, String)) {
        for id in callee.sites() {
            self.check(id, span, add);
        }
        match callee {
            Callee::Intrinsic { kind: Intrinsic::Join, .. } => {
                add(NoWait, span, "waits for a task to end (`Future::join`)".into())
            }
            Callee::Intrinsic { kind: Intrinsic::Cancel, .. } => {
                add(NoWait, span, "waits for a task to end (`Future::cancel`)".into())
            }
            Callee::Intrinsic { kind: Intrinsic::Push, .. } => {
                alloc(add, span, "may grow a growable array (`push`)".into())
            }
            // the fallible growth reports no memory left as its result: it allocates, but does not panic
            Callee::Intrinsic { kind: Intrinsic::Reserve, .. } => {
                add(NoAlloc, span, "may grow a growable array (`try_push`, `try_reserve`)".into())
            }
            // a text buffer that cannot grow drops the rest and makes `.to_str()` panic when it ends (`text_finish`),
            // and the console's write errors are ignored or kept for `finish_try_print`: writing never panics
            Callee::Intrinsic { kind: Intrinsic::Print | Intrinsic::Println, .. } => {
                add(NoWait, span, "writes formatted text, which may block on the console".into());
                add(NoAlloc, span, "writes formatted text, which may grow a text buffer".into());
            }
            Callee::Spawn(_) => {
                add(NoWait, span, "spawns a task: starting a thread is a system call that may block".into());
                alloc(add, span, "spawns a task, which allocates its record".into());
            }
            Callee::Fn(g) => {
                let Some(sig) = self.rel.tcx.typed.fns.get(g).filter(|s| s.is_extern) else { return };
                let name = item_path(self.rel.tcx.program, *g);
                for cap in Capability::ALL.into_iter().filter(|c| !sig.caps.caps.contains(*c)) {
                    add(cap, span, format!("calls `{name}`, a foreign function not declared `{cap}`"));
                }
            }
            Callee::Indirect(op) => {
                let ty = op.place().and_then(|p| self.rel.place_ty(&body.locals, p));
                let caps = match ty.map(|t| self.rel.kind(t)) {
                    Some(TyKind::Fn(f)) => f.caps,
                    _ => Default::default(),
                };
                let name = ty.map(|t| self.rel.name(t)).unwrap_or_else(|| "fn".into());
                for cap in Capability::ALL.into_iter().filter(|c| !caps.contains(*c)) {
                    add(cap, span, format!("calls through a pointer of type `{name}`, which does not promise `{cap}`"));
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
    Site { cap: NoPanic, span, what: check.what().into(), checked }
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
fn alloc(add: &mut dyn FnMut(Capability, Span, String), span: Span, what: String) {
    add(NoPanic, span, format!("{what}; an allocation panics when memory is exhausted"));
    add(NoAlloc, span, what);
}

