//! The warning `cancel_without_check` (`docs/compiler-reference/src/warnings.md`): a `cancel` of a task that can
//! never observe the cancellation. Cancellation is cooperative: `Future::cancel` sets the task's flag and waits for
//! it like a join, and the task stops early only where it tests `thread::cancelled()` or joins (or cancels) a task
//! of its own, which passes the cancellation on. A task that does neither runs to its end, so the `cancel` is in
//! effect a `join`.
//!
//! A `cancel` is reported when every future it may cancel comes from a context start in the same body ([`Origins`]) and
//! nothing that runs on the thread of the task ([`task_code`]) can observe the cancellation ([`Observers`]). Whatever
//! the analysis does not see counts as observing, so that the warning has no false positives: a future that comes from
//! a parameter, a call or storage the body links, a call through a function pointer (the check runs before
//! devirtualization), and a function without a body (`extern`).

use std::collections::BTreeSet;

use super::super::call_summaries::known_calls;
use super::super::futures::holds_futures;
use super::super::sorted_defs;
use super::super::task_code::task_code;
use super::super::types::TypeRel;
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    BasicBlock, Body, Callee, Local, Operand, Place, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::passes::resolver::Program;
use crate::passes::type_checker::{Lint, allowed_at};
use crate::utils::diag::Diag;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};
use crate::utils::items::def_module;

/// The warnings about the `cancel`s in the program's own modules whose tasks never observe the cancellation.
pub(crate) fn check(rel: &TypeRel, program: &Program, bodies: &FxHashMap<DefId, Body>) -> Vec<Diag> {
    let mut observers = Observers::new(bodies, rel);
    let mut out: Vec<Diag> = Vec::new();
    for def in sorted_defs(bodies) {
        let module = def_module(program, def);
        let body = &bodies[&def];
        if program.module(module).is_library() || !body.blocks.iter().any(|bb| cancelled_holder(bb).is_some()) {
            continue;
        }
        let origins = Origins::of(rel, body);
        for (cancel, holder) in body.blocks.iter().filter_map(|bb| cancelled_holder(bb).map(|h| (bb, h))) {
            let span = cancel.terminator.origin.span;
            let Some(starts) = origins.starts(holder) else { continue };
            if starts.iter().flat_map(|(f, _)| task_code(rel, *f)).any(|f| observers.observes(f))
                || allowed_at(program, module, span, Lint::CancelWithoutCheck)
                || out.iter().any(|d| d.module == module && d.span == span)
            {
                continue;
            }
            out.push(warning(module, span, &starts));
        }
    }
    out
}

/// The local holding the future that the block's terminator cancels, if it is `Future::cancel`.
fn cancelled_holder(bb: &BasicBlock) -> Option<Local> {
    match &bb.terminator.kind {
        TerminatorKind::Call { callee: Callee::Intrinsic { kind: Intrinsic::Cancel, .. }, args, .. } => {
            args.first().and_then(Operand::place).filter(|p| p.global.is_none()).map(|p| p.local)
        }
        _ => None,
    }
}

/// The warning at the `cancel` at `span`, whose tasks are started at `starts`.
fn warning(module: ModuleId, span: Span, starts: &[(DefId, Span)]) -> Diag {
    let mut d = Diag::warning(module, span, "this `cancel` waits for the task to finish, like a `join`");
    for (_, start) in starts {
        d = d.local_label(*start, "this task never checks `thread::cancelled()`");
    }
    d.note(
        "cancellation is cooperative: `cancel` asks the task to stop and waits for it, and the task stops early only \
         where it checks `thread::cancelled()` or joins a task that may check it",
    )
    .note(
        "a task is never stopped from outside, since it could be stopped in the middle of a `lock` block: the lock \
         would stay held, an update such as `c += 1` could be half done and destructors would not run, which would \
         break the guarantees against data races, deadlocks and memory errors",
    )
    .hint(
        "check `thread::cancelled()` in the task's loop, e.g. `if thread::cancelled() { break }`, or call `join` if \
         waiting for the task to finish is intended",
    )
    .note(Lint::CancelWithoutCheck.allow_note())
}

/// Where a future in a local may come from.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Origin {
    /// the context start that ends the block
    Start(usize),
    /// somewhere the analysis does not follow
    Unknown,
}

/// The origins of the futures in the future holders of a body (locals whose type holds futures and nothing that
/// could hold links, `futures::holds_futures`): flow-insensitive, every value stored into a holder anywhere in the
/// body is assumed to reach every use of it. Futures stored into a holder through a link are unknown (a linked
/// holder is unknown), as are those of parameters and of calls other than context starts and intrinsics.
struct Origins<'b> {
    body: &'b Body,
    origins: Vec<BTreeSet<Origin>>,
}

impl<'b> Origins<'b> {
    fn of(rel: &TypeRel, body: &'b Body) -> Origins<'b> {
        let holder: Vec<bool> =
            body.locals.iter().map(|l| holds_futures(rel, l.ty) && !rel.carries_links(l.ty)).collect();
        let mut flow =
            Flow { rel, body, holder: &holder, origins: vec![BTreeSet::new(); holder.len()], edges: Vec::new() };
        flow.collect();
        flow.solve();
        Origins { body, origins: flow.origins }
    }

    /// The functions started by the context starts whose futures `holder` may hold, with the spans of the starts;
    /// `None` if it may hold a future of unknown origin (or none at all).
    fn starts(&self, holder: Local) -> Option<Vec<(DefId, Span)>> {
        let origins = self.origins.get(holder.0 as usize)?;
        let mut out = Vec::new();
        for origin in origins {
            let Origin::Start(b) = *origin else { return None };
            let t = &self.body.blocks[b].terminator;
            if let TerminatorKind::Call { callee: Callee::Spawn(s), .. } = &t.kind {
                out.push((s.func, t.origin.span));
            }
        }
        (!out.is_empty()).then_some(out)
    }
}

/// The constraints of [`Origins`] and their least solution.
struct Flow<'a> {
    rel: &'a TypeRel<'a>,
    body: &'a Body,
    holder: &'a [bool],
    origins: Vec<BTreeSet<Origin>>,
    /// the futures in holder `0` may move into holder `1`
    edges: Vec<(Local, Local)>,
}

impl Flow<'_> {
    fn collect(&mut self) {
        for l in 1..=self.body.arg_count {
            self.add(Local(l as u32), Origin::Unknown);
        }
        for (b, bb) in self.body.blocks.iter().enumerate() {
            for st in &bb.statements {
                if let StatementKind::Assign(dest, rv) = &st.kind {
                    self.assign(dest, rv);
                }
            }
            if let TerminatorKind::Call { callee, args, destination, .. } = &bb.terminator.kind {
                self.call(b, callee, args, destination);
            }
        }
    }

    /// `dest = rv`: a link to a holder makes it unknown, the futures among the operands move into `dest`.
    fn assign(&mut self, dest: &Place, rv: &Rvalue) {
        if let Rvalue::Link { place, .. } | Rvalue::SliceOf { place, .. } | Rvalue::RawAddr { place, .. } = rv {
            self.add_place(place, Origin::Unknown);
        }
        for o in rv.operands() {
            self.flow(o, dest);
        }
    }

    /// A call: a context start stores a new future into the destination. Another intrinsic may move the futures
    /// of its arguments into the destination and into its first argument (`push`, `pop`); if none of its arguments
    /// holds futures, or it is a join (the value of the task), the destination's are unknown, as are those any
    /// other call returns.
    fn call(&mut self, block: usize, callee: &Callee, args: &[Operand], destination: &Place) {
        match callee {
            Callee::Spawn(_) => self.add_place(destination, Origin::Start(block)),
            Callee::Intrinsic { kind: Intrinsic::Join | Intrinsic::Cancel, .. }
            | Callee::Fn(_)
            | Callee::Indirect(_) => self.add_place(destination, Origin::Unknown),
            Callee::Intrinsic { .. } => {
                let mut any = false;
                for a in args {
                    any |= self.flow(a, destination);
                }
                if !any {
                    self.add_place(destination, Origin::Unknown);
                }
                if let Some(receiver) = args.first().and_then(Operand::place) {
                    for a in &args[1..] {
                        self.flow(a, receiver);
                    }
                }
            }
        }
    }

    /// The operand `o` may be stored into `dest`: its futures move along, those of storage that is no holder are
    /// unknown. Returns whether `o` may hold futures (and `dest` is a holder).
    fn flow(&mut self, o: &Operand, dest: &Place) -> bool {
        let (Some(to), Some(p)) = (self.holder_of(dest), o.place()) else { return false };
        match self.holder_of(p) {
            Some(from) => self.edges.push((from, to)),
            None if self.rel.place_ty(&self.body.locals, p).is_none_or(|t| holds_futures(self.rel, t)) => {
                self.add(to, Origin::Unknown);
            }
            None => return false,
        }
        true
    }

    /// The holder that `p` lies in.
    fn holder_of(&self, p: &Place) -> Option<Local> {
        (p.global.is_none() && self.holder[p.local.0 as usize]).then_some(p.local)
    }

    fn add_place(&mut self, p: &Place, origin: Origin) {
        if let Some(l) = self.holder_of(p) {
            self.add(l, origin);
        }
    }

    fn add(&mut self, l: Local, origin: Origin) {
        self.origins[l.0 as usize].insert(origin);
    }

    /// Moves the origins along the edges until nothing changes.
    fn solve(&mut self) {
        let mut changed = true;
        while changed {
            changed = false;
            for (from, to) in &self.edges {
                let new: Vec<Origin> =
                    self.origins[from.0 as usize].difference(&self.origins[to.0 as usize]).copied().collect();
                changed |= !new.is_empty();
                self.origins[to.0 as usize].extend(new);
            }
        }
    }
}

/// Which functions may observe a cancellation, themselves or through the functions they call by name (and the
/// destructors they run): by `thread::cancelled()`, by joining or cancelling a task, or by code the analysis does
/// not see (a call through a function pointer, a function without a body). Context starts are not followed: a
/// task started inside does not see the cancellation unless it is joined, which observes.
struct Observers<'a> {
    bodies: &'a FxHashMap<DefId, Body>,
    rel: &'a TypeRel<'a>,
    /// functions known not to observe: everything they reach was searched without finding an observing site
    clean: FxHashSet<DefId>,
    observing: FxHashSet<DefId>,
}

impl<'a> Observers<'a> {
    fn new(bodies: &'a FxHashMap<DefId, Body>, rel: &'a TypeRel<'a>) -> Observers<'a> {
        Observers { bodies, rel, clean: FxHashSet::default(), observing: FxHashSet::default() }
    }

    /// Whether `f` may observe a cancellation: a search of the functions it reaches, cached per root.
    fn observes(&mut self, f: DefId) -> bool {
        if self.clean.contains(&f) {
            return false;
        }
        if self.observing.contains(&f) {
            return true;
        }
        let mut seen = FxHashSet::default();
        let mut work = vec![f];
        while let Some(g) = work.pop() {
            if self.clean.contains(&g) || !seen.insert(g) {
                continue;
            }
            let Some(body) = self.bodies.get(&g) else { return self.mark_observing(f) };
            if observes_itself(body) {
                return self.mark_observing(f);
            }
            work.extend(known_calls(self.rel, body).into_iter().map(|(_, h)| h));
        }
        self.clean.extend(seen);
        false
    }

    fn mark_observing(&mut self, f: DefId) -> bool {
        self.observing.insert(f);
        true
    }
}

/// Whether the body observes a cancellation itself, or calls code the search does not follow.
fn observes_itself(body: &Body) -> bool {
    body.blocks.iter().any(|bb| match &bb.terminator.kind {
        TerminatorKind::Call { callee, .. } => matches!(
            callee,
            Callee::Intrinsic { kind: Intrinsic::Cancelled | Intrinsic::Join | Intrinsic::Cancel, .. }
                | Callee::Indirect(_)
        ),
        _ => false,
    })
}
