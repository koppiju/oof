//! Diagnostics of the definite-initialization analysis: uses of uninitialized or moved places and second
//! assignments to immutable variables. At most one error is reported per variable.
//!
//! A use of a moved value names the moves that may reach the use (found by a backward search from the use that stops
//! at assignments of the place), so the report shows where the value was moved as well as where it is used. The
//! operands of one operation are checked in order, each after the moves of the ones before it: `[x, x]` moves `x`
//! twice.
//!
//! A use of a value that is refilled field by field after a move, before every field is assigned, is reported by
//! [`refill`].

mod refill;

use std::collections::HashSet;

use self::refill::Use;
use super::dataflow::{Analysis, Effect, State};
use crate::datastructures::ir::mir::{
    Body, Callee, Local, ObligationReason, Operand, Place, Projection, RETURN_PLACE, RtOpKind, StatementKind,
    Terminator, TerminatorKind,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::ModuleId;
use crate::passes::mir_build::predecessors;
use crate::utils::diag::Diag;

/// A program point: block `0` and position `1` in it (the statement index, or the number of statements for the
/// terminator).
type Location = (usize, usize);

/// At most this many moves are named for a use of a moved value.
const MAX_MOVE_LABELS: usize = 3;

pub(super) struct UseChecker<'c, 't, 'a> {
    cx: &'c Analysis<'t, 'a>,
    body: &'c Body,
    module: ModuleId,
    /// the predecessors of every block
    preds: Vec<Vec<usize>>,
    /// variables an error has been reported for
    reported: HashSet<Local>,
    pub diags: Vec<Diag>,
}

impl<'c, 't, 'a> UseChecker<'c, 't, 'a> {
    pub fn new(cx: &'c Analysis<'t, 'a>, body: &'c Body, module: ModuleId) -> UseChecker<'c, 't, 'a> {
        UseChecker { cx, body, module, preds: predecessors(body), reported: HashSet::new(), diags: Vec::new() }
    }

    /// Checks the places the statement at `at` reads and writes in state `s` (before the statement).
    pub fn statement(&mut self, s: &State, at: Location) {
        let st = &self.body.blocks[at.0].statements[at.1];
        let span = st.origin.span;
        match &st.kind {
            StatementKind::Assign(dest, rv) => {
                self.read_operands(s, rv.operands(), span, at);
                if let Some(p) = rv.place() {
                    self.read(s, p, span, at);
                }
                self.write(s, dest, span, at);
            }
            StatementKind::Drop(p) => {
                let how = if self.overwritten(p, at) { Use::Overwritten } else { Use::Destroyed };
                self.refill_use(s, p, span, at, how);
            }
            // the destruction at the end of a scope happens at its closing brace
            StatementKind::DestroyGroup { places, .. } => {
                for p in places {
                    self.refill_use(s, p, span.last_byte(), at, Use::Destroyed);
                }
            }
            StatementKind::Rt(op) => {
                if let RtOpKind::CheckBounds { index, len } = &op.kind {
                    for p in [index, len].into_iter().filter_map(|o| o.place()) {
                        self.read(s, p, span, at);
                    }
                }
                if let Some(result) = &op.test {
                    self.write(s, result, span, at);
                }
            }
            // the obligation of a field's condition reads the other fields of the struct value (D240): a field of
            // a partially initialized value is written only once the fields its conditions relate it to hold values
            StatementKind::CondObligation(o) if matches!(o.reason, ObligationReason::Field { .. }) => {
                // (they may be read while the struct is refilled field by field)
                for p in o.places() {
                    self.read_initialized(s, p, span, at);
                }
            }
            _ => {}
        }
    }

    /// Checks the operands the terminator of block `b` reads.
    pub fn terminator(&mut self, s: &State, b: usize) {
        let t: &Terminator = &self.body.blocks[b].terminator;
        let at = (b, self.body.blocks[b].statements.len());
        let mut ops: Vec<&Operand> = Vec::new();
        match &t.kind {
            TerminatorKind::If { cond, .. } => ops.push(cond),
            TerminatorKind::Switch { value, .. } => ops.push(value),
            TerminatorKind::PanicError { error, text, .. } => ops.extend(std::iter::once(error).chain(text)),
            TerminatorKind::Call { callee, args, .. } => {
                if let Callee::Indirect(o) = callee {
                    ops.push(o);
                }
                ops.extend(args.iter());
            }
            _ => {}
        }
        self.read_operands(s, ops, t.origin.span, at);
    }

    /// Checks the operands of one operation in order, in state `s` before it: an operand moves its value out before
    /// the next one is evaluated, so a later operand cannot use it again (`[x, x]`, `S(x, x)`, `f(x, x)`) — exactly
    /// like a value used after a move in an earlier statement.
    fn read_operands<'o>(&mut self, s: &State, ops: impl IntoIterator<Item = &'o Operand>, span: Span, at: Location) {
        // the state after the moves of the operands checked so far; `None` while none of them moved a path out
        let ops: Vec<&Operand> = ops.into_iter().collect();
        let mut moved_here: Option<State> = None;
        for (k, op) in ops.iter().enumerate() {
            let Some(place) = op.place() else { continue };
            self.refill_use(s, place, span, at, Use::Read);
            let Some((i, _)) = self.cx.paths.lookup(self.cx.tcx, &self.body.locals, place) else { continue };
            if !self.cx.fully(i, s) {
                self.report(s, i, span, at, false);
            } else if let Some(cur) = &moved_here
                && !self.cx.fully(i, cur)
            {
                self.report(cur, i, span, at, true);
            }
            // the state is only needed (and copied) for the operands after a move
            if let Operand::Move(_) = op
                && k + 1 < ops.len()
            {
                self.cx.apply_move(&self.body.locals, moved_here.get_or_insert_with(|| s.clone()), op);
            }
        }
    }

    /// Checks a read of `place`: it must be initialized, and no value it belongs to may be half refilled.
    fn read(&mut self, s: &State, place: &Place, span: Span, at: Location) {
        self.refill_use(s, place, span, at, Use::Read);
        self.read_initialized(s, place, span, at);
    }

    /// Checks that `place` is initialized where it is read.
    fn read_initialized(&mut self, s: &State, place: &Place, span: Span, at: Location) {
        let Some((i, _)) = self.cx.paths.lookup(self.cx.tcx, &self.body.locals, place) else { return };
        if !self.cx.fully(i, s) {
            self.report(s, i, span, at, false);
        }
    }

    fn write(&mut self, s: &State, dest: &Place, span: Span, at: Location) {
        let cx = self.cx;
        let Some((i, exact)) = cx.paths.lookup(cx.tcx, &self.body.locals, dest) else { return };
        if !exact {
            // writing through a link / into an element reads the prefix
            self.refill_use(s, &cx.paths.place(i), span, at, Use::Read);
            if !cx.fully(i, s) {
                self.report(s, i, span, at, false);
            }
            return;
        }
        // owners dereferenced on the way must hold a value
        let mut a = cx.paths.paths[i].parent;
        let mut child_proj = cx.paths.paths[i].proj.last().cloned();
        while let Some(p) = a {
            if child_proj == Some(Projection::Deref) && s.maybe_uninit(p) {
                self.report(s, p, span, at, false);
                return;
            }
            child_proj = cx.paths.paths[p].proj.last().cloned();
            a = cx.paths.paths[p].parent;
        }
        // second initialization of an immutable variable
        let path = &cx.paths.paths[i];
        if path.proj.is_empty() {
            let decl = &self.body.locals[path.local.0 as usize];
            if decl.name.is_some()
                && !decl.mutable
                && !cx.is_arg(path.local)
                && s.maybe_init(i)
                && self.reported.insert(path.local)
            {
                let name = decl.name.clone().unwrap_or_default();
                self.diags.push(
                    Diag::error(self.module, span, format!("cannot assign twice to immutable variable `{name}`"))
                        .local_label(decl.span, format!("`{name}` declared here"))
                        .note("a variable declared without `mut` gets its value once")
                        .hint("declare the variable `mut` to assign it more than once"),
                );
            }
        }
    }

    /// Reports a use at `at` (with source `span`) of the (not fully initialized) path `i`; `moved_here` if an earlier
    /// operand of the same operation moved it out (`s` is the state after that move).
    fn report(&mut self, s: &State, i: usize, span: Span, at: Location, moved_here: bool) {
        let cx = self.cx;
        let paths = &cx.paths.paths;
        // name the outermost uninitialized ancestor (`v` rather than `v.p` after `w := v`)
        let mut i = i;
        while let Some(p) = paths[i].parent {
            if !s.maybe_uninit(p) {
                break;
            }
            i = p;
        }
        let local = paths[i].local;
        let decl = &self.body.locals[local.0 as usize];
        if decl.name.is_none() || local == RETURN_PLACE || !self.reported.insert(local) {
            return;
        }
        let name = cx.tcx.place_desc(&self.body.locals, &cx.paths.place(i));
        let var = decl.name.as_deref().unwrap_or("?");
        // the state of the place and its ancestors
        let mut moved = cx.maybe_moved(i, s);
        let mut a = paths[i].parent;
        while let Some(p) = a {
            moved |= s.maybe_moved_own(p);
            a = paths[p].parent;
        }
        let partial = !s.maybe_uninit(i) && cx.maybe_moved(i, s);
        let possibly = cx.maybe_any(i, s);
        let (twice, moves) = match moved {
            true => self.move_labels(i, span, at, moved_here),
            false => (false, Vec::new()),
        };
        let used = match (moved, twice) {
            (true, true) => format!("`{name}` is moved here more than once"),
            (true, false) => format!("`{name}` is used here after the move"),
            (false, _) => format!("`{var}` is used here"),
        };
        let msg = use_message(&name, partial, moved, possibly);
        let mut d = Diag::error(self.module, span, msg).local_label(span, used);
        for m in moves.into_iter().take(MAX_MOVE_LABELS) {
            let when = if m.lo >= span.lo { ", in an earlier iteration of the loop" } else { "" };
            d = d.local_label(m, format!("`{name}` is moved here{when}"));
        }
        d = d.local_label(decl.span, format!("`{var}` declared here"));
        if moved {
            // of a partially moved value, the type of the part decides
            let part = paths[i].subtree.iter().find(|q| s.maybe_moved_own(**q)).filter(|_| partial);
            d = cx.tcx.explain_move(d, paths[*part.unwrap_or(&i)].ty);
        }
        self.diags.push(if moved && twice {
            d.note(format!(
                "every element, field and argument takes over the value it is given, so the first one leaves \
                 `{name}` without a value for the next"
            ))
            .hint(format!(
                "a value has one owner: give each further use a link `&{name}` or a copy `{name}.clone()` \
                 (if its type implements `Clone`), or a value of its own"
            ))
        } else if moved {
            d.note("a move transfers the value to its new owner and leaves the place without a value")
                .hint(format!(
                    "where a link suffices, pass `&{name}` instead of moving the value; otherwise assign `{name}` \
                     a new value before using it again"
                ))
        } else {
            d.note(format!("`{var}` gets no value{} before this use", if possibly { " on some paths" } else { "" }))
                .hint(format!(
                    "assign `{var}` a value on every path before using it, or initialize it where it is declared"
                ))
        });
    }

    /// Whether the moved path `i` used at `at` (with source `span`) was moved by the same expression (`moved_here`:
    /// by an earlier operand of the operation), and the spans of the other moves that may reach the use.
    fn move_labels(&self, i: usize, span: Span, at: Location, moved_here: bool) -> (bool, Vec<Span>) {
        let moves = self.reaching_moves(i, at);
        // a move by an earlier operation of the same expression has the span of the use but another location (`new
        // [x, x]` pushes the elements one by one); a move at the use's own location comes from an earlier iteration
        let twice = moved_here || moves.iter().any(|&(m, l)| m == span && l != at);
        let mut spans: Vec<Span> = Vec::new();
        for (m, _) in moves {
            if !(twice && m == span) && !spans.contains(&m) {
                spans.push(m);
            }
        }
        (twice, spans)
    }

    /// The spans and locations of the moves of path `i`, or of a path overlapping it, that may reach `at`: a backward
    /// search from `at` that stops at moves and at operations giving `i` a new value (or ending it).
    fn reaching_moves(&self, i: usize, at: Location) -> Vec<(Span, Location)> {
        let mut found: Vec<(Span, Location)> = Vec::new();
        let mut seen = vec![false; self.body.blocks.len()];
        let mut work = vec![at];
        while let Some((b, end)) = work.pop() {
            if let Some(m) = self.last_effect_before(i, b, end) {
                if let Some(m) = m
                    && !found.contains(&m)
                {
                    found.push(m);
                }
                continue;
            }
            for &p in &self.preds[b] {
                if !std::mem::replace(&mut seen[p], true) {
                    work.push((p, self.body.blocks[p].statements.len() + 1));
                }
            }
        }
        found.sort_by_key(|(s, _)| s.lo);
        found
    }

    /// The last operation before position `end` of block `b` that changes path `i`: `Some(Some((span, location)))`
    /// for a move of (a part of) it, `Some(None)` for an assignment or destruction, `None` if there is none.
    fn last_effect_before(&self, i: usize, b: usize, end: usize) -> Option<Option<(Span, Location)>> {
        let (cx, bb, locals) = (self.cx, &self.body.blocks[b], &self.body.locals);
        let paths = &cx.paths.paths;
        let covers = |q: usize| paths[q].subtree.contains(&i);
        let overlaps = |q: usize| covers(q) || paths[i].subtree.contains(&q);
        let first_stop = |effects: Vec<(usize, Effect)>, span: Span, k: usize| {
            effects.into_iter().rev().find_map(|(q, e)| match e {
                Effect::Uninit { moved: true } if overlaps(q) => Some(Some((span, (b, k)))),
                _ if covers(q) => Some(None),
                _ => None,
            })
        };
        let n = bb.statements.len();
        if end > n
            && let TerminatorKind::Call { callee, args, destination, .. } = &bb.terminator.kind
        {
            if cx.exact(locals, destination).is_some_and(covers) {
                return Some(None);
            }
            if let Some(r) = first_stop(cx.call_effects(locals, callee, args), bb.terminator.origin.span, n) {
                return Some(r);
            }
        }
        bb.statements[..end.min(n)]
            .iter()
            .enumerate()
            .rev()
            .find_map(|(k, st)| first_stop(cx.statement_effects(locals, &st.kind), st.origin.span, k))
    }
}

/// The message for a use of the place `name` that is partially moved, (maybe) moved, or (possibly) uninitialized.
fn use_message(name: &str, partial: bool, moved: bool, possibly: bool) -> String {
    if partial {
        format!("use of partially moved value `{name}`")
    } else if moved {
        format!("use of moved value `{name}`")
    } else if possibly {
        format!("use of possibly uninitialized variable `{name}`")
    } else {
        format!("use of uninitialized variable `{name}`")
    }
}
