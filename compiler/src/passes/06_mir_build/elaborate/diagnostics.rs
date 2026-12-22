//! Diagnostics of the definite-initialization analysis: uses of uninitialized or moved places and second
//! assignments to immutable variables. At most one error is reported per variable.
//!
//! A use of a moved value names the moves that may reach the use (found by a backward search from the use that stops
//! at assignments of the place), so the report shows where the value was moved as well as where it is used.

use std::collections::HashSet;

use super::dataflow::{Analysis, Effect, State};
use crate::datastructures::ir::mir::{
    Body, Callee, Local, Operand, Place, Projection, RETURN_PLACE, RtOpKind, StatementKind, Terminator,
    TerminatorKind,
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
                for p in rv.operands().into_iter().filter_map(|o| o.place()).chain(rv.place()) {
                    self.read(s, p, span, at);
                }
                self.write(s, dest, span, at);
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
        for p in ops.into_iter().filter_map(|o| o.place()) {
            self.read(s, p, t.origin.span, at);
        }
    }

    fn read(&mut self, s: &State, place: &Place, span: Span, at: Location) {
        let Some((i, _)) = self.cx.paths.lookup(self.cx.tcx, &self.body.locals, place) else { return };
        if !self.cx.fully(i, s) {
            self.report(s, i, span, at);
        }
    }

    fn write(&mut self, s: &State, dest: &Place, span: Span, at: Location) {
        let cx = self.cx;
        let Some((i, exact)) = cx.paths.lookup(cx.tcx, &self.body.locals, dest) else { return };
        if !exact {
            // writing through a link / into an element reads the prefix
            if !cx.fully(i, s) {
                self.report(s, i, span, at);
            }
            return;
        }
        // owners dereferenced on the way must hold a value
        let mut a = cx.paths.paths[i].parent;
        let mut child_proj = cx.paths.paths[i].proj.last().cloned();
        while let Some(p) = a {
            if child_proj == Some(Projection::Deref) && s.maybe_uninit(p) {
                self.report(s, p, span, at);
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

    /// Reports a use at `at` (with source `span`) of the (not fully initialized) path `i`.
    fn report(&mut self, s: &State, i: usize, span: Span, at: Location) {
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
        let used = match moved {
            true => format!("`{name}` is used here after the move"),
            false => format!("`{var}` is used here"),
        };
        let msg = use_message(&name, partial, moved, possibly);
        let mut d = Diag::error(self.module, span, msg).local_label(span, used);
        if moved {
            for m in self.reaching_moves(i, at).into_iter().take(MAX_MOVE_LABELS) {
                let when = if m.lo >= span.lo { ", in an earlier iteration of the loop" } else { "" };
                d = d.local_label(m, format!("`{name}` is moved here{when}"));
            }
        }
        d = d.local_label(decl.span, format!("`{var}` declared here"));
        self.diags.push(if moved {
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

    /// The spans of the moves of path `i`, or of a path overlapping it, that may reach `at`: a backward search from
    /// `at` that stops at moves and at operations giving `i` a new value (or ending it).
    fn reaching_moves(&self, i: usize, at: Location) -> Vec<Span> {
        let mut found: Vec<Span> = Vec::new();
        let mut seen = vec![false; self.body.blocks.len()];
        let mut work = vec![at];
        while let Some((b, end)) = work.pop() {
            if let Some(m) = self.last_effect_before(i, b, end) {
                if let Some(span) = m
                    && !found.contains(&span)
                {
                    found.push(span);
                }
                continue;
            }
            for &p in &self.preds[b] {
                if !std::mem::replace(&mut seen[p], true) {
                    work.push((p, self.body.blocks[p].statements.len() + 1));
                }
            }
        }
        found.sort_by_key(|s| s.lo);
        found
    }

    /// The last operation before position `end` of block `b` that changes path `i`: `Some(Some(span))` for a move of
    /// (a part of) it, `Some(None)` for an assignment or destruction, `None` if there is none.
    fn last_effect_before(&self, i: usize, b: usize, end: usize) -> Option<Option<Span>> {
        let (cx, bb, locals) = (self.cx, &self.body.blocks[b], &self.body.locals);
        let paths = &cx.paths.paths;
        let covers = |q: usize| paths[q].subtree.contains(&i);
        let overlaps = |q: usize| covers(q) || paths[i].subtree.contains(&q);
        let first_stop = |effects: Vec<(usize, Effect)>, span: Span| {
            effects.into_iter().rev().find_map(|(q, e)| match e {
                Effect::Uninit { moved: true } if overlaps(q) => Some(Some(span)),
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
            if let Some(r) = first_stop(cx.call_effects(locals, callee, args), bb.terminator.origin.span) {
                return Some(r);
            }
        }
        bb.statements[..end.min(n)]
            .iter()
            .rev()
            .find_map(|st| first_stop(cx.statement_effects(locals, &st.kind), st.origin.span))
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
