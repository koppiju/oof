//! Values refilled field by field (D-2026-12-21f; book: `ownership/copy-move.md`, "Refilling a moved-out value"): after
//! a value has been moved out of a place, its fields may be assigned one by one, but the place counts as holding a
//! value again only once every field is assigned. A use of the place, of a part of it or of a value containing it
//! before that — a read, a link, a move, its destruction at the end of a scope — is an error that names the fields
//! still missing, the move and the assignments made so far.

use super::{Location, MAX_MOVE_LABELS, UseChecker};
use crate::datastructures::ir::mir::{Place, Projection, StatementKind, TerminatorKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::TyKind;
use super::super::dataflow::{Effect, State};
use crate::utils::diag::Diag;

/// How a place is used, for the label at the use.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Use {
    /// read, linked or moved: the place, its parts and the values containing it count
    Read,
    /// destroyed at the end of its scope: the place and its parts count
    Destroyed,
    /// destroyed because a whole new value is assigned: the place and its parts count
    Overwritten,
}

impl UseChecker<'_, '_, '_> {
    /// Whether the destruction of `place` at `at` makes room for a new value: a later statement of the block assigns
    /// the place.
    pub(super) fn overwritten(&self, place: &Place, at: Location) -> bool {
        let rest = &self.body.blocks[at.0].statements[at.1 + 1..];
        rest.iter().any(|st| matches!(&st.kind, StatementKind::Assign(dest, _) if dest == place))
    }

    /// Reports a use of `place` (at `at`, with source `span`) while it, a part of it or (for [`Use::Read`]) a value
    /// containing it is being refilled.
    pub(super) fn refill_use(&mut self, s: &State, place: &Place, span: Span, at: Location, how: Use) {
        let cx = self.cx;
        let Some((i, _)) = cx.paths.lookup(cx.tcx, &self.body.locals, place) else { return };
        let paths = &cx.paths.paths;
        // the outermost refilled value: among the enclosing values first, then among the parts
        let mut enclosing = Vec::new();
        let mut a = (how == Use::Read).then_some(i).and_then(|i| paths[i].parent);
        while let Some(p) = a {
            enclosing.push(p);
            a = paths[p].parent;
        }
        let refilled =
            enclosing.into_iter().rev().chain(paths[i].subtree.iter().copied()).find(|p| s.maybe_refilling(*p));
        if let Some(r) = refilled {
            self.report_refill(s, r, span, at, how);
        }
    }

    /// Reports the use of the refilled path `r`.
    fn report_refill(&mut self, s: &State, r: usize, span: Span, at: Location, how: Use) {
        let cx = self.cx;
        let local = cx.paths.paths[r].local;
        let decl = &self.body.locals[local.0 as usize];
        if decl.name.is_none() || !self.reported.insert(local) {
            return;
        }
        let name = cx.tcx.place_desc(&self.body.locals, &cx.paths.place(r));
        let missing: Vec<String> = self.missing_fields(r, s).into_iter().map(|f| format!("`{f}`")).collect();
        let (used, message) = match how {
            Use::Read => (format!("`{name}` is used here"), "used"),
            Use::Destroyed => (format!("`{name}` is destroyed here"), "used"),
            Use::Overwritten => (format!("`{name}` is overwritten here"), "overwritten"),
        };
        let mut d = Diag::error(
            self.module,
            span,
            format!("`{name}` is {message} before all of its fields are assigned again after the move"),
        )
        .local_label(span, used);
        for (m, _) in self.reaching_moves(r, at).into_iter().take(MAX_MOVE_LABELS) {
            d = d.local_label(m, format!("`{name}` is moved out here"));
        }
        let refills = self.refills_before(r, at);
        for (w, part) in refills.iter().take(MAX_MOVE_LABELS) {
            d = d.local_label(*w, format!("`{part}` is assigned here"));
        }
        let ty = cx.tcx.ty_str(cx.paths.paths[r].ty);
        let missing = missing.join(", ");
        let d = d.note(format!(
            "a moved-out value holds a value again only once every field is assigned, or the value as a whole; still \
             missing (on some path): {missing}"
        ));
        let d = match how {
            Use::Overwritten => {
                let assigned: Vec<String> = refills.iter().map(|(_, part)| format!("`{part}`")).collect();
                d.note(format!(
                    "the new value would replace a partly refilled `{name}`: the fields assigned since the move ({}) \
                     would be lost without being destroyed",
                    assigned.join(", ")
                ))
                .hint(format!(
                    "assign the whole value before writing its fields (remove the assignments above), or assign \
                     {missing} instead of the whole value"
                ))
            }
            Use::Read | Use::Destroyed => d.hint(format!(
                "assign `{name}` a whole new value (`{name} = {ty}(..)`) before assigning its fields, or assign \
                 {missing} too before this use"
            )),
        };
        self.diags.push(d);
    }

    /// The fields of the struct at path `p` that are not definitely assigned in `s`, as paths from `p` (`tail`,
    /// `pos.x` for a nested struct that is itself only partly assigned).
    fn missing_fields(&self, p: usize, s: &State) -> Vec<String> {
        let cx = self.cx;
        let TyKind::Struct { def, .. } = cx.tcx.kind(cx.paths.paths[p].ty) else { return Vec::new() };
        let Some(sig) = cx.tcx.typed.structs.get(def) else { return Vec::new() };
        let mut out = Vec::new();
        for (k, field) in sig.fields.iter().enumerate() {
            match cx.paths.child(p, &Projection::Field(k as u32)) {
                Some(c) if cx.fully(c, s) => {}
                Some(c) if cx.maybe_any(c, s) => {
                    let inner = self.missing_fields(c, s);
                    if inner.is_empty() {
                        out.push(field.name.clone());
                    }
                    out.extend(inner.into_iter().map(|f| format!("{}.{f}", field.name)));
                }
                _ => out.push(field.name.clone()),
            }
        }
        out
    }

    /// The assignments of parts of path `r` that may reach `at` since `r` was last moved out or assigned: a backward
    /// search from `at`, with the part each one assigns.
    fn refills_before(&self, r: usize, at: Location) -> Vec<(Span, String)> {
        let (cx, locals) = (self.cx, &self.body.locals);
        let paths = &cx.paths.paths;
        let below = |q: usize| q != r && paths[r].subtree.contains(&q);
        let covers = |q: usize| paths[q].subtree.contains(&r);
        let mut found: Vec<(Span, String)> = Vec::new();
        let mut note = |q: usize, span: Span| {
            let part = cx.tcx.place_desc(locals, &cx.paths.place(q));
            if !found.iter().any(|(s, _)| *s == span) {
                found.push((span, part));
            }
        };
        let mut seen = vec![false; self.body.blocks.len()];
        let mut work = vec![at];
        'blocks: while let Some((b, end)) = work.pop() {
            let bb = &self.body.blocks[b];
            let n = bb.statements.len();
            if end > n
                && let TerminatorKind::Call { destination, .. } = &bb.terminator.kind
                && let Some(q) = cx.exact(locals, destination)
            {
                if covers(q) {
                    continue;
                }
                if below(q) {
                    note(q, bb.terminator.origin.span);
                }
            }
            for st in bb.statements[..end.min(n)].iter().rev() {
                for (q, e) in cx.statement_effects(locals, &st.kind).into_iter().rev() {
                    match e {
                        _ if covers(q) => continue 'blocks,
                        Effect::Init if below(q) => note(q, st.origin.span),
                        _ => {}
                    }
                }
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
}
