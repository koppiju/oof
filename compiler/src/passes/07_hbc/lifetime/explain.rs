//! The source locations that explain a refuted lifetime or relocation check: where the link in the holder was
//! created, where the holder is used after the check, and where it ends.
//!
//! The must analysis proves that the holder links into the target on every path to the check, so the last
//! assignments of the holder on the paths to the check are its link creations (directly, or as copies of another
//! holder). After the check, the first uses of the holder and its end (the end of its scope, or an assignment
//! replacing the whole link, unless it ends right at its last use) show how long the link lives.

use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Body, Callee, InstrId, Local, Operand, Place, Projection, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::span::Span;
use crate::passes::mir_build::{predecessors, successors};

/// A program point: block `0` and position `1` in it (the statement index, or the number of statements for the
/// terminator).
type Location = (usize, usize);

/// The operation whose links are explained: a check, or the call that ends a block (D236 through calls).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Site {
    Check(InstrId),
    Call(usize),
}

impl From<InstrId> for Site {
    fn from(id: InstrId) -> Site {
        Site::Check(id)
    }
}

/// At most this many uses of the holder are named.
const MAX_USES: usize = 2;

/// Where a link that makes a check fail comes from and how long it lives.
pub(super) struct LinkSites {
    /// the assignments of the link to the holder that reach the check
    pub created: Vec<Span>,
    /// the first uses of the holder after the check
    pub used: Vec<Span>,
    /// where the holder ends (or is overwritten) after the check
    pub ends: Option<Span>,
}

/// The link sites of `holder` for the operation `site` of `body` (empty if the check is not found).
pub(super) fn link_sites(body: &Body, site: Site, holder: Local) -> LinkSites {
    let mut sites = LinkSites { created: Vec::new(), used: Vec::new(), ends: None };
    if let Some(at) = locate(body, site) {
        sites.created = last_assignments(body, at, &|kind| assigns(kind, holder));
        after(body, holder, at, &mut sites);
        // the end of an enclosing scope is shown at its closing brace
        let check_span = span_at(body, at);
        sites.ends = sites.ends.map(|e| if e.contains(check_span) { e.last_byte() } else { e });
    }
    sites
}

/// The source span of the operation at `at`.
fn span_at(body: &Body, (b, k): Location) -> Span {
    let bb = &body.blocks[b];
    bb.statements.get(k).map_or(bb.terminator.origin.span, |st| st.origin.span)
}

/// Adds the use at `span` unless enough uses are known or it overlaps one of them.
fn add_use(used: &mut Vec<Span>, span: Span) {
    if used.len() < MAX_USES && !used.iter().any(|u| u.contains(span) || span.contains(*u)) {
        used.push(span);
    }
}

/// The location of the operation `site` in `body`.
fn locate(body: &Body, site: Site) -> Option<Location> {
    match site {
        Site::Check(id) => location_of(body, id),
        Site::Call(b) => body.blocks.get(b).map(|bb| (b, bb.statements.len())),
    }
}

/// The location of the check `id` in `body`.
fn location_of(body: &Body, id: InstrId) -> Option<Location> {
    body.blocks.iter().enumerate().find_map(|(b, bb)| {
        let in_statement = bb.statements.iter().position(|st| match &st.kind {
            StatementKind::DestroyGroup { check, .. } => *check == Some(id),
            StatementKind::Rt(op) => op.id == id,
            _ => false,
        });
        // the check of an intrinsic, or of a context start
        let in_terminator =
            matches!(&bb.terminator.kind, TerminatorKind::Call { callee, .. } if callee.sites().contains(&id));
        in_statement.map(|k| (b, k)).or(in_terminator.then_some((b, bb.statements.len())))
    })
}

/// Whether the statement assigns the whole local `l`.
fn assigns(kind: &StatementKind, l: Local) -> bool {
    matches!(kind, StatementKind::Assign(dest, _) if dest.whole_local() == Some(l))
}

/// Where the link the check `check` of `body` fails on was stored into the place `stored` (D158): the last
/// assignments of the place on the paths to the check.
pub(super) fn stores(body: &Body, check: InstrId, stored: &Place) -> Vec<Span> {
    let assigns_place = |kind: &StatementKind| matches!(kind, StatementKind::Assign(dest, _) if dest == stored);
    location_of(body, check).map_or_else(Vec::new, |at| last_assignments(body, at, &assigns_place))
}

/// The spans of the last statements on the paths to `at` for which `assigns` holds (a backward search).
fn last_assignments(body: &Body, at: Location, assigns: &dyn Fn(&StatementKind) -> bool) -> Vec<Span> {
    let preds = predecessors(body);
    let mut found: Vec<Span> = Vec::new();
    let mut seen = vec![false; body.blocks.len()];
    let mut work = vec![at];
    while let Some((b, end)) = work.pop() {
        let stmts = &body.blocks[b].statements;
        if let Some(st) = stmts[..end.min(stmts.len())].iter().rev().find(|st| assigns(&st.kind)) {
            if !found.contains(&st.origin.span) {
                found.push(st.origin.span);
            }
            continue;
        }
        for &p in &preds[b] {
            if !std::mem::replace(&mut seen[p], true) {
                work.push((p, body.blocks[p].statements.len()));
            }
        }
    }
    found.sort_by_key(|s| s.lo);
    found
}

/// Whether `place` reads or writes through the local `l` (or is `l`).
fn mentions(place: &Place, l: Local) -> bool {
    place.global.is_none() && place.local == l
}

/// Whether the statement uses the holder `h` (reads it, or writes through it).
fn statement_uses(kind: &StatementKind, h: Local) -> bool {
    match kind {
        StatementKind::Assign(dest, rv) => {
            let read = rv.operands().into_iter().filter_map(Operand::place).chain(rv.place()).any(|p| mentions(p, h));
            read || (mentions(dest, h) && !dest.projection.is_empty()) || link_of(rv, h)
        }
        _ => false,
    }
}

/// Whether `rv` links to a place reached through `h`.
fn link_of(rv: &Rvalue, h: Local) -> bool {
    rv.linked_place().is_some_and(|p| mentions(p, h))
}

/// Whether the terminator reads the holder `h`.
fn terminator_uses(kind: &TerminatorKind, h: Local) -> bool {
    let ops: Vec<&Operand> = match kind {
        TerminatorKind::Call { args, .. } => args.iter().collect(),
        TerminatorKind::If { cond, .. } => vec![cond],
        TerminatorKind::Switch { value, .. } => vec![value],
        _ => vec![],
    };
    ops.into_iter().filter_map(Operand::place).any(|p| mentions(p, h))
}

/// Whether the statement ends the holder `h`: its storage, its destruction, or a new value for it.
fn ends(kind: &StatementKind, h: Local) -> bool {
    match kind {
        StatementKind::StorageDead(l) => *l == h,
        StatementKind::DestroyGroup { places, .. } => places.iter().any(|p| p.whole_local() == Some(h)),
        _ => assigns(kind, h),
    }
}

/// Fills in the first uses of `holder` after `at` and where it ends (a forward search).
fn after(body: &Body, holder: Local, at: Location, sites: &mut LinkSites) {
    let mut seen = vec![false; body.blocks.len()];
    let mut work = vec![(at.0, at.1 + 1)];
    while let Some((b, start)) = work.pop() {
        let bb = &body.blocks[b];
        let mut ended = false;
        let mut just_used = false;
        for st in bb.statements.iter().skip(start) {
            if ends(&st.kind, holder) {
                // a link that ends right at its last use (D124) is shown by that use
                if !just_used {
                    sites.ends = sites.ends.or(Some(st.origin.span));
                }
                ended = true;
                break;
            }
            just_used = statement_uses(&st.kind, holder);
            if just_used {
                add_use(&mut sites.used, st.origin.span);
            }
        }
        if ended {
            continue;
        }
        if start <= bb.statements.len() && terminator_uses(&bb.terminator.kind, holder) {
            add_use(&mut sites.used, bb.terminator.origin.span);
        }
        for s in successors(&bb.terminator.kind) {
            if !std::mem::replace(&mut seen[s.0 as usize], true) {
                work.push((s.0 as usize, 0));
            }
        }
    }
    sites.used.sort_by_key(|s| s.lo);
}

/// Whether every path from the operation `site` of `body` uses the holder `holder` before it ends (D236): before its
/// storage ends, it is destroyed or a new value replaces it, and before the function returns or stops. A path
/// that comes back to a block it already passed without a use is a loop that only exits through the paths that are
/// followed from there, so it does not count against the holder (a greatest fixpoint: the uses ahead of every path
/// that leaves the loop decide). `false` if the check is not found.
pub(super) fn used_on_every_path(body: &Body, site: Site, holder: Local) -> bool {
    let Some((b, k)) = locate(body, site) else { return false };
    let mut seen = vec![false; body.blocks.len()];
    let mut work = vec![(b, k + 1)];
    while let Some((b, start)) = work.pop() {
        let bb = &body.blocks[b];
        let mut used = false;
        for st in bb.statements.iter().skip(start) {
            if statement_uses(&st.kind, holder) {
                used = true;
                break;
            }
            if ends(&st.kind, holder) {
                return false;
            }
        }
        if used || (start <= bb.statements.len() && terminator_uses(&bb.terminator.kind, holder)) {
            continue;
        }
        let succs = successors(&bb.terminator.kind);
        if succs.len() == 0 {
            return false;
        }
        for s in succs {
            if !std::mem::replace(&mut seen[s.0 as usize], true) {
                work.push((s.0 as usize, 0));
            }
        }
    }
    true
}

/// The place whose value the temporary `l` holds: the source of its only assignment, a move out of a place of a
/// named variable (`_t = move (*curr).next` for the old value of an overwritten `curr.next`).
pub(crate) fn moved_from_place(body: &Body, l: Local) -> Option<Place> {
    let mut sources = body.blocks.iter().flat_map(|bb| &bb.statements).filter_map(|st| match &st.kind {
        StatementKind::Assign(dest, rv) if dest.whole_local() == Some(l) => Some(rv),
        _ => None,
    });
    match (sources.next(), sources.next()) {
        (Some(Rvalue::Use(Operand::Move(q))), None) if q.global.is_some() || body.local(q.local).name.is_some() => {
            Some(q.clone())
        }
        _ => None,
    }
}

/// Where the value of local `l` was moved out of a part of another value: the place and the span of the move, found
/// by following the moves of whole locals `l` was assigned exactly once from (`_8 = move _9`, `_9 = move
/// ((*this).head as some)` for the binding `head` of `if some(head) = this.head`).
pub(crate) fn moved_out_of(body: &Body, l: Local) -> Option<(Place, Span)> {
    let mut cur = l;
    // every step goes to a different local, so the chain is at most as long as the number of locals
    for _ in 0..body.locals.len() {
        let mut assignments = body.blocks.iter().flat_map(|bb| &bb.statements).filter(|st| assigns(&st.kind, cur));
        let (Some(st), None) = (assignments.next(), assignments.next()) else { return None };
        let StatementKind::Assign(_, Rvalue::Use(Operand::Move(q))) = &st.kind else { return None };
        match q.whole_local() {
            Some(next) => cur = next,
            None => return Some((q.clone(), st.origin.span)),
        }
    }
    None
}

/// The structure the value of local `l` was removed from (D187): following the moves of whole locals `l` was
/// assigned exactly once from, also out of the payload of an optional local (`if some(v) = victim`), the part of
/// another value it was moved out of (a field, an element, storage behind a link or an owner; `(*link)` for
/// `victim := *link`), or the growable array a `pop` returned it from. `None` if the value comes from anything else
/// (a call, a new object, a global, several assignments).
pub(crate) fn removed_from(body: &Body, l: Local) -> Option<Place> {
    let mut cur = l;
    // every step goes to a different local, so the chain is at most as long as the number of locals
    for _ in 0..body.locals.len() {
        let mut moves = body.blocks.iter().flat_map(|bb| &bb.statements).filter(|st| assigns(&st.kind, cur));
        let mut pops = body.blocks.iter().filter_map(|bb| match &bb.terminator.kind {
            TerminatorKind::Call { callee: Callee::Intrinsic { kind: Intrinsic::Pop, .. }, args, destination, .. }
                if destination.whole_local() == Some(cur) =>
            {
                args.first().and_then(Operand::place)
            }
            _ => None,
        });
        match (moves.next(), moves.next(), pops.next(), pops.next()) {
            (Some(st), None, None, None) => {
                let StatementKind::Assign(_, Rvalue::Use(Operand::Move(q))) = &st.kind else { return None };
                let mut q = q.clone();
                while q.projection.last() == Some(&Projection::Payload) {
                    q.projection.pop();
                }
                if q.global.is_some() {
                    return None;
                }
                match q.whole_local() {
                    Some(next) => cur = next,
                    None => return Some(q),
                }
            }
            (None, None, Some(array), None) => return Some(array.clone()),
            _ => return None,
        }
    }
    None
}

/// The user variable whose value local `l` holds: `l` itself if it is named, or, for a temporary assigned exactly
/// once by moving a whole local out (`discard x`, an overwrite of `x`), the variable that local's value came from.
pub(crate) fn moved_from_variable(body: &Body, l: Local) -> Option<Local> {
    let mut cur = l;
    // every step goes to a different local, so the chain is at most as long as the number of locals
    for _ in 0..body.locals.len() {
        if body.local(cur).written_name().is_some() {
            return Some(cur);
        }
        let mut sources = body.blocks.iter().flat_map(|bb| &bb.statements).filter_map(|st| match &st.kind {
            StatementKind::Assign(dest, rv) if dest.whole_local() == Some(cur) => Some(rv),
            _ => None,
        });
        match (sources.next(), sources.next()) {
            (Some(Rvalue::Use(Operand::Move(q))), None) => cur = q.whole_local()?,
            _ => return None,
        }
    }
    None
}
