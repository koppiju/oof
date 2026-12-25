//! Lending a holder's binding (D193, book: `hbc/links-views.md`, "Lending the binding").
//!
//! The binding of a held view (the in-place binding of a match arm, the binding of a `lock` block on ordinary
//! storage) is how the holder uses the storage its view protects: accesses through it are not checked. A link
//! derived from the binding that stays in the same storage root — `&top`, `&top.field`, copies of such links, and
//! the parameters such links are passed to — is *lent* by the holder: an access through it is made on the holder's
//! behalf, like one through the binding, and does not conflict with the views of `lock` blocks and match arms.
//!
//! **Lent links.** A local holds a lent link if every assignment to it is a link to a place reached from a lent link
//! (or a lender) by a single dereference of it and no further crossing into another root, or a copy of a lent link,
//! and its address is never taken (nothing changes it behind the assignments). A link lent by a binding counts only
//! where the binding's own registration is open, so it never stands for a view that has ended: a later arm on the same
//! place registers a view of its own, which this link does not belong to. Nor does it stand for the view of an
//! earlier round of a loop: a local that only this binding lends to has no value at the start of a round (the
//! initialization analysis rejects its use).
//!
//! **Lent parameters.** Only functions whose callers are all known take part (no address taken, no context start,
//! no destructor) and that are called at all. A link parameter that is never assigned and whose address is never
//! taken is
//!
//! - *always lent* if every call passes a link that is lent there: a link lent by a binding whose view is held,
//!   or by an always-lent parameter of the caller (a greatest fixpoint over the call graph, so that recursive
//!   functions passing the parameter on keep it lent). Its accesses are judged statically as lent ([`Lent::Yes`]);
//! - *sometimes lent* otherwise, if some call passes a link that may be lent (a least fixpoint). It takes a hidden
//!   *lending flag* ([`Body::lending_flags`]): each call passes `true`, `false` or its own flag of the parameter it
//!   passes on ([`TerminatorKind::Call`]'s `lent`), and the accesses through the parameter check the views of
//!   `lock` blocks and match arms only if the flag is not set ([`Lent::IfLent`]). Statically they are judged as not
//!   lent: the verdict must hold for both values of the flag.
//!
//! **Lent accesses.** An access check is lent if its place is reached from a lent link by a single dereference of
//! it, without crossing into another root: it concerns the root the lender's view is held on.
//!
//! *Soundness.* Let `V` be the lender's view on the root `R`, held while the access runs (a flag is set only by a call
//! that passes a link lent at that point, by induction over the calls). Every other `lock`/arm view that is held on
//! `R` at the same time is compatible with `V`: one registered while `V` is held fails its own registration if it
//! conflicts with `V`, and `V`'s registration failed if one held before conflicts with it. Registrations that may
//! concern the same root observe each other and are never erased. If `V` is exclusive, no other lock view is held on
//! `R`; if `V` is shared, its binding — and every link lent by it — is immutable, so the access is a read, which
//! conflicts with no shared view. Hence no lock view on `R` conflicts with a lent access, and only the thread half of
//! the view state (the views of contexts, the locks of shared-mutable storage) remains to check. Accesses through
//! other paths to `R` stay checked against all views.

use std::collections::{BTreeMap, BTreeSet};

use crate::datastructures::ir::mir::{
    Body, Callee, InstrId, Lent, Local, Operand, Place, RtOpKind, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyKind;
use crate::passes::hbc::dataflow::{forward, same_on_all_edges};
use crate::passes::hbc::lifetime::Location;
use crate::passes::hbc::sorted_defs;
use crate::passes::hbc::summaries::destroyed_places;
use crate::passes::hbc::targets::address_taken;
use crate::passes::hbc::types::{Crossing, TypeRel};
use crate::passes::mir_build::{OpenView, step_views};
use crate::utils::fx_hash::{FxHashMap, FxHashSet};

/// What lends the link in a local: the holder of the view registered by an `enter_view`, or the caller that passed
/// the parameter the link comes from.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Lender {
    View(InstrId),
    Param(Local),
}

/// What the assignments seen so far store into a local.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Stored {
    /// no assignment seen yet (or only copies of locals without one)
    Unset,
    Lent(Lender),
    Other,
}

impl Stored {
    fn join(self, o: Stored) -> Stored {
        match (self, o) {
            (Stored::Unset, x) | (x, Stored::Unset) => x,
            (Stored::Lent(a), Stored::Lent(b)) if a == b => Stored::Lent(a),
            _ => Stored::Other,
        }
    }
}

/// The local a link stays in the root of: `l` for a place `*l` or `(*l).f..` (one crossing, through the link in `l`
/// itself), else `None`.
fn same_root_link(rel: &TypeRel, body: &Body, p: &Place) -> Option<Local> {
    if p.global.is_some() {
        return None;
    }
    match rel.crossings(&body.locals, p).as_slice() {
        [(0, Crossing::Link(_))] => Some(p.local),
        _ => None,
    }
}

/// The lent parameters of one function.
#[derive(Debug, Clone, Default)]
struct Params {
    /// every call passes a lent link
    always: BTreeSet<Local>,
    /// some calls pass a link that may be lent: the parameter takes a lending flag
    flagged: BTreeSet<Local>,
}

/// The lending analysis of one body.
struct BodyLending<'b> {
    body: &'b Body,
    /// the registrations of the lexical views that are held at the points the analysis asks about (only they can
    /// be the views of lenders, [`Body::lenders`]); points that are never reached are missing, and there are none
    /// if the body has no lenders
    held: FxHashMap<Location, BTreeSet<InstrId>>,
    /// the assignments to whole locals: copies or links that stay in the root of the local they come from, or
    /// something else (`None`)
    derived: Vec<(Local, Option<Local>)>,
    /// the locals whose address is taken
    addressed: FxHashSet<Local>,
}

impl<'b> BodyLending<'b> {
    fn new(rel: &'b TypeRel<'b>, body: &'b Body) -> BodyLending<'b> {
        let held = if body.lenders.is_empty() { FxHashMap::default() } else { held_registrations(body) };
        let mut derived = Vec::new();
        for bb in &body.blocks {
            for st in &bb.statements {
                if let StatementKind::Assign(dest, rv) = &st.kind
                    && let Some(d) = dest.whole_local()
                {
                    let from = match rv {
                        Rvalue::Link { place, .. } => same_root_link(rel, body, place),
                        Rvalue::Use(Operand::Copy(p) | Operand::Move(p)) => p.whole_local(),
                        _ => None,
                    };
                    derived.push((d, from));
                }
            }
            if let TerminatorKind::Call { destination, .. } = &bb.terminator.kind
                && let Some(d) = destination.whole_local()
            {
                derived.push((d, None));
            }
        }
        BodyLending { body, held, derived, addressed: body.addressed_locals() }
    }

    /// The parameters of link type that are never assigned and whose address is never taken.
    fn param_candidates(&self, rel: &TypeRel) -> BTreeSet<Local> {
        let assigned: FxHashSet<Local> = self.derived.iter().map(|(d, _)| *d).collect();
        self.body
            .args()
            .filter(|p| !assigned.contains(p) && !self.addressed.contains(p))
            .filter(|p| matches!(rel.kind(self.body.local(*p).ty), TyKind::Link { .. }))
            .collect()
    }

    /// The lender of every local that holds a lent link, given the lent parameters `params` (always or sometimes).
    fn lent_locals(&self, params: &BTreeSet<Local>) -> FxHashMap<Local, Lender> {
        // what the locals whose content no assignment decides hold: bindings, parameters and addressed locals
        let fixed: Vec<Option<Stored>> = (0..self.body.locals.len() as u32)
            .map(Local)
            .map(|l| {
                if let Some(id) = self.body.lenders.get(&l) {
                    return Some(Stored::Lent(Lender::View(*id)));
                }
                if l.0 > 0 && l.0 as usize <= self.body.arg_count {
                    return Some(if params.contains(&l) { Stored::Lent(Lender::Param(l)) } else { Stored::Other });
                }
                self.addressed.contains(&l).then_some(Stored::Other)
            })
            .collect();
        let mut state: Vec<Stored> = fixed.iter().map(|f| f.unwrap_or(Stored::Unset)).collect();
        loop {
            let mut changed = false;
            for (d, from) in &self.derived {
                let d = d.0 as usize;
                if fixed[d].is_some() {
                    continue;
                }
                let next = state[d].join(from.map_or(Stored::Other, |x| state[x.0 as usize]));
                if next != state[d] {
                    state[d] = next;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        let decided = state.into_iter().enumerate().filter(|(l, _)| fixed[*l].is_none());
        let lent = decided.filter_map(|(l, s)| if let Stored::Lent(x) = s { Some((Local(l as u32), x)) } else { None });
        let mut out: FxHashMap<Local, Lender> = lent.collect();
        out.extend(self.body.lenders.iter().map(|(l, id)| (*l, Lender::View(*id))));
        out.extend(params.iter().map(|p| (*p, Lender::Param(*p))));
        out
    }

    /// Whether the link in `l` is lent at `at`, given the lent locals and the always-lent parameters `always`: by a
    /// binding whose view is held there (a point that is never reached lends anything), by an always-lent
    /// parameter, or if the caller lent the parameter.
    fn lent_at(&self, lent: &FxHashMap<Local, Lender>, always: &BTreeSet<Local>, l: Local, at: Location) -> Lent {
        match lent.get(&l) {
            None => Lent::No,
            Some(Lender::Param(p)) if always.contains(p) => Lent::Yes,
            Some(Lender::Param(p)) => Lent::IfLent(*p),
            Some(Lender::View(id)) => {
                let held = self.held.get(&at).is_none_or(|held| held.contains(id));
                if held { Lent::Yes } else { Lent::No }
            }
        }
    }

    /// The calls of the body to functions in `params`, with the lending of each argument that may be passed to a
    /// lent parameter: `(block, callee, parameter, lending)`.
    fn calls(&self, own: &Params, params: &FxHashMap<DefId, Params>) -> Vec<(usize, DefId, Local, Lent)> {
        let mine: BTreeSet<Local> = own.always.union(&own.flagged).copied().collect();
        let lent = self.lent_locals(&mine);
        let mut out = Vec::new();
        for (b, bb) in self.body.blocks.iter().enumerate() {
            let TerminatorKind::Call { callee: Callee::Fn(f), args, .. } = &bb.terminator.kind else { continue };
            let Some(candidates) = params.get(f) else { continue };
            for p in candidates.always.union(&candidates.flagged) {
                let arg = args.get(p.0 as usize - 1).and_then(|o| o.place()).and_then(|a| a.whole_local());
                let how = arg.map_or(Lent::No, |x| self.lent_at(&lent, &own.always, x, (b, bb.statements.len())));
                out.push((b, *f, *p, how));
            }
        }
        out
    }
}

/// The views held at the start of each block (`None`: never reached). Views follow the scopes of the source, so all
/// paths to a block arrive with the same views (one that is open on some paths only would not count).
fn views_at_blocks(body: &Body) -> Vec<Option<Vec<OpenView>>> {
    forward(
        body,
        Vec::new(),
        &|acc, new| {
            let before = acc.len();
            acc.retain(|v| new.contains(v));
            acc.len() != before
        },
        &|b, open| {
            let mut open = open.clone();
            body.blocks[b].statements.iter().for_each(|st| step_views(st, &mut open));
            same_on_all_edges(body, b, Some(open))
        },
    )
}

/// The registrations of `lock` blocks and arms that are open at every access check and call of the body (unreached
/// points are missing).
fn held_registrations(body: &Body) -> FxHashMap<Location, BTreeSet<InstrId>> {
    let ids = |open: &[OpenView]| open.iter().map(|v| v.id).collect();
    let mut held = FxHashMap::default();
    for (b, open) in views_at_blocks(body).into_iter().enumerate() {
        let (Some(mut open), bb) = (open, &body.blocks[b]) else { continue };
        for (k, st) in bb.statements.iter().enumerate() {
            if matches!(&st.kind, StatementKind::Rt(op) if matches!(op.kind, RtOpKind::CheckAccess { .. })) {
                held.insert((b, k), ids(&open));
            }
            step_views(st, &mut open);
        }
        if matches!(bb.terminator.kind, TerminatorKind::Call { .. }) {
            held.insert((b, bb.statements.len()), ids(&open));
        }
    }
    held
}

/// The functions whose parameters cannot be lent: they may be called through pointers (their address is taken),
/// run as contexts or run as destructors — callers the analysis does not see, or that do not pass lending flags —,
/// or they are never called.
fn unlendable(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> FxHashSet<DefId> {
    let mut out: FxHashSet<DefId> = rel.called_indirectly(bodies).into_iter().collect();
    out.extend(address_taken(bodies));
    let mut called = FxHashSet::default();
    for body in bodies.values() {
        for bb in &body.blocks {
            for st in &bb.statements {
                for p in destroyed_places(&st.kind).map(|(ps, _)| ps).unwrap_or_default() {
                    match rel.place_ty(&body.locals, p) {
                        Some(t) => out.extend(rel.destructors(t)),
                        None => out.extend(bodies.keys().copied()),
                    }
                }
            }
            match &bb.terminator.kind {
                TerminatorKind::Call { callee: Callee::Fn(f), .. } => {
                    called.insert(*f);
                }
                TerminatorKind::Call { callee: Callee::Spawn(s), .. } => {
                    out.insert(s.func);
                }
                _ => {}
            }
        }
    }
    out.extend(bodies.keys().filter(|d| !called.contains(d)).copied());
    out
}

/// The lent parameters of every function (see the module documentation); the functions in `unlendable` have none.
fn lent_params(
    rel: &TypeRel,
    analyses: &BTreeMap<DefId, BodyLending>,
    unlendable: &FxHashSet<DefId>,
) -> FxHashMap<DefId, Params> {
    let candidates: FxHashMap<DefId, BTreeSet<Local>> = analyses
        .iter()
        .map(|(d, a)| (*d, if unlendable.contains(d) { BTreeSet::new() } else { a.param_candidates(rel) }))
        .collect();
    // always lent: the greatest fixpoint, starting from every candidate
    let mut params: FxHashMap<DefId, Params> =
        candidates.iter().map(|(d, c)| (*d, Params { always: c.clone(), flagged: BTreeSet::new() })).collect();
    loop {
        let mut dropped = Vec::new();
        for (d, a) in analyses {
            for (_, f, p, how) in a.calls(&params[d], &params) {
                if how != Lent::Yes && params[&f].always.contains(&p) {
                    dropped.push((f, p));
                }
            }
        }
        if dropped.is_empty() {
            break;
        }
        for (f, p) in dropped {
            params.get_mut(&f).expect("callee").always.remove(&p);
        }
    }
    // sometimes lent: the least fixpoint, from the calls that pass a link that may be lent
    let mut flags: FxHashMap<DefId, BTreeSet<Local>> = FxHashMap::default();
    let probe: FxHashMap<DefId, Params> = params
        .iter()
        .map(|(d, p)| (*d, Params { always: p.always.clone(), flagged: &candidates[d] - &p.always }))
        .collect();
    loop {
        let mut changed = false;
        for (d, a) in analyses {
            let own = Params { always: params[d].always.clone(), flagged: flags.get(d).cloned().unwrap_or_default() };
            for (_, f, p, how) in a.calls(&own, &probe) {
                if how != Lent::No && !params[&f].always.contains(&p) {
                    changed |= flags.entry(f).or_default().insert(p);
                }
            }
        }
        if !changed {
            break;
        }
    }
    for (d, p) in &mut params {
        p.flagged = flags.remove(d).unwrap_or_default();
    }
    params
}

/// Marks the access checks of all bodies that are made through lent links, gives the sometimes-lent parameters
/// their lending flags and passes the flags at the calls (see the module documentation).
pub(crate) fn mark_lent_accesses(rel: &TypeRel, bodies: &mut FxHashMap<DefId, Body>) {
    let (params, checks, calls) = {
        let analyses: BTreeMap<DefId, BodyLending> =
            sorted_defs(bodies).into_iter().map(|d| (d, BodyLending::new(rel, &bodies[&d]))).collect();
        let params = lent_params(rel, &analyses, &unlendable(rel, bodies));
        // the calls pass flags for the flagged parameters only
        let flagged: FxHashMap<DefId, Params> =
            params.iter().map(|(f, p)| (*f, Params { always: BTreeSet::new(), flagged: p.flagged.clone() })).collect();
        let mut checks: Vec<(DefId, Location, Lent)> = Vec::new();
        let mut calls: Vec<(DefId, usize, DefId, Local, Lent)> = Vec::new();
        for (d, a) in &analyses {
            let own = &params[d];
            let lent = a.lent_locals(&own.always.union(&own.flagged).copied().collect());
            for (b, bb) in a.body.blocks.iter().enumerate() {
                for (k, st) in bb.statements.iter().enumerate() {
                    let StatementKind::Rt(op) = &st.kind else { continue };
                    let RtOpKind::CheckAccess { place, .. } = &op.kind else { continue };
                    if op.test.is_some() {
                        continue;
                    }
                    let how = same_root_link(rel, a.body, place)
                        .map_or(Lent::No, |l| a.lent_at(&lent, &own.always, l, (b, k)));
                    if how != Lent::No {
                        checks.push((*d, (b, k), how));
                    }
                }
            }
            calls.extend(a.calls(own, &flagged).into_iter().map(|(b, f, p, how)| (*d, b, f, p, how)));
        }
        (params, checks, calls)
    };
    for (d, p) in &params {
        if let Some(body) = bodies.get_mut(d) {
            body.lending_flags = p.flagged.iter().copied().collect();
        }
    }
    for (d, (b, k), how) in checks {
        if let StatementKind::Rt(op) = &mut bodies.get_mut(&d).expect("body").blocks[b].statements[k].kind
            && let RtOpKind::CheckAccess { lent, .. } = &mut op.kind
        {
            // (an access beside the exclusive view of an arm is lent already)
            if *lent == Lent::No {
                *lent = how;
            }
        }
    }
    // the flags of each call, in the order of the callee's flagged parameters
    let mut flags: FxHashMap<(DefId, usize), BTreeMap<Local, Lent>> = FxHashMap::default();
    for (d, b, _, p, how) in calls {
        flags.entry((d, b)).or_default().insert(p, how);
    }
    for ((d, b), by_param) in flags {
        if let TerminatorKind::Call { lent, .. } = &mut bodies.get_mut(&d).expect("body").blocks[b].terminator.kind {
            *lent = by_param.into_values().collect();
        }
    }
}
