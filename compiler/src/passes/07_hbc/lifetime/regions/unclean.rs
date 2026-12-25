//! The installations into `sync` storage that decide which bindings keep their lock values (`lock_regions`, "Why
//! the invariant holds").

use super::super::link_flow::{Location, Root};
use super::super::lock_regions::{LockRegions, Owning};
use super::{FnRegions, Judged, OnEntry, ParamFacts, Step};
use crate::datastructures::ir::mir::{Body, Operand, Place, Rvalue, StatementKind, TerminatorKind};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::hbc::sorted_defs;
use crate::passes::hbc::summaries::Summaries;
use crate::passes::hbc::types::{TySet, TypeRel};
use crate::utils::fx_hash::FxHashMap;

/// Takes the lock values away from the bindings whose storage may own heap storage of a dirty root type, given the
/// analyses and the parameter facts computed with the lock values of `locks`. Returns whether a binding lost its
/// lock value: the summaries, analyses and facts are then to be computed again.
pub(super) fn restrict(
    rel: &TypeRel,
    bodies: &FxHashMap<DefId, Body>,
    summaries: &Summaries,
    locks: &mut LockRegions,
    judged: &Judged,
    facts: &ParamFacts,
) -> bool {
    let mut dirty = locks.unjudged().clone();
    for f in locks.functions() {
        if let (Some(o), Some(regions)) = (locks.of(f), judged.owning.get(&f)) {
            dirty.extend(&regions.unclean_blocks(rel, o, &facts[&f]));
        }
    }
    dirty.extend(&Created::new(rel, bodies).unclean(rel, summaries, locks, judged, facts));
    // the regions of `sync` locals of clean types were judged with the dirty types found before
    let grew = locks.absorb(&dirty);
    !locks.restrict(rel, bodies, &dirty).is_empty() || grew
}

impl FnRegions {
    /// The heap root types of the storage of the lock values whose blocks do not leave them clean: the lock value
    /// is not tracked where its block ends, or a holder is labelled there with a region of its class that is no
    /// lock value of that block. (A link labelled with the lock value of another block — an outer one — is no link
    /// of the ending block: it may outlive it.)
    fn unclean_blocks(&self, rel: &TypeRel, owning: &Owning, closed: &[bool]) -> TySet {
        let mut dirty = TySet::default();
        for (at, value, labelled) in &self.lock_ends {
            let point = self.point(*at, false, OnEntry::Closed(closed));
            let class = point.state.classes.rep(Root::Local(*value));
            let own = |r: &Root| matches!(r, Root::Local(l) if owning.same_block(*l, *value));
            let stray = |r: &Root| !own(r) && point.state.classes.rep(*r) == class;
            if !point.tracked(Root::Local(*value)) || labelled.iter().any(stray) {
                dirty.extend(&rel.heap_roots_of_value(owning.values[value]));
            }
        }
        dirty
    }

    /// Whether the statement at `at`, which takes an owning value, moves it only out of tracked regions that no
    /// holder or carrier is labelled with: no link into the heap storage the value owns exists.
    fn moves_unlinked(&self, at: Location, closed: &[bool]) -> bool {
        let point = self.point(at, false, OnEntry::Closed(closed));
        let mut steps = self.steps.in_block(at.0).filter(|(l, _)| *l == at).peekable();
        steps.peek().is_some() && steps.all(|(_, step)| match step {
            Step::Move { from, labelled, .. } => {
                let sources = point.state.classes_of(from);
                point.all_tracked(from) && !labelled.iter().any(|l| sources.contains(&point.state.classes.rep(*l)))
            }
            _ => false,
        })
    }
}

/// Where the program creates `sync` storage from a value: the statements that initialize `sync` locals and
/// allocate `sync` objects from owning values, per function, with the type of the value; the `sync` locals that
/// receive the result of a call (by their types); and the initializers of `sync` globals.
struct Created {
    statements: Vec<(DefId, Location, TyId)>,
    /// a result is not judged: what the callee linked before it returned the value is not known here
    results: Vec<TyId>,
    globals: Vec<(DefId, TyId)>,
}

impl Created {
    fn new(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> Created {
        let typed = rel.tcx.typed;
        let owning = |t: TyId| !rel.heap_roots_of_value(t).is_empty();
        let (mut statements, mut results) = (Vec::new(), Vec::new());
        for f in sorted_defs(bodies) {
            let body = &bodies[&f];
            let sync_object = |t: TyId| match rel.kind(t) {
                TyKind::Owner { target, .. } => matches!(rel.kind(*target), TyKind::Sync { .. }).then_some(*target),
                _ => None,
            };
            if !body.locals.iter().any(|l| l.sync || sync_object(l.ty).is_some()) {
                continue;
            }
            let sync_local =
                |dest: &Place| dest.whole_local().filter(|l| body.local(*l).sync).map(|l| body.local(l).ty);
            for (b, bb) in body.blocks.iter().enumerate() {
                if let TerminatorKind::Call { destination, .. } = &bb.terminator.kind {
                    results.extend(sync_local(destination).filter(|t| owning(*t)));
                }
                for (k, st) in bb.statements.iter().enumerate() {
                    let StatementKind::Assign(dest, rv) = &st.kind else { continue };
                    let dest_ty = rel.place_ty(&body.locals, dest);
                    let local = sync_local(dest);
                    let object = dest_ty.filter(|_| matches!(rv, Rvalue::New(_))).and_then(sync_object);
                    // (a value built from constants and copies owns nothing yet)
                    let takes_owner = rv.operands().iter().any(|o| match o {
                        Operand::Move(p) | Operand::Copy(p) => rel.place_ty(&body.locals, p).is_none_or(owning),
                        Operand::Const(_) => false,
                    });
                    if let Some(t) = local.or(object).filter(|t| owning(*t) && takes_owner) {
                        statements.push((f, (b, k), t));
                    }
                }
            }
        }
        let mut globals: Vec<(DefId, TyId)> = typed
            .sync_statics
            .iter()
            .filter(|g| bodies.contains_key(g))
            .map(|g| (*g, rel.tcx.static_ty(*g)))
            .filter(|(_, t)| owning(*t))
            .collect();
        globals.sort();
        Created { statements, results, globals }
    }

    /// The heap root types of the `sync` storage that is created from a value some link may point into.
    fn unclean(
        &self,
        rel: &TypeRel,
        summaries: &Summaries,
        locks: &LockRegions,
        judged: &Judged,
        facts: &ParamFacts,
    ) -> TySet {
        let mut dirty = TySet::default();
        self.results.iter().for_each(|ty| dirty.extend(&rel.heap_roots_of_value(*ty)));
        for (f, at, ty) in &self.statements {
            // the statements of an owning body are those of the body, with the ends of the lock values added
            let at = locks.of(*f).map_or(*at, |o| o.location(*at));
            if !judged.of(*f).moves_unlinked(at, &facts[f]) {
                dirty.extend(&rel.heap_roots_of_value(*ty));
            }
        }
        for (g, ty) in &self.globals {
            let opened = summaries.region(*g).is_none_or(|r| r.open.last().copied().unwrap_or(true));
            if opened {
                dirty.extend(&rel.heap_roots_of_value(*ty));
            }
        }
        dirty
    }
}
