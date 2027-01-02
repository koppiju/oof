//! `sync` storage is used only under its lock (`docs/language-reference/src/concurrency.md#shared-variables`).
//!
//! The type checker enforces the rule on expressions (`type_checker::expr::sync_access`). This check looks at the
//! result: every statement that reads or writes `sync` storage runs between the acquisition and the release of the lock of
//! its root, on every path, and a write needs a lock for writing. It finds what the type checker let through and
//! what lowering put in the wrong place, so its errors are errors of the compiler. It runs before any lock is
//! erased or replaced by an atomic access.
//!
//! The *shared roots* of a place are the `sync` variable it starts at and every target of type `sync T` on its way; a
//! place reached through the binding of a `lock` block has those of the locked place too. All of them must be locked. For
//! a write, the lock closest to the place decides: an inner write lock (D142) allows it in a root that is locked for
//! reading. Whether a *read* of a root with inner write locks has an inner lock of its own is not checked here.
//!
//! Without a lock, a body may only
//!
//! - link to a whole root as shared storage (`&sync T`, which again only a lock opens),
//! - set up a `sync` local, until it is linked to or locked for the first time, and destroy it as a whole at its end:
//!   no other task has it before, and none has it any more.
//!
//! Links that were taken inside of a block and leave it are the subject of `lock_links`.

use std::collections::{BTreeMap, BTreeSet};

use crate::datastructures::ir::mir::{
    BasicBlock, Body, Callee, InnerMode, Local, LockMode, Operand, Place, Projection, RtOpKind, Rvalue, Statement,
    StatementKind, Terminator, TerminatorKind,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyKind;
use crate::passes::hbc::dataflow::{forward, same_on_all_edges};
use crate::passes::hbc::lifetime::rt_places;
use crate::passes::hbc::sorted_defs;
use crate::passes::hbc::summaries::destroyed_places;
use crate::passes::mir_build::TyCx;
use crate::utils::diag::Diag;
use crate::utils::fx_hash::FxHashMap;

/// The errors of the bodies that use `sync` storage without the lock it needs (at most one per body).
pub(crate) fn check(tcx: &TyCx, bodies: &FxHashMap<DefId, Body>) -> Vec<Diag> {
    let unlocked = |d: DefId| Some((d, Locked { tcx, body: &bodies[&d] }.first_unlocked()?));
    let report = |(d, (missing, span)): (DefId, (Missing, Span))| {
        let body = &bodies[&d];
        let name = |p: &Place| tcx.place_desc(&body.locals, body.as_locked(p));
        let msg = match &missing {
            Missing::Lock(root) => format!("internal error: `{}` is used without its lock", name(root)),
            Missing::WriteLock(locked) => {
                format!("internal error: `{}` is written, but only locked for reading", name(locked))
            }
        };
        let note = "`sync` storage may only be used in a `lock` block of it; the compiler should have rejected this access";
        Diag::error(tcx.def_module(d), span, msg).note(note)
    };
    sorted_defs(bodies).into_iter().filter_map(unlocked).map(report).collect()
}

/// What a use of `sync` storage lacks.
enum Missing {
    /// the lock of this shared root
    Lock(Place),
    /// a lock for writing: the closest lock, on this place, is for reading only
    WriteLock(Place),
}

/// What holds at a point of a body, on every path to it.
#[derive(Debug, Clone, Default)]
struct State {
    /// the shared roots and the places inside of them (inner locks) that the body has locked, with whether the lock
    /// allows writes
    held: BTreeMap<Place, bool>,
    /// the `sync` locals that another task may have a link to
    shared: BTreeSet<Local>,
}

impl State {
    /// Keeps what holds in `other` as well; whether that changed anything.
    fn join(&mut self, other: &State) -> bool {
        let before = self.clone();
        self.held.retain(|p, writes| {
            let there = other.held.get(p);
            *writes &= there == Some(&true);
            there.is_some()
        });
        self.shared.extend(&other.shared);
        before.held != self.held || before.shared.len() != self.shared.len()
    }
}

/// A place that the program uses, and whether it writes there (or takes write access to it).
type Use<'p> = (&'p Place, bool);

/// The uses of storage in the statement `st`. The operations of the runtime, the obligations of the analyses and the
/// ends of `lock` blocks are none.
fn uses(st: &Statement) -> Vec<Use<'_>> {
    match &st.kind {
        StatementKind::Rt(_)
        | StatementKind::CondObligation(_)
        | StatementKind::EmptyObligation(_)
        | StatementKind::ReleaseLocks { .. }
        | StatementKind::ReleaseInner { .. } => Vec::new(),
        StatementKind::Assign(dest, rv) => {
            let written = rv.mutably_linked_place().is_some();
            let ops = rv.operands().into_iter().filter_map(operand_use);
            std::iter::once((dest, true)).chain(rv.place().map(|p| (p, written))).chain(ops).collect()
        }
        // the end of a whole local: no other task has it any more
        kind if destroyed_places(kind).is_some() => {
            statement_places(st).into_iter().filter(|p| p.whole_local().is_none()).map(|p| (p, true)).collect()
        }
        _ => statement_places(st).into_iter().map(|p| (p, true)).collect(),
    }
}

/// The uses of storage in the terminator `t`.
fn terminator_uses(t: &Terminator) -> Vec<Use<'_>> {
    match &t.kind {
        TerminatorKind::Call { args, destination, .. } => {
            let read = terminator_places(t).into_iter().map(|p| (p, false));
            read.chain(args.iter().filter_map(operand_use)).chain([(destination, true)]).collect()
        }
        _ => terminator_places(t).into_iter().map(|p| (p, false)).collect(),
    }
}

/// The use of the place of an operand: a move out of it changes it.
fn operand_use(op: &Operand) -> Option<Use<'_>> {
    Some((op.place()?, matches!(op, Operand::Move(_))))
}

struct Locked<'a, 'b> {
    tcx: &'b TyCx<'a>,
    body: &'b Body,
}

impl Locked<'_, '_> {
    /// The first use of `sync` storage without the lock it needs.
    fn first_unlocked(&self) -> Option<(Missing, Span)> {
        if !self.uses_shared_storage() {
            return None;
        }
        let states = forward(self.body, State::default(), &|acc, new| acc.join(new), &|b, state| {
            let mut state = state.clone();
            self.body.blocks[b].statements.iter().for_each(|st| self.step(st, &mut state));
            same_on_all_edges(self.body, b, Some(state))
        });
        self.body.blocks.iter().zip(states).find_map(|(block, state)| self.missing_in_block(block, state?, true))
    }

    /// Whether the body would use `sync` storage without a lock if it held none: most bodies have no such use, and
    /// need no dataflow.
    fn uses_shared_storage(&self) -> bool {
        let sync_locals = (0..self.body.locals.len() as u32).map(Local).filter(|l| self.body.local(*l).sync);
        let state = State { held: BTreeMap::new(), shared: sync_locals.collect() };
        self.body.blocks.iter().any(|b| self.missing_in_block(b, state.clone(), false).is_some())
    }

    /// What the first use of `sync` storage in `block` lacks, entered with `state`. Without `steps`, `state` holds at
    /// every statement.
    fn missing_in_block(&self, block: &BasicBlock, mut state: State, steps: bool) -> Option<(Missing, Span)> {
        for st in &block.statements {
            if let Some(missing) = self.missing_in(st, &state) {
                return Some((missing, st.origin.span));
            }
            if steps {
                self.step(st, &mut state);
            }
        }
        let missing = terminator_uses(&block.terminator).into_iter().find_map(|u| self.missing(u, &state))?;
        Some((missing, block.terminator.origin.span))
    }

    /// Updates `state` to what holds after `st`.
    fn step(&self, st: &Statement, state: &mut State) {
        match &st.kind {
            StatementKind::StorageLive(l) => {
                state.shared.remove(l);
            }
            StatementKind::Assign(_, Rvalue::Link { place, .. }) => state.shared.extend(place.whole_local()),
            StatementKind::Rt(op) => match &op.kind {
                RtOpKind::AcquireLocks { targets } => {
                    state.held.extend(targets.iter().map(|(p, mode)| (self.explicit(p), *mode == LockMode::Write)));
                    state.shared.extend(targets.iter().filter_map(|(p, _)| p.whole_local()));
                }
                RtOpKind::InnerLock { targets, .. } => {
                    state.held.extend(targets.iter().map(|t| (self.explicit(&t.place), t.mode == InnerMode::Write)));
                }
                _ => {}
            },
            StatementKind::ReleaseLocks { targets } => targets.iter().for_each(|(p, _)| self.release(p, state)),
            StatementKind::ReleaseInner { places, .. } => places.iter().for_each(|p| self.release(p, state)),
            _ => {}
        }
    }

    fn release(&self, place: &Place, state: &mut State) {
        state.held.remove(&self.explicit(place));
    }

    /// What the first use of `sync` storage in `st` lacks in `state`.
    fn missing_in(&self, st: &Statement, state: &State) -> Option<Missing> {
        if let StatementKind::Assign(dest, Rvalue::Link { place, .. }) = &st.kind
            && self.links_shared_storage(dest)
        {
            // the way to the root is read, the root itself is not
            let way = place.projection.split_last().map(|(_, way)| Place { projection: way.to_vec(), ..place.clone() });
            let read = way.and_then(|p| self.missing((&p, false), state));
            return read.or_else(|| self.missing((dest, true), state));
        }
        uses(st).into_iter().find_map(|u| self.missing(u, state))
    }

    /// Whether the place `dest` holds a link to shared storage (`&sync T`).
    fn links_shared_storage(&self, dest: &Place) -> bool {
        match self.tcx.place_kind(&self.body.locals, dest) {
            Some(TyKind::Link { target, .. }) => matches!(self.tcx.kind(*target), TyKind::Sync { .. }),
            _ => false,
        }
    }

    /// What the use of `place` lacks in `state` (see the module documentation).
    fn missing(&self, (place, mut writes): Use, state: &State) -> Option<Missing> {
        let mut place = self.explicit(place);
        loop {
            let unlocked = self.shared_roots(&place, state).into_iter().find(|r| !state.held.contains_key(r));
            if let Some(root) = unlocked {
                return Some(Missing::Lock(root));
            }
            let closest = prefixes(&place).rev().find_map(|p| state.held.get(&p).map(|allowed| (p, *allowed)));
            match closest {
                Some((locked, false)) if writes => return Some(Missing::WriteLock(locked)),
                Some(_) => writes = false,
                None => {}
            }
            // a use through a binding is a use of the place it stands for
            let bound = self.body.sync_bindings.get(&place.local).filter(|_| place.global.is_none())?;
            let (_, rest) = place.projection.split_first()?;
            place = self.explicit(bound).project_all(rest);
        }
    }

    /// The shared roots that the explicit place `place` names on its way.
    fn shared_roots(&self, place: &Place, state: &State) -> Vec<Place> {
        let is_root = |p: &Place| match (p.projection.last(), p.global) {
            (None, Some(g)) => self.tcx.typed.sync_statics.contains(&g),
            (None, None) => self.body.local(p.local).sync && state.shared.contains(&p.local),
            (Some(Projection::Deref), _) => {
                matches!(self.tcx.place_kind(&self.body.locals, p), Some(TyKind::Sync { .. }))
            }
            _ => false,
        };
        prefixes(place).filter(is_root).collect()
    }

    fn explicit(&self, place: &Place) -> Place {
        self.tcx.explicit_derefs(&self.body.locals, place)
    }
}

/// The places on the way to `place`, from the variable to `place` itself.
fn prefixes(place: &Place) -> impl DoubleEndedIterator<Item = Place> {
    (0..=place.projection.len()).map(|n| Place { projection: place.projection[..n].to_vec(), ..place.clone() })
}

/// The places a statement names.
fn statement_places(st: &Statement) -> Vec<&Place> {
    match &st.kind {
        StatementKind::Assign(dest, rv) => {
            let ops = rv.operands().into_iter().filter_map(Operand::place);
            std::iter::once(dest).chain(rv.place()).chain(ops).collect()
        }
        StatementKind::SetNone(p) | StatementKind::EmptyObligation(p) => vec![p],
        StatementKind::Rt(op) => rt_places(&op.kind),
        StatementKind::ReleaseLocks { targets } => targets.iter().map(|(p, _)| p).collect(),
        StatementKind::ReleaseInner { root, places, .. } => std::iter::once(root).chain(places).collect(),
        StatementKind::CondObligation(c) => c.places(),
        kind => destroyed_places(kind).map_or_else(Vec::new, |(places, _)| places.iter().collect()),
    }
}

/// The places a terminator names.
fn terminator_places(t: &Terminator) -> Vec<&Place> {
    match &t.kind {
        TerminatorKind::If { cond: op, .. } | TerminatorKind::Switch { value: op, .. } => {
            op.place().into_iter().collect()
        }
        TerminatorKind::PanicError { error, text, .. } => {
            error.place().into_iter().chain(text.iter().filter_map(Operand::place)).collect()
        }
        TerminatorKind::Call { callee, args, destination, .. } => {
            let pointer = match callee {
                Callee::Indirect(f) => f.place(),
                _ => None,
            };
            args.iter().filter_map(Operand::place).chain(pointer).chain(std::iter::once(destination)).collect()
        }
        _ => Vec::new(),
    }
}
