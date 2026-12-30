//! The *shared types* of a program: the types of the roots that several threads may access at the same time.
//!
//! The code generator updates the link counts and view states of the roots of shared types with atomic operations;
//! count fusion (`hbc::fusion`), pinned windows (`hbc::pins`) and mirrors (`hbc::mirrors`) leave them alone. All
//! threads have to agree: if one of them updates a count without an atomic operation, updates get lost. The operation
//! is chosen by the type of the linked place, which is any part of the root. So the set contains the types of all
//! roots that a task may link into, closed under the types stored in them (fields, payloads, elements, owner and link
//! targets). The roots are:
//!
//! - **What tasks use by link.** A task can only name a variable, never a link to other storage. The variable is its own
//!   root, unless the name stands for a place inside another value: the binding of a pattern in a guard
//!   (`match w.e { E::A(s) if .. }`) for the matched part. The counted root is then the value around that place, so every
//!   type that can hold it inline belongs to the set.
//! - **Shared-mutable storage**, always a root of its own.
//! - **The storage behind the globals** that all threads use without a lock (neither `@tls` nor `sync`), if the program
//!   starts a task. Nobody writes the values behind such a global, but every thread may link to them and hold views on
//!   them. The global itself is no root, so a link to it counts nowhere, and its own type is none of the shared types.
//!
//! Every other root is only ever accessed by one thread at a time: it is reachable from another thread only through a
//! moved (isolated) value, whose transfer is ordered by the start and join of the task.

use std::collections::HashSet;

use super::super::types::TypeRel;
use crate::datastructures::ir::mir::{Body, Callee, Operand, Place, Rvalue, StatementKind, TerminatorKind};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::mir_build::TyCx;
use crate::utils::fx_hash::FxHashMap;

/// The shared types of the program (see the module documentation).
pub(crate) fn shared_types(tcx: &TyCx, bodies: &FxHashMap<DefId, Body>) -> HashSet<TyId> {
    let mut seeds: Vec<TyId> = bodies.values().flat_map(|b| b.locals.iter().filter(|l| l.sync).map(|l| l.ty)).collect();
    let views = TaskViews::of_program(tcx, bodies);
    if !views.parts.is_empty() {
        let rel = TypeRel::of_program(tcx, bodies);
        seeds.extend(views.parts.iter().flat_map(|t| rel.containers(*t).set));
    }
    seeds.extend(views.targets);
    seeds.extend(tcx.typed.sync_statics.iter().map(|d| tcx.static_ty(*d)));
    seeds.extend((0..tcx.typed.types.len() as u32).map(TyId).filter(|t| matches!(tcx.kind(*t), TyKind::Sync { .. })));
    if views.any_task {
        let read_only = tcx.typed.statics.keys().filter(|d| tcx.typed.is_read_only_global(**d));
        seeds.extend(read_only.flat_map(|d| storage_behind(tcx, tcx.static_ty(*d))));
    }
    let mut shared = HashSet::new();
    while let Some(t) = seeds.pop() {
        if !shared.insert(t) {
            continue;
        }
        seeds.extend(tcx.children(t, true));
        match tcx.kind(t) {
            TyKind::Link { target, .. } => seeds.push(*target),
            TyKind::Slice { elem, .. } => seeds.push(*elem),
            _ => {}
        }
    }
    shared
}

/// The types of the storage that a value of the type `ty` leads to: the targets of the owners, growable arrays, links
/// and slices stored in the value itself.
fn storage_behind(tcx: &TyCx, ty: TyId) -> Vec<TyId> {
    let mut behind = Vec::new();
    let mut seen = HashSet::new();
    let mut inline = vec![ty];
    while let Some(t) = inline.pop() {
        if !seen.insert(t) {
            continue;
        }
        match tcx.kind(t) {
            TyKind::Owner { target, .. } | TyKind::Link { target, .. } => behind.push(*target),
            TyKind::Buffer(elem) | TyKind::Slice { elem, .. } => behind.push(*elem),
            _ => inline.extend(tcx.children(t, false)),
        }
    }
    behind
}

/// The storage that the tasks of a program use by link.
#[derive(Default)]
struct TaskViews {
    /// whether the program starts a task at all
    any_task: bool,
    /// the types of the linked places
    targets: HashSet<TyId>,
    /// those of the places that may lie inside another value
    parts: HashSet<TyId>,
}

impl TaskViews {
    fn of_program(tcx: &TyCx, bodies: &FxHashMap<DefId, Body>) -> TaskViews {
        let mut views = TaskViews::default();
        for body in bodies.values() {
            for bb in &body.blocks {
                let TerminatorKind::Call { callee: Callee::Spawn(s), args, .. } = &bb.terminator.kind else { continue };
                views.any_task = true;
                for (_, op) in s.args.iter().zip(args).filter(|(a, _)| a.mode.holds_view()) {
                    views.add(tcx, body, op);
                }
            }
        }
        views
    }

    /// Adds the storage behind the link `op`, an argument of a task that starts in `body`.
    fn add(&mut self, tcx: &TyCx, body: &Body, op: &Operand) {
        let Some(TyKind::Link { target, .. }) = op.place().and_then(|p| tcx.place_kind(&body.locals, p)) else { return };
        self.targets.insert(*target);
        let whole_variables = |places: Vec<&Place>| places.iter().all(|p| p.whole_local().is_some());
        if !linked_places(body, op).is_some_and(whole_variables) {
            self.parts.insert(*target);
        }
    }
}

/// The places that the link `op`, a temporary, may point to; `None` if it is not only assigned links to places.
fn linked_places<'b>(body: &'b Body, op: &Operand) -> Option<Vec<&'b Place>> {
    let link = op.place()?.whole_local()?;
    let statements = body.blocks.iter().flat_map(|bb| &bb.statements);
    let places: Option<Vec<&Place>> = statements
        .filter_map(|st| match &st.kind {
            StatementKind::Assign(dest, rv) if dest.whole_local() == Some(link) => Some(match rv {
                Rvalue::Link { place, .. } => Some(place),
                _ => None,
            }),
            _ => None,
        })
        .collect();
    places.filter(|p| !p.is_empty())
}
