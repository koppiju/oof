//! The *shared types* of a program: the types of the roots that several threads may access at the same time.
//!
//! These are the types of the locals contexts use by link, of shared-mutable storage and, if the program starts a
//! context, of the storage behind the globals that all threads use without a lock (neither `@tls` nor `sync`), closed
//! under the types stored in them (fields, payloads, elements, owner and link targets). Nobody writes the values behind
//! such a global, but every thread may link to them and hold views on them. The global itself is no root, so a link to it
//! counts nowhere, and its own type is none of the shared types. Every other root is only ever accessed by
//! one thread at a time: it is reachable from another thread only through a moved (isolated) value, whose transfer
//! is ordered by the start and join of the thread. The code generator updates the link counts and view states of
//! the roots of shared types with atomic operations; count fusion (`hbc::fusion`) leaves their counts alone.

use std::collections::HashSet;

use crate::datastructures::ir::mir::{Body, Callee, TerminatorKind};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::mir_build::TyCx;
use crate::utils::fx_hash::FxHashMap;

/// The shared types of the program (see the module documentation).
pub(crate) fn shared_types(tcx: &TyCx, bodies: &FxHashMap<DefId, Body>) -> HashSet<TyId> {
    let mut seeds: Vec<TyId> = Vec::new();
    let mut starts_threads = false;
    for body in bodies.values() {
        seeds.extend(body.locals.iter().filter(|l| l.sync).map(|l| l.ty));
        for bb in &body.blocks {
            if let TerminatorKind::Call { callee: Callee::Spawn(s), args, .. } = &bb.terminator.kind {
                starts_threads = true;
                for (a, op) in s.args.iter().zip(args) {
                    if a.mode.holds_view()
                        && let Some(TyKind::Link { target, .. }) =
                            op.place().and_then(|p| tcx.place_kind(&body.locals, p))
                    {
                        seeds.push(*target);
                    }
                }
            }
        }
    }
    seeds.extend(tcx.typed.sync_statics.iter().map(|d| tcx.static_ty(*d)));
    seeds.extend((0..tcx.typed.types.len() as u32).map(TyId).filter(|t| matches!(tcx.kind(*t), TyKind::Sync { .. })));
    if starts_threads {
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
