//! `replace` on a slot, written as the moves it is. `old = replace(link, value)` with `link: &mut P`, `P` a pointer
//! or an optional pointer, does exactly
//!
//! ```text
//! new = value         (the argument is evaluated before the call)
//! tmp = move *link
//! *link = move new
//! old = move tmp
//! ```
//!
//! and runs no other code: no destructor, no check that an invariant depends on. The inference works on bodies in
//! which such a call is these four statements, so that every part of it — [`super::scan`], the window check, the
//! summaries of writes — sees the moves like any other write through a link to a slot
//! (module documentation of [`super`], "Links to slots") and needs no rule of its own for the intrinsic.
//!
//! The rewriting keeps the blocks, the instrumentation ids and the locals of a body (the two temporaries are new
//! locals behind them), so everything the inference reports about a rewritten body is true of the original.
//! A `replace` through a link to an element keeps its own treatment ([`super::window`], `array_op`).
//!
//! The rest of the compiler keeps the call: [`Lowered`] puts the rewritten bodies in place of the originals for the
//! time of the inference only.

use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Body, Callee, Local, LocalDecl, Operand, Place, Projection, Rvalue, Statement, StatementKind, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::hbc::types::TypeRel;
use crate::utils::fx_hash::FxHashMap;

/// Whether storage of type `t` is a slot: a pointer or an optional pointer.
fn is_slot(rel: &TypeRel, t: TyId) -> bool {
    let pointer = |t: TyId| matches!(rel.kind(t), TyKind::Owner { .. } | TyKind::Link { .. });
    match rel.kind(t) {
        TyKind::Optional(inner) => pointer(*inner),
        _ => pointer(t),
    }
}

/// The local holding the link and the type of the slot it points to, if the call that ends block `b` is a
/// `replace` on a slot through a link in a local that is no link to an element.
fn replaced_slot(rel: &TypeRel, body: &Body, b: usize, element_links: &std::collections::BTreeSet<Local>) -> Option<(Local, TyId)> {
    let TerminatorKind::Call { callee: Callee::Intrinsic { kind: Intrinsic::Replace, .. }, args, .. } = &body.blocks[b].terminator.kind else {
        return None;
    };
    let [Operand::Copy(link) | Operand::Move(link), _] = &args[..] else { return None };
    let link = link.whole_local().filter(|l| !element_links.contains(l))?;
    match rel.kind(body.locals[link.0 as usize].ty) {
        TyKind::Link { target, mutable: true, .. } if is_slot(rel, *target) => Some((link, *target)),
        _ => None,
    }
}

/// The body with every `replace` on a slot written as moves; `None` if it has none.
fn lowered(rel: &TypeRel, body: &Body) -> Option<Body> {
    let replaces = |kind: &TerminatorKind| {
        matches!(kind, TerminatorKind::Call { callee: Callee::Intrinsic { kind: Intrinsic::Replace, .. }, .. })
    };
    if !body.blocks.iter().any(|block| replaces(&block.terminator.kind)) {
        return None;
    }
    let element_links = super::scan::Links::of(rel, body).elements;
    let calls: Vec<(usize, Local, TyId)> =
        (0..body.blocks.len()).filter_map(|b| replaced_slot(rel, body, b, &element_links).map(|(l, t)| (b, l, t))).collect();
    if calls.is_empty() {
        return None;
    }
    let mut out = body.clone();
    for (b, link, slot) in calls {
        let (new, tmp) = (Local(out.locals.len() as u32), Local(out.locals.len() as u32 + 1));
        let span = out.blocks[b].terminator.origin.span;
        let temporary = LocalDecl { ty: slot, mutable: false, sync: false, name: None, span, cond: None };
        out.locals.extend([temporary.clone(), temporary]);
        let block = &mut out.blocks[b];
        let origin = block.terminator.origin;
        let TerminatorKind::Call { args, destination, target, .. } = std::mem::replace(&mut block.terminator.kind, TerminatorKind::Unreachable) else {
            unreachable!("`replaced_slot` names blocks that end in a call")
        };
        let value = args.into_iter().nth(1).expect("`replace` takes two arguments");
        let target_place = Place::local(link).project(Projection::Deref);
        let moves = [
            StatementKind::Assign(Place::local(new), Rvalue::Use(value)),
            StatementKind::Assign(Place::local(tmp), Rvalue::Use(Operand::Move(target_place.clone()))),
            StatementKind::Assign(target_place, Rvalue::Use(Operand::Move(Place::local(new)))),
            StatementKind::Assign(destination, Rvalue::Use(Operand::Move(Place::local(tmp)))),
        ];
        block.statements.extend(moves.into_iter().map(|kind| Statement { kind, origin }));
        block.terminator.kind = TerminatorKind::Goto(target);
    }
    Some(out)
}

/// The bodies of a program with every `replace` on a slot written as moves, for as long as this value lives: the
/// rewritten bodies stand in the map in place of the originals, which come back when it is dropped. Only the bodies
/// that have such a call are copied.
pub(super) struct Lowered<'a> {
    bodies: &'a mut FxHashMap<DefId, Body>,
    originals: Vec<(DefId, Body)>,
}

impl<'a> Lowered<'a> {
    pub(super) fn of(rel: &TypeRel, bodies: &'a mut FxHashMap<DefId, Body>) -> Self {
        let rewritten: Vec<(DefId, Body)> = bodies.iter().filter_map(|(d, body)| Some((*d, lowered(rel, body)?))).collect();
        let originals = rewritten.into_iter().filter_map(|(d, body)| Some((d, bodies.insert(d, body)?))).collect();
        Lowered { bodies, originals }
    }

    /// The bodies as the inference sees them.
    pub(super) fn bodies(&self) -> &FxHashMap<DefId, Body> {
        self.bodies
    }
}

impl Drop for Lowered<'_> {
    fn drop(&mut self) {
        self.bodies.extend(self.originals.drain(..));
    }
}
