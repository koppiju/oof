//! Availability checks (`I`) in user destructors (book: `hbc/destruction.md`, "Partially moved objects").
//!
//! A struct whose field has been moved out (and not reassigned) still runs its destructor when it is destroyed.
//! The destroying code knows which fields are available and passes them to the destructor as a bit mask (one bit
//! per field, a hidden argument). A destructor is compiled once for all destructions, so every access of its body
//! to a field of the receiver that is moved out of a value of the struct *somewhere in the program*
//! ([`partially_moved_fields`]) checks the mask first (`CheckReceiverAvailable`); other fields are never
//! unavailable and need no check. Writes are checked too: assigning a field destroys its old value.

use std::collections::{BTreeSet, HashSet};

use crate::datastructures::ir::mir::{
    Body, Local, Operand, Origin, Place, Projection, RtKind, RtOp, RtOpKind, Statement, StatementKind, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyKind;
use crate::passes::mir_build::{PTy, Sites, TyCx};

/// The receiver `self` of a destructor.
const RECEIVER: Local = Local(1);

/// The fields (struct, index) of structs with an implicit destructor that some body of the program moves out of
/// (also as part of a larger move, e.g. a field of the field): the fields whose availability destructors check.
/// Optionals are not counted: taking one leaves `none`, which is available.
pub(crate) fn partially_moved_fields<'b>(
    tcx: &TyCx,
    bodies: impl IntoIterator<Item = &'b Body>,
) -> HashSet<(DefId, u32)> {
    let mut out = HashSet::new();
    for body in bodies {
        let moved = body.blocks.iter().flat_map(|bb| {
            let stmts = bb.statements.iter().flat_map(|st| match &st.kind {
                StatementKind::Assign(_, rv) => rv.operands(),
                _ => vec![],
            });
            let term: Vec<&Operand> = match &bb.terminator.kind {
                TerminatorKind::Call { args, .. } => args.iter().collect(),
                _ => vec![],
            };
            stmts.chain(term)
        });
        for p in moved.filter_map(|o| match o {
            Operand::Move(p) if p.global.is_none() => Some(p),
            _ => None,
        }) {
            if matches!(tcx.place_kind(&body.locals, p), Some(TyKind::Optional(_))) {
                continue;
            }
            let mut t = PTy::Ty(body.locals[p.local.0 as usize].ty);
            for proj in &p.projection {
                if let (Projection::Field(i), PTy::Ty(ty)) = (proj, t)
                    && let TyKind::Struct { def, .. } = tcx.kind(ty)
                    && tcx.typed.implicit_destructor(*def).is_some()
                {
                    out.insert((*def, *i));
                }
                t = tcx.project_ty(t, proj);
            }
        }
    }
    out
}

/// Inserts the availability checks of the receiver's fields into the body of an implicit destructor whose struct
/// has fields in `moved` (see the module documentation).
pub(crate) fn receiver_availability(tcx: &TyCx, body: &mut Body, sites: &mut Sites, moved: &HashSet<(DefId, u32)>) {
    let Some(def) = tcx.typed.implicit_destructor_owner(body.owner) else { return };
    let checked: BTreeSet<u32> = moved.iter().filter(|(d, _)| *d == def).map(|(_, i)| *i).collect();
    if checked.is_empty() {
        return;
    }
    let cx = Receiver { tcx, checked };
    let mut blocks = std::mem::take(&mut body.blocks);
    for bb in &mut blocks {
        let mut stmts = Vec::new();
        for st in std::mem::take(&mut bb.statements) {
            let used: Vec<&Place> = match &st.kind {
                StatementKind::Assign(dest, rv) => {
                    rv.operands().into_iter().filter_map(Operand::place).chain(rv.place()).chain([dest]).collect()
                }
                StatementKind::Drop(p) | StatementKind::SetNone(p) => vec![p],
                _ => vec![],
            };
            for p in used {
                stmts.extend(cx.checks(sites, body, p, st.origin));
            }
            stmts.push(st);
        }
        let used: Vec<&Place> = match &bb.terminator.kind {
            TerminatorKind::Call { args, destination, .. } => {
                args.iter().filter_map(Operand::place).chain([destination]).collect()
            }
            TerminatorKind::If { cond: o, .. } | TerminatorKind::Switch { value: o, .. } => {
                o.place().into_iter().collect()
            }
            _ => vec![],
        };
        for p in used {
            stmts.extend(cx.checks(sites, body, p, bb.terminator.origin));
        }
        bb.statements = stmts;
    }
    body.blocks = blocks;
}

struct Receiver<'t, 'a> {
    tcx: &'t TyCx<'a>,
    /// the receiver's fields that may be unavailable
    checked: BTreeSet<u32>,
}

impl Receiver<'_, '_> {
    /// The checks before a use of `p`: of the field it lies in, or of all checked fields if it is the whole
    /// receiver (a link to the receiver could reach any field).
    fn checks(&self, sites: &mut Sites, body: &Body, p: &Place, origin: Origin) -> Vec<Statement> {
        if p.local != RECEIVER || p.global.is_some() {
            return vec![];
        }
        let fields: Vec<u32> = match p.projection.first() {
            None => self.checked.iter().copied().collect(),
            Some(Projection::Field(i)) if self.checked.contains(i) => vec![*i],
            Some(_) => vec![],
        };
        fields
            .into_iter()
            .map(|i| {
                let place = Place::local(RECEIVER).project(Projection::Field(i));
                let desc = format!(
                    "availability check: `{}` may have been moved out of the destroyed object",
                    self.tcx.place_desc(&body.locals, &place)
                );
                let id = sites.add(body.owner, RtKind::InitCheck, origin, desc);
                let kind = RtOpKind::CheckReceiverAvailable { place };
                Statement { kind: StatementKind::Rt(RtOp { id, kind }), origin }
            })
            .collect()
    }
}
