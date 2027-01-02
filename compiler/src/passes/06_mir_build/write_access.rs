//! Write access must not leave a frozen value (book: `types/indirection.md`, "Frozen values").
//!
//! Everything reached through a read-only owner, an immutable link, an immutable slice or a global variable that is
//! neither `@tls` nor `sync` is read-only, also through the mutable links stored there. A copy of such a link, or a new
//! mutable link to what it leads to, would be a way around that. The type checker judges the places a program writes to;
//! what a program copies or links to is judged here, on the lowered body: every statement and every call is looked at, no
//! matter which construct it was made for (a copying loop, a conversion to a slice, the arguments of `replace`), so no
//! lowering can leave the rule out.
//!
//! Values of a move type leave a place by a move, which `lower::moves` judges (`Builder::move_kind`).

use super::ty_cx::{PTy, Temporaries};
use super::{Freezer, TyCx};
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    AggregateKind, Body, Callee, Local, Operand, Origin, Place, Projection, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::diag::Diag;
use std::collections::HashMap;

pub(super) const WHY_FROZEN_VALUE: &str = "the parts of a frozen value stay frozen when they leave it, but a value that \
                                           stores a `*mut U` owner or a `&mut U` link would give write access to what it \
                                           reaches";
pub(super) const HINT_FROZEN_VALUE: &str = "take out its parts instead (unpack it, or one field at a time: an owner \
                                            `*mut U` comes out as `*U`, a link `&mut U` as `&U`), link to it, or declare \
                                            the owners and links in it read-only";
const WHY_LINKED: &str = "everything reached from a frozen value is read-only, also through the mutable links and slices \
                          stored in it";
const HINT_LINKED: &str = "link to it without `mut`, or reach the frozen value through a `*mut T` owner and mutable links";

/// The errors of the statements and calls of the lowered `body` that take write access out of a frozen value.
/// `sequences` are the links that loops hold to the places they iterate.
pub fn taken_from_frozen(tcx: &TyCx, body: &Body, sequences: &HashMap<Local, Place>) -> Vec<Diag> {
    let mut taken = Taken { tcx, body, sequences, temps: Temporaries::index(body), diags: Vec::new() };
    for bb in &body.blocks {
        for st in &bb.statements {
            if let StatementKind::Assign(dest, rv) = &st.kind {
                taken.assignment(dest, rv, st.origin);
            }
        }
        if let TerminatorKind::Call { callee, args, .. } = &bb.terminator.kind {
            taken.call(callee, args, bb.terminator.origin);
        }
    }
    taken.diags
}

struct Taken<'a, 'b> {
    tcx: &'b TyCx<'a>,
    body: &'b Body,
    sequences: &'b HashMap<Local, Place>,
    temps: Temporaries<'b>,
    diags: Vec<Diag>,
}

impl Taken<'_, '_> {
    fn assignment(&mut self, dest: &Place, rv: &Rvalue, origin: Origin) {
        let dest_ty = self.tcx.place_ty(&self.body.locals, dest);
        match rv {
            Rvalue::Link { mutable: true, place } if self.binds_inner_lock(dest, place) => self.locked(place, origin),
            Rvalue::Link { mutable: true, place }
            | Rvalue::SliceOf { mutable: true, place, .. }
            | Rvalue::RawAddr { mutable: true, place } => self.linked(place, origin),
            Rvalue::Use(op) => self.copied(op, sized(dest_ty), origin),
            Rvalue::Cast(op, ty) => self.copied(op, Some(*ty), origin),
            Rvalue::Some(op) => self.copied(op, self.part(dest_ty, &[Projection::Payload]), origin),
            Rvalue::New(op) => self.copied(op, self.part(dest_ty, &[Projection::Deref]), origin),
            Rvalue::Repeat(op, _) => self.copied(op, self.part(dest_ty, &[Projection::ConstIndex(0)]), origin),
            Rvalue::Failure(op, _) => self.copied(op, self.part(dest_ty, &[Projection::ErrorValue]), origin),
            Rvalue::Aggregate(kind, ops) => {
                for (i, op) in ops.iter().enumerate() {
                    let received = match kind {
                        AggregateKind::Array(elem) => Some(*elem),
                        AggregateKind::Struct(_) => self.part(dest_ty, &[Projection::Field(i as u32)]),
                        AggregateKind::Variant(v) => self.payload(dest_ty, *v, i),
                    };
                    self.copied(op, received, origin);
                }
            }
            // the others only read what they name
            Rvalue::Link { mutable: false, .. }
            | Rvalue::SliceOf { mutable: false, .. }
            | Rvalue::RawAddr { mutable: false, .. }
            | Rvalue::Unary(..)
            | Rvalue::Binary(..)
            | Rvalue::UncheckedBinary(..)
            | Rvalue::Overflows(..)
            | Rvalue::NewBuffer
            | Rvalue::Len(_)
            | Rvalue::IsSome(_)
            | Rvalue::Discriminant(_)
            | Rvalue::SizeOf(_) => {}
        }
    }

    fn call(&mut self, callee: &Callee, args: &[Operand], origin: Origin) {
        let declared = |f: &DefId| -> Vec<TyId> {
            self.tcx.typed.fns.get(f).map_or_else(Vec::new, |sig| sig.params.iter().map(|p| p.ty).collect())
        };
        let params = match callee {
            Callee::Intrinsic { kind, .. } if only_reads(*kind) => return,
            Callee::Intrinsic { .. } => Vec::new(),
            Callee::Fn(f) => declared(f),
            Callee::Spawn(s) => declared(&s.func),
            Callee::Indirect(op) => {
                let ty = op.place().and_then(|p| self.tcx.place_ty_id(&self.body.locals, p));
                match ty.map(|t| self.tcx.kind(t)) {
                    Some(TyKind::Fn(f)) => f.params.clone(),
                    _ => Vec::new(),
                }
            }
        };
        for (i, arg) in args.iter().enumerate() {
            self.copied(arg, params.get(i).copied(), origin);
        }
    }

    /// Judges the copy of a value to a place of the type `received` (`None`: the type of the value).
    fn copied(&mut self, op: &Operand, received: Option<TyId>, origin: Origin) {
        let Operand::Copy(p) = op else { return };
        if p.projection.is_empty() && p.global.is_none() {
            return; // the value of a variable: nothing freezes it
        }
        let element = self.in_sequence(p);
        let p = element.as_ref().unwrap_or(p);
        let Some(freezer) = self.tcx.freezer(&self.body.locals, p) else { return };
        let Some(ty) = self.tcx.place_ty_id(&self.body.locals, p) else { return };
        // what a frozen link leads to may be handed on as `&U`, and nothing is gained by a value without handles
        if !self.tcx.stores_mutable_handles(ty) || received.is_some_and(|r| !self.gives_write_access(r)) {
            return;
        }
        let msg = format!(
            "cannot copy the value of type `{}` out of {}: it is frozen by {} but stores mutable links",
            self.tcx.ty_str(ty),
            self.tcx.temp_place_ref(&self.temps, p),
            self.tcx.describe_freezer(freezer)
        );
        self.report(origin, freezer, msg, WHY_FROZEN_VALUE, HINT_FROZEN_VALUE);
    }

    /// The place that `p` stands for if it is reached through the link that a loop holds to its sequence
    /// (`Builder::held_sequence`): that link only reads, but the program did not write it, so it freezes nothing.
    fn in_sequence(&self, p: &Place) -> Option<Place> {
        let sequence = self.sequences.get(&p.local).filter(|_| p.global.is_none())?;
        let (Projection::Deref, rest) = p.projection.split_first()? else { return None };
        Some(Place { projection: [&sequence.projection, rest].concat(), ..sequence.clone() })
    }

    /// Whether a value of the type `ty` that is made from a mutable link or slice still allows writes: as a link, or as
    /// the raw pointer `#mut T` that a conversion makes of it.
    fn gives_write_access(&self, ty: TyId) -> bool {
        self.tcx.stores_mutable_handles(ty) || matches!(self.tcx.kind(ty), TyKind::Raw { mutable: true, .. })
    }

    /// Whether `dest = &mut place` binds a lock for writing taken inside of an outer `lock` block (an inner lock,
    /// D142), whose binding `place` starts at.
    fn binds_inner_lock(&self, dest: &Place, place: &Place) -> bool {
        let locked = dest.whole_local().and_then(|l| self.body.sync_bindings.get(&l));
        locked == Some(place) && self.outer_binding(place).is_some()
    }

    /// The place that the binding of the `lock` block `place` starts at stands for.
    fn outer_binding(&self, place: &Place) -> Option<&Place> {
        self.body.sync_bindings.get(&place.local).filter(|_| place.global.is_none())
    }

    /// Judges the binding of an inner lock for writing on `place`. The outer block only reads, but the inner lock
    /// excludes all others: the outer binding freezes nothing, what lies behind it does.
    fn locked(&mut self, place: &Place, origin: Origin) {
        let mut at = Some(place);
        while let Some((p, outer)) = at.and_then(|p| Some((p, self.outer_binding(p)?))) {
            if let Some(freezer) = self.tcx.freezer_behind(&self.body.locals, p, 1) {
                return self.frozen_link(place, freezer, origin);
            }
            at = Some(outer);
        }
    }

    /// Judges a new mutable link (or slice) to `place`.
    fn linked(&mut self, place: &Place, origin: Origin) {
        if let Some(freezer) = self.tcx.freezer(&self.body.locals, place) {
            self.frozen_link(place, freezer, origin);
        }
    }

    /// Reports a mutable link to `place`, which `freezer` freezes.
    fn frozen_link(&mut self, place: &Place, freezer: Freezer, origin: Origin) {
        let msg = format!(
            "cannot link mutably to {}: it is frozen by {}",
            self.tcx.temp_place_ref(&self.temps, place),
            self.tcx.describe_freezer(freezer)
        );
        self.report(origin, freezer, msg, WHY_LINKED, HINT_LINKED);
    }

    fn report(&mut self, origin: Origin, freezer: Freezer, msg: String, why: &str, hint: &str) {
        let module = self.tcx.def_module(self.body.owner);
        let d = Diag::error(module, origin.span, msg);
        let d = match freezer {
            Freezer::Handle(_) => d,
            Freezer::Global(g) => {
                let def = self.tcx.program.def(g);
                let label = format!("`{}` is shared by all threads, so everything reached through it is read-only", def.name);
                d.label(def.module, def.span, label)
            }
        };
        self.diags.push(d.note(why).hint(hint));
    }

    /// The type of the part `path` of a value of the type `ty`.
    fn part(&self, ty: PTy, path: &[Projection]) -> Option<TyId> {
        sized(path.iter().fold(ty, |t, p| self.tcx.project_ty(t, p)))
    }

    /// The type of the `i`-th payload of the variant `variant` of the enum `ty`.
    fn payload(&self, ty: PTy, variant: DefId, i: usize) -> Option<TyId> {
        let TyKind::Enum { def, .. } = self.tcx.kind(sized(ty)?) else { return None };
        let sig = self.tcx.typed.enums.get(def)?.variants.iter().find(|v| v.def == variant)?;
        sig.fields.get(i).copied()
    }
}

fn sized(ty: PTy) -> Option<TyId> {
    match ty {
        PTy::Ty(t) => Some(t),
        PTy::Variant { .. } | PTy::Unsized { .. } => None,
    }
}

/// Whether the intrinsic only reads its arguments. The others write through a link they are given, or store a value.
fn only_reads(kind: Intrinsic) -> bool {
    match kind {
        Intrinsic::Println
        | Intrinsic::Print
        | Intrinsic::Len
        | Intrinsic::Cancelled
        | Intrinsic::Unlinked
        | Intrinsic::Owns
        | Intrinsic::Unviewed
        | Intrinsic::Unlocked => true,
        Intrinsic::Replace
        | Intrinsic::Swap
        | Intrinsic::Ignore
        | Intrinsic::Push
        | Intrinsic::Pop
        | Intrinsic::Reserve
        | Intrinsic::Join
        | Intrinsic::Cancel
        | Intrinsic::Cix(_) => false,
    }
}
