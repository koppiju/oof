//! Availability instrumentation (`I`, `i`) of fields moved out through links (analysis notes §7).
//!
//! A non-optional owner field moved out of an object reached through a link is recorded in the object's
//! availability mask (`i`, emitted by `places::move_or_copy`). Every access to a field of the same struct and index
//! anywhere in the program that may concern an object reached through a link is checked (`I`): an access through
//! a dereference, or an access to a local's field whose object is the target of a mutable link created in the body
//! (the field may have been moved out through that link, invisibly to the static move tracking). Every assignment
//! to such a field (or to a value containing it inline) marks it available again (`i`).

use std::collections::HashSet;

use crate::datastructures::ir::mir::{
    Body, Origin, Place, Projection, RtKind, RtOp, RtOpKind, Statement, StatementKind, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::mir_build::{PTy, Sites, TyCx};

struct Availability<'t, 'a> {
    tcx: &'t TyCx<'a>,
    /// fields (struct, index) moved out through a link somewhere in the program
    moved: &'t HashSet<(DefId, u32)>,
    /// the places of the body's frame that mutable links are created to
    mutably_linked: Vec<Place>,
}

impl Availability<'_, '_> {
    /// The prefixes of `p` ending at a moved field of an object that may be reached through a link (below a
    /// dereference, or a mutably linked object in the frame), whose availability must be checked before `p` is
    /// accessed (`skip_last`: not the place itself, for writes).
    fn checked_prefixes(&self, body: &Body, p: &Place, skip_last: bool) -> Vec<Place> {
        let mut out = Vec::new();
        if p.global.is_some() {
            return out;
        }
        let mut t = PTy::Ty(body.locals[p.local.0 as usize].ty);
        let mut deref = false;
        let n = p.projection.len();
        for (k, proj) in p.projection.iter().enumerate() {
            if let (Projection::Field(i), PTy::Ty(ty)) = (proj, t)
                && let TyKind::Struct { def, .. } = self.tcx.kind(ty)
                && (deref || self.object_mutably_linked(p, k))
                && self.moved.contains(&(*def, *i))
                && !(skip_last && k + 1 == n)
            {
                out.push(Place { local: p.local, projection: p.projection[..=k].to_vec(), global: None });
            }
            if matches!(proj, Projection::Deref) {
                deref = true;
            }
            t = self.tcx.project_ty(t, proj);
        }
        out
    }

    /// Whether a mutable link created in the body may reach the object `p.projection[..k]` (a link to the object or
    /// to a value containing it), through which a field of it may be moved out.
    fn object_mutably_linked(&self, p: &Place, k: usize) -> bool {
        let object = Place { local: p.local, projection: p.projection[..k].to_vec(), global: None };
        self.mutably_linked.iter().any(|l| l.projection.len() <= k && l.may_overlap(&object))
    }

    /// The availability checks (`I`) before an access to `p`, except for the prefixes in `checked` (which have been
    /// checked since the last operation that may have moved a field out); adds the new ones to `checked`.
    fn checks(&self, cx: &mut Checked, body: &Body, p: &Place, skip_last: bool, origin: Origin) -> Vec<Statement> {
        let mut out = Vec::new();
        for place in self.checked_prefixes(body, p, skip_last) {
            if cx.checked.contains(&place) {
                continue;
            }
            cx.checked.push(place.clone());
            let desc = format!("availability check: `{}` may have been moved out", self.desc(body, &place));
            let id = cx.sites.add(body.owner, RtKind::InitCheck, origin, desc);
            let kind = StatementKind::Rt(RtOp { id, kind: RtOpKind::CheckAvailable { place } });
            out.push(Statement { kind, origin });
        }
        out
    }

    /// The availability updates (`i`) after an assignment to `dest`: the moved fields among `dest` and the fields of
    /// inline structs in its value become available again (`*r = S(..)` assigns every field of the object).
    fn updates(&self, sites: &mut Sites, body: &Body, dest: &Place, origin: Origin) -> Vec<Statement> {
        let mut places = Vec::new();
        if self.tcx.struct_field_of(&body.locals, dest).is_some_and(|f| self.moved.contains(&f)) {
            places.push(dest.clone());
        }
        if let Some(ty) = self.tcx.place_ty_id(&body.locals, dest) {
            self.moved_fields_in(ty, dest, &mut places);
        }
        places
            .into_iter()
            .map(|place| {
                let desc = format!("availability update: `{}` is assigned", self.desc(body, &place));
                let id = sites.add(body.owner, RtKind::AvailabilityUpdate, origin, desc);
                let kind = RtOpKind::SetAvailable { place, available: true };
                Statement { kind: StatementKind::Rt(RtOp { id, kind }), origin }
            })
            .collect()
    }

    /// The moved fields stored inline in a value of type `ty` at `at` (fields of the struct and, recursively, of
    /// its inline struct fields).
    fn moved_fields_in(&self, ty: TyId, at: &Place, out: &mut Vec<Place>) {
        let TyKind::Struct { def, .. } = self.tcx.kind(ty) else { return };
        for (i, fty) in self.tcx.struct_fields(ty).into_iter().enumerate() {
            let field = at.project(Projection::Field(i as u32));
            if self.moved.contains(&(*def, i as u32)) {
                out.push(field.clone());
            }
            self.moved_fields_in(fty, &field, out);
        }
    }

    fn desc(&self, body: &Body, p: &Place) -> String {
        self.tcx.place_desc(&body.locals, p)
    }
}

/// The sites of a body and the prefixes checked since the last operation that may move a field out.
struct Checked<'s> {
    sites: &'s mut Sites,
    checked: Vec<Place>,
}

/// Inserts the availability checks (`I`) before accesses that may reach fields moved out through links somewhere in
/// the program (see the module documentation), and the availability updates (`i`) after assignments to them. An
/// overwrite is checked before anything uses the old value: its ownership check (`O`) and the destruction of the old
/// value (`Drop`) come before the assignment.
pub(crate) fn availability(tcx: &TyCx, body: &mut Body, sites: &mut Sites, moved: &HashSet<(DefId, u32)>) {
    if moved.is_empty() {
        return;
    }
    let mutably_linked = body
        .blocks
        .iter()
        .flat_map(|bb| &bb.statements)
        .filter_map(|st| match &st.kind {
            StatementKind::Assign(_, rv) => rv.mutably_linked_place().filter(|p| p.global.is_none()).cloned(),
            _ => None,
        })
        .collect();
    let av = Availability { tcx, moved, mutably_linked };
    let mut cx = Checked { sites, checked: Vec::new() };
    let mut blocks = std::mem::take(&mut body.blocks);
    for bb in &mut blocks {
        let mut stmts = Vec::new();
        cx.checked.clear();
        for st in std::mem::take(&mut bb.statements) {
            let origin = st.origin;
            let mut after = Vec::new();
            match &st.kind {
                StatementKind::Assign(dest, rv) => {
                    let reads = rv.operands().into_iter().filter_map(|o| o.place()).chain(rv.place());
                    for r in reads {
                        stmts.extend(av.checks(&mut cx, body, r, false, origin));
                    }
                    stmts.extend(av.checks(&mut cx, body, dest, true, origin));
                    after = av.updates(cx.sites, body, dest, origin);
                }
                StatementKind::Drop(p) => stmts.extend(av.checks(&mut cx, body, p, true, origin)),
                StatementKind::Rt(RtOp { kind: RtOpKind::CheckNotAncestor { destination, .. }, .. }) => {
                    stmts.extend(av.checks(&mut cx, body, destination, true, origin));
                }
                _ => {}
            }
            // anything but checks and storage markers may move fields out (assignments, destructions running
            // destructors, availability updates)
            let keeps = match &st.kind {
                StatementKind::Rt(op) => !matches!(op.kind, RtOpKind::SetAvailable { .. }),
                StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop => true,
                _ => false,
            };
            if !keeps {
                cx.checked.clear();
            }
            stmts.push(st);
            stmts.extend(after);
        }
        let reads: Vec<&Place> = match &bb.terminator.kind {
            TerminatorKind::Call { args, .. } => args.iter().filter_map(|o| o.place()).collect(),
            TerminatorKind::If { cond, .. } => cond.place().into_iter().collect(),
            _ => vec![],
        };
        for r in reads {
            stmts.extend(av.checks(&mut cx, body, r, false, bb.terminator.origin));
        }
        bb.statements = stmts;
    }
    body.blocks = blocks;
}
