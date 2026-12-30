//! Assignments with their bookkeeping: link counts (`l`) of copied links, ownership parents (`o`) of stored
//! owners, and the ownership checks (`O`) before owners are moved into heap objects.

use super::Builder;
use super::guards::GuardAccess;
use crate::datastructures::ir::mir::{
    AggregateKind, Local, Operand, Place, Projection, RETURN_PLACE, RtKind, RtOp, RtOpKind, Rvalue, StatementKind,
};
use crate::datastructures::types::ty::{TyId, TyKind};

/// Maximum depth of nested structs and arrays searched for stored links.
const MAX_LINK_PATH_DEPTH: u32 = 8;
/// Arrays longer than this are not searched for stored links element by element.
const MAX_LINK_PATH_ELEMS: u64 = 64;

/// `base` extended by the relative projections `rel`.
fn extend(base: &Place, rel: &[Projection]) -> Place {
    let mut p = base.clone();
    p.projection.extend(rel.iter().cloned());
    p
}

impl Builder<'_, '_> {
    /// Relative paths of the links stored (by value) in a value of type `ty`, or of the enums and inline optionals
    /// storing links.
    fn link_paths(&self, ty: TyId) -> Vec<Vec<Projection>> {
        let mut out = Vec::new();
        self.collect_link_paths(ty, &mut vec![], &mut out, 0);
        out
    }

    fn collect_link_paths(&self, ty: TyId, prefix: &mut Vec<Projection>, out: &mut Vec<Vec<Projection>>, depth: u32) {
        if depth > MAX_LINK_PATH_DEPTH {
            return;
        }
        let is_link = |k: &TyKind| matches!(k, TyKind::Link { .. } | TyKind::Slice { .. });
        let k = self.kind(ty);
        if is_link(k) || matches!(k, TyKind::Optional(i) if is_link(self.kind(*i))) {
            out.push(prefix.clone());
            return;
        }
        let mut child = |proj: Projection, t: TyId| {
            prefix.push(proj);
            self.collect_link_paths(t, prefix, out, depth + 1);
            prefix.pop();
        };
        match k {
            TyKind::Struct { .. } => {
                for (i, f) in self.tcx.struct_fields(ty).into_iter().enumerate() {
                    child(Projection::Field(i as u32), f);
                }
            }
            TyKind::Array { elem, len } if *len <= MAX_LINK_PATH_ELEMS => {
                for i in 0..*len {
                    child(Projection::ConstIndex(i), *elem);
                }
            }
            // which links an enum or an inline optional holds is known only at run time: the retain names the
            // whole value (the code generator retains the links of the variant held)
            TyKind::Enum { .. } | TyKind::Optional(_) if self.tcx.has_link(ty) => out.push(prefix.clone()),
            _ => {}
        }
    }

    /// The places that hold a new copy of a link after `dest = rv` (each needs a retain).
    fn copied_links(&self, dest: &Place, dty: TyId, rv: &Rvalue) -> Vec<Place> {
        let links_in = |p: &Place, ty: TyId| self.link_paths(ty).iter().map(|r| extend(p, r)).collect::<Vec<_>>();
        let mut retains = Vec::new();
        match rv {
            Rvalue::Use(Operand::Copy(_)) => retains.extend(links_in(dest, dty)),
            Rvalue::Link { .. } | Rvalue::SliceOf { .. } => retains.push(dest.clone()),
            Rvalue::Aggregate(kind, ops) => {
                for (i, op) in ops.iter().enumerate() {
                    if !matches!(op, Operand::Copy(_)) {
                        continue;
                    }
                    let fp = match kind {
                        AggregateKind::Struct(_) => dest.project(Projection::Field(i as u32)),
                        AggregateKind::Array(_) => dest.project(Projection::ConstIndex(i as u64)),
                        AggregateKind::Variant(v) => match self.variant_info(*v) {
                            Some((_, vi, _, _)) => {
                                dest.project(Projection::Downcast(vi)).project(Projection::Field(i as u32))
                            }
                            None => continue,
                        },
                    };
                    if let Some(fty) = self.tcx.place_ty_id(&self.body.locals, &fp) {
                        retains.extend(links_in(&fp, fty));
                    }
                }
            }
            Rvalue::Some(Operand::Copy(_)) => {
                if let TyKind::Optional(inner) = self.kind(dty)
                    && matches!(self.kind(*inner), TyKind::Link { .. } | TyKind::Slice { .. })
                {
                    retains.push(dest.clone());
                }
            }
            Rvalue::Repeat(Operand::Copy(_), n) => {
                if let TyKind::Array { elem, .. } = self.kind(dty) {
                    let paths = self.link_paths(*elem);
                    if !paths.is_empty() {
                        for k in 0..(*n).min(MAX_LINK_PATH_ELEMS) {
                            let ep = dest.project(Projection::ConstIndex(k));
                            retains.extend(paths.iter().map(|r| extend(&ep, r)));
                        }
                    }
                }
            }
            Rvalue::New(Operand::Copy(_)) => {
                if let TyKind::Owner { target: t, .. } = self.kind(dty) {
                    retains.extend(links_in(&dest.project(Projection::Deref), *t));
                }
            }
            _ => {}
        }
        retains
    }

    /// What the link count of the link in `p` (not in a temporary) does: "counts the link stored in `curr`",
    /// "counts the link returned by `max`".
    fn counted_link(&self, p: &Place) -> String {
        if p.global.is_none() && p.local == RETURN_PLACE {
            let f = crate::utils::items::item_path(self.tcx.program, self.owner);
            return match self.desc(p).strip_prefix("the return value.") {
                Some(path) => format!("counts the link stored in `{path}` of the value returned by `{f}`"),
                None => format!("counts the link returned by `{f}`"),
            };
        }
        format!("counts the link stored in `{}`", self.desc(p))
    }

    /// `dest = rv` plus the bookkeeping of the stored value: `l` for copied links, `o` for stored owners. A link is
    /// always created in a variable of its own and then moved to a `dest` that is a part of a value: hybrid borrow
    /// checking tracks a link into the payload of an enum by the variable it is created in (`hbc::in_place`).
    pub(super) fn assign(&mut self, dest: Place, rv: Rvalue) {
        if matches!(rv, Rvalue::Link { .. } | Rvalue::SliceOf { .. }) && dest.whole_local().is_none() {
            let link = Place::local(self.temp(self.place_ty_id(&dest)));
            self.assign(link.clone(), rv);
            return self.assign(dest, Rvalue::Use(Operand::Move(link)));
        }
        if !self.guard_bindings.is_empty() {
            self.check_guard_access(&dest, GuardAccess::Assign);
            if let Rvalue::Link { mutable: true, place } | Rvalue::SliceOf { mutable: true, place, .. } = &rv {
                self.check_guard_access(place, GuardAccess::MutableLink);
            }
        }
        let dty = self.place_ty_id(&dest);
        let retains = self.copied_links(&dest, dty, &rv);
        // ownership parents of the stored owners (`o`)
        let moved_from_heap = rv.operands().into_iter().any(|o| match o {
            Operand::Move(src) => self.tcx.ownership_container(&self.body.locals, src).is_some(),
            _ => false,
        });
        let new_target = match (&rv, self.kind(dty)) {
            (Rvalue::New(_), TyKind::Owner { target: t, .. }) => Some(*t),
            _ => None,
        };
        let exposed = self.exposed_link(&rv, dty);
        self.push(StatementKind::Assign(dest.clone(), rv));
        if let Some(link) = exposed {
            let template = "link count: counts every link created from the raw pointer {}";
            let id = self.site_on(RtKind::LinkCount, template, &dest);
            let op = RtOpKind::Expose { link, pointer: dest.clone() };
            self.push(StatementKind::Rt(RtOp { id, kind: op, test: None }));
        }
        for p in retains {
            let id = self.site(RtKind::LinkCount, format!("link count: {}", self.counted_link(&p)));
            self.push(StatementKind::Rt(RtOp { id, kind: RtOpKind::Retain { link: p.clone() }, test: None }));
            if self.in_temporary(&p) {
                self.temp_sites.push((id, p, None));
            }
        }
        // owners stored in a new object are now owned by it
        if let Some(t) = new_target
            && self.tcx.holds_owners(t)
        {
            let target = dest.project(Projection::Deref);
            let template = "ownership parent update: the new object in {} owns the owners stored in it";
            let id = self.site_on(RtKind::ParentUpdate, template, &dest);
            let op = RtOpKind::SetParent { owner: target.clone(), parent_place: Some(target) };
            self.push(StatementKind::Rt(RtOp { id, kind: op, test: None }));
        }
        self.stored(&dest, dty, moved_from_heap);
    }

    /// The link (or slice) that `rv` converts to a raw pointer of type `dty`, if it does. Unsafe code may create a
    /// link from the pointer again, which must count like any other link: the conversion records the target of
    /// the link with its root (`RtOpKind::Expose`).
    fn exposed_link(&self, rv: &Rvalue, dty: TyId) -> Option<Place> {
        let Rvalue::Cast(Operand::Copy(p) | Operand::Move(p), _) = rv else { return None };
        let from = self.tcx.place_ty_id(&self.body.locals, p)?;
        let to_raw = matches!(self.kind(dty), TyKind::Raw { own: false, .. });
        (to_raw && matches!(self.kind(from), TyKind::Link { .. } | TyKind::Slice { .. })).then(|| p.clone())
    }

    /// Ownership bookkeeping (`o`) after a value of type `ty` has been stored into `dest`, see [`Self::parent_update`].
    pub(super) fn stored(&mut self, dest: &Place, ty: TyId, from_heap: bool) {
        let container = self.tcx.ownership_container(&self.body.locals, dest);
        self.parent_update(dest, ty, container, from_heap);
    }

    /// Ownership bookkeeping (`o`) for the owners in `value` (of type `ty`), which are (or are about to be) stored
    /// in the ownership container `container` (`None`: a frame or a global). Maintains the *parent invariant* (book:
    /// `hbc/ownership-forest.md`, "Ownership parents"): every heap object's parent is the root containing its owner
    /// (for owners in the elements of a growable array: the root containing the array's handle), or none if that is
    /// a frame or a global. Storing into a heap root updates the parents; storing into a frame only needs to if the
    /// value may come from a heap root (`from_heap`): values from frames already have no parent.
    pub(super) fn parent_update(&mut self, value: &Place, ty: TyId, container: Option<Place>, from_heap: bool) {
        if !self.tcx.holds_owners(ty) || (container.is_none() && !from_heap) {
            return;
        }
        let id = match &container {
            Some(c) => {
                let c = self.tcx.place_ref(&self.body.locals, c);
                let template =
                    format!("ownership parent update: owners in {{}} are now owned by the object containing {c}");
                self.site_on(RtKind::ParentUpdate, &template, value)
            }
            None => {
                let template = "ownership parent update: owners in {} become ownership roots";
                self.site_on(RtKind::ParentUpdate, template, value)
            }
        };
        let op = RtOpKind::SetParent { owner: value.clone(), parent_place: container };
        self.push(StatementKind::Rt(RtOp { id, kind: op, test: None }));
    }

    /// Ownership bookkeeping (`o`) at the entry of a user destructor for its receiver `recv` (of type `ty`): the
    /// owners in the receiver's fields become ownership roots. The destroyed object may have been partially moved
    /// out, so the update is emitted field by field: the code generator applies an `o` on a field of a destructor's
    /// receiver only if the availability mask passed to the destructor marks the field available (the moved-out
    /// fields of the copy still hold the stale owners of the moved values).
    pub(super) fn receiver_parent_updates(&mut self, recv: Local, ty: TyId) {
        let recv = Place::local(recv);
        if !matches!(self.kind(ty), TyKind::Struct { .. }) {
            return self.parent_update(&recv, ty, None, true);
        }
        for (i, fty) in self.tcx.struct_fields(ty).into_iter().enumerate() {
            self.parent_update(&recv.project(Projection::Field(i as u32)), fty, None, true);
        }
    }

    /// The ownership check (`O`) before moving the value in `value` (of type `ty`) into `dest`: none of the moved
    /// owners may be the container of `dest` or one of its ancestors (book: `hbc/ownership-forest.md`, "The rule").
    /// Not needed if the container is a frame or a global (an ownership root cannot be owned by anything).
    pub(super) fn ownership_check(&mut self, value: &Place, ty: TyId, dest: &Place) {
        if !self.tcx.holds_owners(ty) {
            return;
        }
        if let Some(container) = self.tcx.ownership_container(&self.body.locals, dest) {
            let desc = format!("ownership check: moving an owner into `{}`", self.desc(dest));
            let op = RtOpKind::CheckNotAncestor { owner: value.clone(), destination: container };
            self.rt(RtKind::OwnershipCheck, op, desc);
        }
    }

    /// Ownership check and bookkeeping before the owners in `value` are moved into `dest` by an intrinsic.
    pub(super) fn intrinsic_install(&mut self, value: &Place, dest: &Place) {
        let Some(ty) = self.tcx.place_ty_id(&self.body.locals, value) else { return };
        self.ownership_check(value, ty, dest);
        let container = self.tcx.ownership_container(&self.body.locals, dest);
        let from_heap = self.tcx.ownership_container(&self.body.locals, value).is_some();
        self.parent_update(value, ty, container, from_heap);
    }

    /// Copies a link-holding operand into a temporary of its own (with its own contribution), so that it can be
    /// transferred (moved) into a parameter, a buffer or a replaced place.
    pub(super) fn materialize(&mut self, op: Operand, ty: TyId) -> Operand {
        match op {
            Operand::Copy(p) if self.tcx.has_link(ty) => {
                let t = self.temp(ty);
                self.assign(Place::local(t), Rvalue::Use(Operand::Copy(p)));
                Operand::Move(Place::local(t))
            }
            op => op,
        }
    }
}
