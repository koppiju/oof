//! Assignments with their bookkeeping: link counts (`l`) of copied links, ownership parents (`o`) of stored
//! owners, and the ownership checks (`O`) before owners are moved into heap objects.

use super::Builder;
use super::guards::GuardAccess;
use crate::datastructures::ir::mir::{
    AggregateKind, Callee, Local, Operand, Origin, Place, Projection, RETURN_PLACE, RtKind, RtOp, RtOpKind, Rvalue, Statement,
    StatementKind, TerminatorKind,
};
use crate::datastructures::types::ty::{TyId, TyKind};

/// Nested structs and arrays are searched this deep for stored links; a value nested deeper is counted as a whole.
const MAX_LINK_PATH_DEPTH: u32 = 8;
/// Arrays up to this length are searched for stored links element by element; a longer one is counted as a whole.
const MAX_LINK_PATH_ELEMS: u64 = 64;

/// `base` extended by the relative projections `rel`.
fn extend(base: &Place, rel: &[Projection]) -> Place {
    let mut p = base.clone();
    p.projection.extend(rel.iter().cloned());
    p
}

impl Builder<'_, '_> {
    /// Relative paths of the places whose retains count every link stored (by value) in a value of type `ty`: the
    /// links themselves where the type names them, and the whole of a part whose links only the retain of the part
    /// finds (an enum, an inline optional, an array longer than [`MAX_LINK_PATH_ELEMS`], a value nested deeper than
    /// [`MAX_LINK_PATH_DEPTH`]). The paths are disjoint and cover every link of the value: a link that no path
    /// reaches would be copied without being counted.
    fn link_paths(&self, ty: TyId) -> Vec<Vec<Projection>> {
        let mut out = Vec::new();
        if self.tcx.has_link(ty) {
            self.collect_link_paths(ty, &mut vec![], &mut out, 0);
        }
        out
    }

    /// Appends the paths of [`Self::link_paths`] for the part of type `ty` at `prefix`, which stores a link.
    fn collect_link_paths(&self, ty: TyId, prefix: &mut Vec<Projection>, out: &mut Vec<Vec<Projection>>, depth: u32) {
        let mut parts: Vec<(Projection, TyId)> = match self.kind(ty) {
            _ if depth > MAX_LINK_PATH_DEPTH => vec![],
            TyKind::Struct { .. } => {
                let fields = self.tcx.struct_fields(ty).into_iter().enumerate();
                fields.map(|(i, f)| (Projection::Field(i as u32), f)).collect()
            }
            TyKind::Array { elem, len } if len.value() <= MAX_LINK_PATH_ELEMS => {
                (0..len.value()).map(|i| (Projection::ConstIndex(i), *elem)).collect()
            }
            // a link; or a part that is counted as a whole: the retain of the code generator walks the value and
            // counts the links it holds (those of the variant held, of every element)
            _ => vec![],
        };
        parts.retain(|(_, t)| self.tcx.has_link(*t));
        if parts.is_empty() {
            out.push(prefix.clone());
            return;
        }
        for (proj, t) in parts {
            prefix.push(proj);
            self.collect_link_paths(t, prefix, out, depth + 1);
            prefix.pop();
        }
    }

    /// The parts of `dest` that hold a copy of a value with links after `dest = rv`: the place that every such
    /// operand is copied to. The links stored in these parts exist once more than before.
    fn copied_parts(&self, dest: &Place, rv: &Rvalue) -> Vec<Place> {
        let copied = |op: &Operand| self.stores_copied_link(op);
        match rv {
            // the payload of an optional and the error of a failure are counted through the whole value
            Rvalue::Use(op) | Rvalue::Some(op) | Rvalue::Cast(op, _) | Rvalue::Failure(op, _) if copied(op) => {
                vec![dest.clone()]
            }
            Rvalue::New(op) if copied(op) => vec![dest.project(Projection::Deref)],
            Rvalue::Repeat(op, n) if copied(op) && *n <= MAX_LINK_PATH_ELEMS => {
                (0..*n).map(|k| dest.project(Projection::ConstIndex(k))).collect()
            }
            Rvalue::Repeat(op, _) if copied(op) => vec![dest.clone()],
            Rvalue::Aggregate(kind, ops) => {
                let part = |i: usize| match kind {
                    AggregateKind::Struct(_) => Some(dest.project(Projection::Field(i as u32))),
                    AggregateKind::Array(_) => Some(dest.project(Projection::ConstIndex(i as u64))),
                    AggregateKind::Variant(v) => {
                        let (_, variant, _, _) = self.variant_info(*v)?;
                        Some(dest.project(Projection::Downcast(variant)).project(Projection::Field(i as u32)))
                    }
                };
                ops.iter().enumerate().filter(|(_, op)| copied(op)).filter_map(|(i, _)| part(i)).collect()
            }
            // a moved operand keeps the count it has (that of one element, see `repeated`); a constant or a value
            // without links has none
            Rvalue::Use(_) | Rvalue::Some(_) | Rvalue::Cast(..) | Rvalue::Failure(..) | Rvalue::New(_) | Rvalue::Repeat(..) => {
                vec![]
            }
            // values that store none of their operands
            Rvalue::Link { .. }
            | Rvalue::SliceOf { .. }
            | Rvalue::RawAddr { .. }
            | Rvalue::Unary(..)
            | Rvalue::Binary(..)
            | Rvalue::UncheckedBinary(..)
            | Rvalue::Overflows(..)
            | Rvalue::NewBuffer
            | Rvalue::Len(_)
            | Rvalue::IsSome(_)
            | Rvalue::Discriminant(_)
            | Rvalue::SizeOf(_) => vec![],
        }
    }

    /// The places that hold a new link after `dest = rv`, or a part whose retain counts the new links in it: the
    /// link that `rv` creates, and the links in every part that `rv` copies ([`Self::copied_parts`]). Each needs a
    /// retain. This is the one place that decides which copies count: a moved operand keeps the count it has.
    fn copied_links(&self, dest: &Place, rv: &Rvalue) -> Vec<Place> {
        if matches!(rv, Rvalue::Link { .. } | Rvalue::SliceOf { .. }) {
            return vec![dest.clone()];
        }
        let mut retains = Vec::new();
        for part in self.copied_parts(dest, rv) {
            if let Some(ty) = self.tcx.place_ty_id(&self.body.locals, &part) {
                retains.extend(self.link_paths(ty).iter().map(|rel| extend(&part, rel)));
            }
        }
        retains
    }

    /// The first place of the lowered body where a copied link is not counted, if there is one: an assignment that
    /// is not followed by the retains of [`Self::copied_links`], or a call that receives a copied value that stores
    /// a link (a parameter releases its links when it ends, so an argument is a counted copy of its own, see
    /// [`Self::materialize`]). Lowering checks every body: a copy that is not counted lets its target be destroyed
    /// while it lives.
    pub(super) fn uncounted_copy(&self) -> Option<Origin> {
        self.body.blocks.iter().find_map(|block| {
            let assigned = block.statements.iter().enumerate().find_map(|(i, st)| match &st.kind {
                StatementKind::Assign(dest, rv)
                    if self.repeats_moved_link(rv) || !self.retains_follow(dest, rv, &block.statements[i + 1..]) =>
                {
                    Some(st.origin)
                }
                _ => None,
            });
            let passed = match &block.terminator.kind {
                TerminatorKind::Call { callee: Callee::Fn(_) | Callee::Indirect(_), args, .. }
                    if args.iter().any(|op| self.stores_copied_link(op)) =>
                {
                    Some(block.terminator.origin)
                }
                _ => None,
            };
            assigned.or(passed)
        })
    }

    /// Whether `rv` moves a value that stores a link into more or less than one element: its one count does not fit them.
    fn repeats_moved_link(&self, rv: &Rvalue) -> bool {
        let Rvalue::Repeat(Operand::Move(p), count) = rv else { return false };
        *count != 1 && self.stores_link(p)
    }

    /// Whether the statements `rest` after `dest = rv` start with the retains of the links that `rv` copies.
    fn retains_follow(&self, dest: &Place, rv: &Rvalue, rest: &[Statement]) -> bool {
        let mut retained = rest.iter().filter_map(|st| match &st.kind {
            StatementKind::Rt(RtOp { kind: RtOpKind::Expose { .. }, .. }) => None,
            StatementKind::Rt(RtOp { kind: RtOpKind::Retain { link }, .. }) => Some(Some(link)),
            _ => Some(None),
        });
        self.copied_links(dest, rv).iter().all(|p| retained.next() == Some(Some(p)))
    }

    /// Whether `op` copies a value that stores a link.
    fn stores_copied_link(&self, op: &Operand) -> bool {
        match op {
            Operand::Copy(p) => self.stores_link(p),
            Operand::Move(_) | Operand::Const(_) => false,
        }
    }

    /// Whether the value in `p` stores a link.
    fn stores_link(&self, p: &Place) -> bool {
        self.tcx.place_ty_id(&self.body.locals, p).is_some_and(|t| self.tcx.has_link(t))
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
        let retains = self.copied_links(&dest, &rv);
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
