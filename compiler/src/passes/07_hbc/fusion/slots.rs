//! Slots: the places whose link values count fusion follows, and which writes may change them.
//!
//! A *slot* is a place that holds exactly one link as a single machine word: its type is a link or an optional
//! link. Slots are written with explicit dereferences and without the trailing `Payload` of an optional link (the
//! optional and its payload are the same word), so that equal slots are equal places.
//!
//! - A **local slot** lies in a local variable: fields and payloads of structs and optionals, no dereference.
//! - A **memory slot** is reached through links, owners or growable arrays (it contains a `Deref`). A slot behind
//!   two or more dereferences is *deep*: where it lies depends on pointers stored in memory.
//!
//! Places through raw pointers, shared-mutable storage, enum variants, inline arrays and globals are no slots: the
//! analysis does not follow the links stored there.
//!
//! A slot is a *name* for storage: which storage it is depends on the pointers and indices on the way to it. A write
//! that may change one of them ends what is known under the name ([`Slots::renamed_by_write`]), also for the slot
//! that is written itself ([`Slots::keeps_name`]).
//!
//! A place reached through a *fixed pointer* is named by the pointer's target: `p = &mut this.tail` makes `*p` the
//! slot `(*this).tail` ([`fixed_pointers`]), so that a link read through `p` is known to be the link stored there.

use crate::datastructures::ir::mir::{Body, Local, Operand, Place, Projection, Rvalue, StatementKind};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::hbc::types::{TypeRel, part_at_fields};
use crate::passes::mir_build::{PTy, effect_of, mentions_of_terminator};
use crate::utils::fx_hash::{FxHashMap, FxHashSet};

/// A normalized place holding one link (see the module documentation).
pub(crate) type Slot = Place;

/// The link paths of a value: the projections (fields and payloads) leading to each link stored in it.
pub(crate) type LinkPaths = Vec<Vec<Projection>>;

/// What a write stores, as far as the slots it may change are concerned.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Stored {
    /// a number, a boolean, a character: no slot changes
    Scalar,
    /// a link to a value of the type (`None`: of an unknown type)
    Link(Option<TyId>),
    /// another pointer (an owner, a growable-array handle): it may redirect deep slots
    Pointer,
    /// anything else: it may contain links and pointers
    Aggregate,
}

/// The storage a write goes to.
struct Written {
    /// the written place, by its normal name
    place: Place,
    stored: Stored,
    /// the place lies in a local that the write names
    direct: bool,
    /// the write may change storage that other places name too
    in_memory: bool,
    /// the write goes to a global, through a raw pointer or to a place of unknown shape: it may hit anything exposed
    wild: bool,
}

/// The slots of one body.
pub(crate) struct Slots<'a> {
    pub rel: &'a TypeRel<'a>,
    pub body: &'a Body,
    /// the locals some link, slice or raw pointer of the body points into: they may change through memory
    addressed: FxHashSet<Local>,
    /// the addressed locals whose address may be known outside the body's own statements: callees may change them
    escaped: FxHashSet<Local>,
    /// the locals that hold one pointer for the whole body, with the place it points to ([`fixed_pointers`])
    fixed: FxHashMap<Local, Place>,
}

impl<'a> Slots<'a> {
    pub fn new(rel: &'a TypeRel<'a>, body: &'a Body) -> Slots<'a> {
        let pointers = pointers_into_locals(rel, body);
        let addressed: FxHashSet<Local> = pointers.iter().map(|(_, target)| *target).collect();
        let escaped = pointers.iter().filter(|(holder, _)| !confined(rel, body, *holder)).map(|(_, target)| *target);
        let fixed = fixed_pointers(rel, body, &addressed);
        Slots { rel, body, escaped: escaped.collect(), addressed, fixed }
    }

    /// The place with explicit dereferences, named through the target of a fixed pointer where it starts at one.
    pub fn normal(&self, place: &Place) -> Place {
        let place = self.rel.tcx.explicit_derefs(&self.body.locals, place);
        match self.fixed.get(&place.local) {
            Some(target) if place.global.is_none() && place.projection.first() == Some(&Projection::Deref) => {
                target.project_all(&place.projection[1..])
            }
            _ => place,
        }
    }

    pub fn ty(&self, place: &Place) -> Option<TyId> {
        self.rel.place_ty(&self.body.locals, place)
    }

    /// The type a link type or optional link type points to; `None` for every other type.
    pub fn thin_link(&self, ty: TyId) -> Option<TyId> {
        let inner = match self.rel.kind(ty) {
            TyKind::Optional(inner) => *inner,
            _ => ty,
        };
        match self.rel.kind(inner) {
            TyKind::Link { target, .. } => Some(*target),
            _ => None,
        }
    }

    /// The slot of `place`, if it is one.
    pub fn slot(&self, place: &Place) -> Option<Slot> {
        if place.global.is_some() {
            return None;
        }
        self.thin_link(self.ty(place)?)?;
        let mut slot = self.normal(place);
        while slot.projection.last() == Some(&Projection::Payload) {
            slot.projection.pop();
        }
        // a `Payload` that is not that of an optional link (the success value of a fallible call) stays a place of
        // its own, which is not followed
        (self.thin_link(self.ty(&slot)?).is_some() && self.followed(&slot)).then_some(slot)
    }

    /// Whether every projection of the (explicitly dereferenced) place is one the analysis follows.
    fn followed(&self, place: &Place) -> bool {
        let tcx = self.rel.tcx;
        let mut t = PTy::Ty(tcx.base_ty(&self.body.locals, place));
        for p in &place.projection {
            let ok = match (p, t) {
                (Projection::Field(_), PTy::Ty(ty)) => matches!(self.rel.kind(ty), TyKind::Struct { .. }),
                (Projection::Payload, PTy::Ty(ty)) => matches!(self.rel.kind(ty), TyKind::Optional(_)),
                (Projection::Deref, PTy::Ty(ty)) => {
                    let pointer = match self.rel.kind(ty) {
                        TyKind::Optional(inner) => *inner,
                        _ => ty,
                    };
                    matches!(
                        self.rel.kind(pointer),
                        TyKind::Link { .. } | TyKind::Owner { .. } | TyKind::Buffer(_)
                    )
                }
                (Projection::Index(_) | Projection::ConstIndex(_), PTy::Unsized { .. }) => true,
                _ => false,
            };
            if !ok {
                return false;
            }
            t = tcx.project_ty(t, p);
            // the storage of shared-mutable values may change under other threads
            if matches!(t, PTy::Ty(ty) if matches!(self.rel.kind(ty), TyKind::Sync { .. })) {
                return false;
            }
        }
        true
    }

    /// The link paths of a value of type `ty`; `None` if it stores a link no path of fields and payloads leads to
    /// (in an enum variant, an array element, a slice).
    pub fn link_paths(&self, ty: TyId) -> Option<LinkPaths> {
        if self.thin_link(ty).is_some() {
            return Some(vec![Vec::new()]);
        }
        if !self.rel.tcx.has_link(ty) {
            return Some(Vec::new());
        }
        let (step, parts): (fn(u32) -> Projection, Vec<TyId>) = match self.rel.kind(ty) {
            TyKind::Struct { .. } => (Projection::Field, self.rel.tcx.struct_fields(ty)),
            TyKind::Optional(inner) => (|_| Projection::Payload, vec![*inner]),
            _ => return None,
        };
        let mut out = Vec::new();
        for (i, part) in parts.into_iter().enumerate() {
            for mut path in self.link_paths(part)? {
                path.insert(0, step(i as u32));
                out.push(path);
            }
        }
        Some(out)
    }

    /// Whether the slot is reached through memory.
    pub fn in_memory(slot: &Slot) -> bool {
        slot.has_explicit_deref()
    }

    /// Whether some link, slice or raw pointer of the body points into the local.
    pub fn addressed(&self, l: Local) -> bool {
        self.addressed.contains(&l)
    }

    /// Whether the slot may change without a statement naming it: through a link, or in a callee.
    pub fn exposed(&self, slot: &Slot) -> bool {
        Self::in_memory(slot) || self.addressed.contains(&slot.local)
    }

    /// Whether code outside the body (a callee, a destructor) may change the slot.
    pub fn reachable_from_outside(&self, slot: &Slot) -> bool {
        Self::in_memory(slot) || self.escaped.contains(&slot.local)
    }

    fn deep(slot: &Slot) -> bool {
        slot.projection.iter().filter(|p| matches!(p, Projection::Deref)).count() > 1
    }

    /// The part of the place that lies in its base local: the projections before the first dereference.
    fn in_local(place: &Place) -> Place {
        let end = place.projection.iter().position(|p| matches!(p, Projection::Deref));
        Place { local: place.local, projection: place.projection[..end.unwrap_or(place.projection.len())].to_vec(), global: None }
    }

    /// Whether the slot is the local `l`, lies in it, or is found through it (as a pointer or an index).
    pub fn depends_on(slot: &Slot, l: Local) -> bool {
        slot.local == l || slot.projection.contains(&Projection::Index(l))
    }

    /// Whether the slot is part of the storage of the (explicitly dereferenced) place: it is the place or a field
    /// or payload in it. A slot reached *through* a pointer stored in the place is not: it stays where it is when
    /// the pointer is moved or its variable ends, and keeps its name until that variable is written again.
    pub fn lies_in(slot: &Slot, place: &Place) -> bool {
        slot.starts_with(place) && !slot.projection[place.projection.len()..].contains(&Projection::Deref)
    }

    /// The type of the object the place lies in after its last dereference, and the projections from there.
    fn object<'p>(&self, place: &'p Place) -> Option<(TyId, &'p [Projection])> {
        self.rel.object_of(&self.body.locals, place)
    }

    /// Whether two (explicitly dereferenced) places reached through memory may overlap, by their types: they lie in
    /// objects of which one may contain the other, and their paths in the same object do not part at a field.
    fn memory_overlap(&self, a: &Place, b: &Place) -> bool {
        let (Some((ta, pa)), Some((tb, pb))) = (self.object(a), self.object(b)) else { return true };
        if ta != tb {
            return self.rel.inline_in(ta, tb) || self.rel.inline_in(tb, ta);
        }
        !part_at_fields(pa, pb)
    }

    /// Whether the (explicitly dereferenced) place and the slot may share storage.
    pub fn may_alias(&self, place: &Place, slot: &Slot) -> bool {
        // a local is reached through memory only by a link to it or to a part of it
        let reaches = |memory: &Place, local: Local| {
            self.addressed.contains(&local)
                && self.object(memory).is_none_or(|(t, _)| {
                    let ty = self.body.local(local).ty;
                    t == ty || self.rel.inline_in(t, ty)
                })
        };
        match (place.has_explicit_deref(), Self::in_memory(slot)) {
            (false, false) => place.global.is_none() && place.may_overlap(slot),
            (true, false) => reaches(place, slot.local),
            (false, true) => place.global.is_some() || reaches(slot, place.local),
            (true, true) => self.memory_overlap(place, slot),
        }
    }

    /// Whether the memory slot may lie in a heap root of one of the types `roots`: some object on the way to it
    /// (the target of one of its dereferences) can be stored in such a root.
    pub fn may_lie_in_roots(&self, slot: &Slot, roots: &crate::passes::hbc::types::TySet) -> bool {
        let tcx = self.rel.tcx;
        let mut t = PTy::Ty(tcx.base_ty(&self.body.locals, slot));
        for p in &slot.projection {
            t = tcx.project_ty(t, p);
            if matches!(p, Projection::Deref) {
                let inside = match t {
                    PTy::Ty(object) | PTy::Unsized { elem: object } => self.rel.containers(object).intersects(roots),
                    PTy::Variant { .. } => true,
                };
                if inside {
                    return true;
                }
            }
        }
        false
    }

    fn stored(&self, ty: Option<TyId>) -> Stored {
        let Some(ty) = ty else { return Stored::Aggregate };
        if self.thin_link(ty).is_some() {
            return Stored::Link(self.thin_link(ty).filter(|t| !matches!(self.rel.kind(*t), TyKind::Param { .. })));
        }
        let inner = match self.rel.kind(ty) {
            TyKind::Optional(inner) => *inner,
            _ => ty,
        };
        match self.rel.kind(inner) {
            TyKind::Unit | TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) if inner == ty => Stored::Scalar,
            TyKind::Owner { .. } | TyKind::Fn(_) => Stored::Pointer,
            _ => Stored::Aggregate,
        }
    }

    /// The test "may a write to `dest` change the slot?": the link it holds, or where it lies.
    pub fn changed_by_write(&self, dest: &Place) -> impl Fn(&Slot) -> bool + '_ {
        let written = self.written(dest);
        let renamed = self.renamed_by_write(dest);
        move |slot: &Slot| {
            let in_written_local = written.direct
                && slot.local == written.place.local
                && Self::in_local(slot).may_overlap(&written.place);
            renamed(slot)
                || in_written_local
                || match written.stored {
                    Stored::Scalar | Stored::Pointer => false,
                    _ if written.wild => self.exposed(slot),
                    Stored::Link(target) => {
                        let same_target = match (target, self.ty(slot).and_then(|t| self.thin_link(t))) {
                            (Some(a), Some(b)) => a == b,
                            _ => true,
                        };
                        written.in_memory && same_target && self.may_alias(&written.place, slot)
                    }
                    Stored::Aggregate => written.in_memory && self.exposed(slot),
                }
        }
    }

    /// The test "may a write to `dest` change where the slot lies?": the slot is found through a pointer or an index
    /// that the write may replace. Such a slot names other storage afterwards, whatever link is stored: it does not
    /// hold the stored link like a slot that is the written storage.
    ///
    /// The pointers on the way to a slot are the one in its local, and for a deep slot others stored in memory. The
    /// latter count as replaced by every write that other places may name too, unless it stores a number.
    pub fn renamed_by_write(&self, dest: &Place) -> impl Fn(&Slot) -> bool + '_ {
        let written = self.written(dest);
        move |slot: &Slot| {
            let through_local = match written.direct {
                true => slot.local == written.place.local && Self::in_local(slot).may_overlap(&written.place),
                false => written.stored != Stored::Scalar && self.may_write_local(&written, slot.local),
            };
            let through_memory = written.in_memory && written.stored != Stored::Scalar && Self::deep(slot);
            Self::in_memory(slot) && (through_local || through_memory)
                || slot.projection.iter().any(|p| match p {
                    Projection::Index(l) if written.direct => *l == written.place.local,
                    Projection::Index(l) => self.may_write_local(&written, *l),
                    _ => false,
                })
        }
    }

    /// Whether `dest` names the storage it is about to be written to also after the write: no pointer and no index
    /// on the way to it may be the written storage. Otherwise the write may replace the pointer it goes through
    /// (`a.prev?!.prev = x` where `a.prev` links to `a`), and `dest` names other storage afterwards.
    pub fn keeps_name(&self, dest: &Place) -> bool {
        let written = self.written(dest);
        written.direct
            || !written.wild
                && written.place.projection.iter().enumerate().all(|(i, p)| match p {
                    Projection::Deref => {
                        let pointer = Place { projection: written.place.projection[..i].to_vec(), ..written.place.clone() };
                        !self.may_alias(&written.place, &pointer)
                    }
                    Projection::Index(l) => !self.may_write_local(&written, *l),
                    _ => true,
                })
    }

    fn written(&self, dest: &Place) -> Written {
        let place = self.normal(dest);
        let direct = place.global.is_none() && !place.has_explicit_deref();
        Written {
            stored: self.stored(self.ty(dest)),
            direct,
            in_memory: !direct || self.addressed.contains(&place.local),
            wild: place.global.is_some()
                || (place.has_explicit_deref() && (self.object(&place).is_none() || self.through_raw(&place))),
            place,
        }
    }

    /// Whether a write that does not name the local `l` may change its value, through a link to it.
    fn may_write_local(&self, written: &Written, l: Local) -> bool {
        self.addressed.contains(&l) && (written.wild || self.may_alias(&written.place, &Place::local(l)))
    }

    /// Whether the place dereferences a raw pointer.
    fn through_raw(&self, place: &Place) -> bool {
        self.rel.through_raw(&self.body.locals, place)
    }
}

/// The locals that hold the same pointer whenever they are read, with the place it points to: a local assigned
/// once, by `p = &place`, where `place` is a field (of a field ..) of the target of a link parameter that the body
/// never assigns. The address of such a place does not depend on anything the body can change, so every
/// execution of the assignment stores the same pointer.
fn fixed_pointers(rel: &TypeRel, body: &Body, addressed: &FxHashSet<Local>) -> FxHashMap<Local, Place> {
    let in_local = |place: &Place| place.global.is_none() && !rel.tcx.through_pointer(&body.locals, place);
    // the locals whose value changes other than by one assignment of a link to a place
    let mut varying: FxHashSet<Local> = addressed.clone();
    let mut links: FxHashMap<Local, Vec<&Place>> = FxHashMap::default();
    for bb in &body.blocks {
        for st in &bb.statements {
            match &st.kind {
                StatementKind::Assign(dest, rv) => match (dest.whole_local(), rv) {
                    (Some(l), Rvalue::Link { place, .. }) => links.entry(l).or_default().push(place),
                    _ if in_local(dest) => _ = varying.insert(dest.local),
                    _ => {}
                },
                StatementKind::SetNone(place) if in_local(place) => _ = varying.insert(place.local),
                StatementKind::Rt(op) => {
                    varying.extend(op.test.iter().filter(|result| in_local(result)).map(|result| result.local));
                }
                _ => {}
            }
        }
        if let crate::datastructures::ir::mir::TerminatorKind::Call { destination, .. } = &bb.terminator.kind
            && in_local(destination)
        {
            varying.insert(destination.local);
        }
    }
    let parameter = |l: Local| {
        body.args().any(|a| a == l)
            && !varying.contains(&l)
            && !links.contains_key(&l)
            && matches!(rel.kind(body.local(l).ty), TyKind::Link { .. })
    };
    let mut out = FxHashMap::default();
    for (holder, places) in &links {
        let holder = *holder;
        let [place] = places.as_slice() else { continue };
        let target = rel.tcx.explicit_derefs(&body.locals, place);
        let fields = target.projection.iter().skip(1).all(|p| matches!(p, Projection::Field(_) | Projection::Payload));
        let stable = target.global.is_none() && target.projection.first() == Some(&Projection::Deref) && fields;
        if stable && parameter(target.local) && !varying.contains(&holder) && !body.args().any(|a| a == holder) {
            out.insert(holder, target);
        }
    }
    out
}

/// The pointers the body creates into its own locals: `(holder, target)` for every `holder = &target..` (a link, a
/// slice or a raw address of a place in the storage of the local `target`). `None` as holder: the pointer is not
/// stored into a whole local.
fn pointers_into_locals(rel: &TypeRel, body: &Body) -> Vec<(Option<Local>, Local)> {
    // a pointer to a place behind another pointer does not point into the local holding that pointer
    let in_local = |place: &Place| place.global.is_none() && !rel.tcx.through_pointer(&body.locals, place);
    let statements = body.blocks.iter().flat_map(|bb| &bb.statements);
    statements
        .filter_map(|st| match &st.kind {
            StatementKind::Assign(
                holder,
                Rvalue::Link { place, .. } | Rvalue::RawAddr { place, .. } | Rvalue::SliceOf { place, .. },
            ) if in_local(place) => Some((holder.whole_local(), place.local)),
            _ => None,
        })
        .collect()
}

/// Whether the pointer held by the local `holder` stays in the body: the local is only ever dereferenced in place
/// (to read or write its target), assigned, destroyed and ended. It is never copied, moved, passed to a call,
/// reborrowed or named by a runtime operation, so no other code learns the address it holds.
fn confined(rel: &TypeRel, body: &Body, holder: Option<Local>) -> bool {
    let Some(holder) = holder else { return false };
    let through = |place: &Place| {
        place.local != holder
            || place.global.is_some()
            || rel.tcx.explicit_derefs(&body.locals, place).projection.first() == Some(&Projection::Deref)
    };
    let operand = |op: &Operand| op.place().is_none_or(through);
    let statement = |st: &StatementKind| match st {
        StatementKind::Assign(dest, rv) => {
            let reads = match rv {
                Rvalue::Link { place, .. } | Rvalue::RawAddr { place, .. } | Rvalue::SliceOf { place, .. } => {
                    place.local != holder || place.global.is_some()
                }
                _ => rv.place().is_none_or(through),
            };
            (dest.whole_local() == Some(holder) || through(dest)) && reads && rv.operands().into_iter().all(operand)
        }
        StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop => true,
        StatementKind::DestroyGroup { places, partial, .. } => {
            partial.is_empty() && places.iter().all(|p| p.whole_local() == Some(holder) || through(p))
        }
        other => {
            let (used, defined) = effect_of(other);
            !used.contains(&holder) && !defined.contains(&holder)
        }
    };
    body.blocks.iter().all(|bb| {
        bb.statements.iter().all(|st| statement(&st.kind)) && !mentions_of_terminator(&bb.terminator).contains(&holder)
    })
}
