//! The storage a place names, as far as types and fields tell, and whether two of them may overlap.
//!
//! A place lies in the storage of its base (a local or a global) until its last dereference; from there on it is a
//! part of some value of the type of the pointer's target, which may itself lie anywhere: `(*h).item` is *the field
//! `item` of an `H`*. A [`Storage`] is this value with the path of parts to the place.
//!
//! *Overlap.* The parts of a value form a tree: every part lies in one enclosing part, at one position. So if one
//! storage lies in the other (or is the same), then the smaller one is reached from the larger one's value by a path
//! of parts. Going up from the larger one, the enclosing parts are those on the known path of the smaller one, as
//! long as both paths tell them. [`Storage::may_contain`] compares them: `h.item` and `h.other` never overlap,
//! whichever `H` is meant, and neither does `h.count` the `i64` in an `Item`. Where a path has run out, any enclosing
//! part is possible.
//!
//! Types that differ only in the mutability of pointers count as one (`&?*mut T` converts to `&?*T`, which reads the
//! same storage), and so do all function types and all raw pointers. A place reached through a raw pointer may be any
//! storage; [`super::StorageWrites`] takes care of those.

use crate::datastructures::ir::mir::{Local, LocalDecl, Place, Projection};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::hbc::types::TypeRel;
use crate::passes::mir_build::{PTy, SingleAssignments};

/// Where the value lies that a storage is a part of.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Base {
    Local(Local),
    Global(DefId),
    /// the target of a pointer, or an element of a growable array or a slice
    Behind,
}

/// A step from a value to a part stored inline in it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Step {
    Field(u32),
    /// the payload field of an enum variant
    VariantField(u32, u32),
    /// the payload of an optional, the success value of a result
    Payload,
    ErrorValue,
    /// an element of a fixed array
    Element,
}

/// A part of a value: the type of the value, and the steps to the part, each with the type it leads to.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(super) struct Storage {
    pub base: Base,
    root: TyId,
    path: Vec<(Step, TyId)>,
}

impl Storage {
    /// Some value of the type `ty` behind a pointer.
    pub fn behind(ty: TyId) -> Storage {
        Storage { base: Base::Behind, root: ty, path: Vec::new() }
    }

    /// The storage of `place`, or `None` if its type is not known. If `links` tell that the place is reached through
    /// a local link that is made once, as a link to another place, it is a part of that place. (The link keeps its
    /// target, so this does not depend on when the other place is evaluated: the parts from its last dereference on
    /// are the same.)
    pub fn of(
        rel: &TypeRel,
        locals: &[LocalDecl],
        place: &Place,
        links: Option<&SingleAssignments>,
    ) -> Option<Storage> {
        let place = rel.tcx.explicit_derefs(locals, place);
        let last = place.projection.iter().rposition(|p| *p == Projection::Deref);
        let (mut storage, inside) = match last {
            None => {
                let base = place.global.map_or(Base::Local(place.local), Base::Global);
                let whole = Place { projection: Vec::new(), ..place.clone() };
                (Storage { base, root: rel.place_ty(locals, &whole)?, path: Vec::new() }, 0)
            }
            Some(k) => {
                let made_once = links.filter(|_| k == 0 && place.global.is_none()).and_then(|l| l.link(place.local));
                if let Some((target, _)) = made_once {
                    let mut storage = Storage::of(rel, locals, target, links)?;
                    storage.enter(rel, locals, &place, 1)?;
                    return Some(storage);
                }
                let target = Place { projection: place.projection[..=k].to_vec(), ..place.clone() };
                match rel.tcx.place_ty(locals, &target) {
                    PTy::Ty(ty) => (Storage::behind(ty), k + 1),
                    // the elements: a step to one of them follows, unless the place is all of them
                    PTy::Unsized { elem } => (Storage::behind(elem), k + 2),
                    PTy::Variant { .. } => return None,
                }
            }
        };
        storage.enter(rel, locals, &place, inside)?;
        let known = |t: TyId| !matches!(rel.kind(t), TyKind::Param { .. } | TyKind::Error);
        (known(storage.root) && storage.path.iter().all(|(_, t)| known(*t))).then_some(storage)
    }

    /// Follows the steps of `place` from the one at `from` on, which stay in the storage.
    fn enter(&mut self, rel: &TypeRel, locals: &[LocalDecl], place: &Place, from: usize) -> Option<()> {
        for k in from..place.projection.len() {
            let step = match (&place.projection[k], k.checked_sub(1).map(|i| &place.projection[i])) {
                // (a variant is no part of its own: its fields are parts of the enum)
                (Projection::Downcast(_), _) => continue,
                (Projection::Field(f), Some(Projection::Downcast(v))) => Step::VariantField(*v, *f),
                (Projection::Field(f), _) => Step::Field(*f),
                (Projection::Payload, _) => Step::Payload,
                (Projection::ErrorValue, _) => Step::ErrorValue,
                (Projection::Index(_) | Projection::ConstIndex(_), _) => Step::Element,
                (Projection::Deref, _) => unreachable!("the steps after the last dereference"),
            };
            let part = Place { projection: place.projection[..=k].to_vec(), ..place.clone() };
            self.path.push((step, rel.place_ty(locals, &part)?));
        }
        Some(())
    }

    /// The type of the value after the first `k` steps.
    fn ty(&self, k: usize) -> TyId {
        k.checked_sub(1).map_or(self.root, |i| self.path[i].1)
    }

    /// Whether the two may have storage in common.
    pub fn may_overlap(&self, rel: &TypeRel, other: &Storage) -> bool {
        if self.base != Base::Behind && other.base != Base::Behind {
            let mut steps = self.path.iter().zip(&other.path);
            return self.base == other.base && steps.all(|((a, _), (b, _))| a == b || variants_differ(*a, *b));
        }
        self.may_contain(rel, other) || other.may_contain(rel, self)
    }

    /// Whether `part` may lie in this storage, or be the same.
    fn may_contain(&self, rel: &TypeRel, part: &Storage) -> bool {
        let whole = self.ty(self.path.len());
        // it encloses the value that `part` is a part of (which has nothing around it if it is a variable) ..
        (part.base == Base::Behind && rel.stores_similar(whole, part.root))
            // .. or it is one of the parts on the way to `part`
            || (0..=part.path.len()).any(|k| similar(rel, whole, part.ty(k)) && self.may_be(rel, part, k))
    }

    /// Whether this storage may be the one after the first `k` steps of `other`: the steps before agree, from the
    /// last one on, as far as both paths tell them.
    fn may_be(&self, rel: &TypeRel, other: &Storage, k: usize) -> bool {
        let (mut i, mut j) = (self.path.len(), k);
        while i > 0 && j > 0 {
            let (a, b) = (self.path[i - 1].0, other.path[j - 1].0);
            (i, j) = (i - 1, j - 1);
            if variants_differ(a, b) {
                return true;
            }
            if a != b || !similar(rel, self.ty(i), other.ty(j)) {
                return false;
            }
        }
        // (nothing encloses a variable)
        (i == 0 || other.base == Base::Behind) && (j == 0 || self.base == Base::Behind)
    }
}

/// Whether the steps lead to fields of different variants of an enum, which share their storage.
fn variants_differ(a: Step, b: Step) -> bool {
    matches!((a, b), (Step::VariantField(v, _), Step::VariantField(w, _)) if v != w)
}

/// Whether values of the types are the same storage to a program: the types are equal, except for the mutability of
/// pointers in them, and for the properties of functions and raw pointers.
pub(in crate::passes::hbc) fn similar(rel: &TypeRel, a: TyId, b: TyId) -> bool {
    let (a, b) = (rel.linked_storage(a), rel.linked_storage(b));
    if a == b {
        return true;
    }
    let all = |xs: &[TyId], ys: &[TyId]| xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| similar(rel, *x, *y));
    match (rel.kind(a), rel.kind(b)) {
        (TyKind::Struct { def: d, args: xs }, TyKind::Struct { def: e, args: ys })
        | (TyKind::Enum { def: d, args: xs }, TyKind::Enum { def: e, args: ys }) => d == e && all(xs, ys),
        (TyKind::Array { elem: x, len: n }, TyKind::Array { elem: y, len: m }) => n == m && similar(rel, *x, *y),
        (TyKind::Result { ok: x, err: e }, TyKind::Result { ok: y, err: f }) => all(&[*x, *e], &[*y, *f]),
        (TyKind::Optional(x), TyKind::Optional(y))
        | (TyKind::Buffer(x), TyKind::Buffer(y))
        | (TyKind::Future(x), TyKind::Future(y))
        | (TyKind::Owner { target: x, .. }, TyKind::Owner { target: y, .. })
        | (TyKind::Link { target: x, .. }, TyKind::Link { target: y, .. })
        | (TyKind::Slice { elem: x, .. }, TyKind::Slice { elem: y, .. }) => similar(rel, *x, *y),
        // (an owner's storage may be read as a link: `?*T` converts to `?&T` in place)
        (TyKind::Owner { target: x, .. }, TyKind::Link { target: y, .. })
        | (TyKind::Link { target: x, .. }, TyKind::Owner { target: y, .. }) => similar(rel, *x, *y),
        (TyKind::Fn(_), TyKind::Fn(_)) | (TyKind::Raw { .. }, TyKind::Raw { .. }) => true,
        // (types that are equal only if they are the same)
        (TyKind::Param { .. } | TyKind::Error, _) | (_, TyKind::Param { .. } | TyKind::Error) => true,
        _ => false,
    }
}
