//! The addresses of MIR places, following the representation of the code generator (`passes::llvm::body::places` computes the
//! same addresses as IR).

use super::{Machine, OrFault};
use crate::datastructures::ir::mir::{Local, Place, Projection};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::interpreter::layout::Member;
use crate::interpreter::limits::Run;
use crate::interpreter::memory::{Addr, Fault};
use crate::passes::c_parts::OptRepr;

/// The type of a place: a sized type, or the unsized target of a slice or growable array, or a variant of an enum.
#[derive(Debug, Clone, Copy)]
pub(crate) enum PlaceTy {
    Ty(TyId),
    /// `*s` for a slice `s` of type `slice` stored at `fat`
    SliceTarget { slice: TyId, elem: TyId, fat: Addr },
    /// `*b` for a growable array `b` of type `buffer` whose handle is at `buf`
    BufferTarget { buffer: TyId, elem: TyId, buf: Addr },
    /// variant `vi` of the enum `def` of type `ty` (after `Downcast`); the address is the enum value's
    Variant { ty: TyId, def: DefId, vi: u32 },
}

/// A place evaluated: its address (meaningless for unsized targets) and its type.
#[derive(Debug, Clone, Copy)]
pub(crate) struct PlaceRef {
    pub(crate) addr: Addr,
    pub(crate) ty: PlaceTy,
}

impl PlaceRef {
    /// The type of a sized place.
    pub(crate) fn sized(&self) -> Option<TyId> {
        match self.ty {
            PlaceTy::Ty(t) => Some(t),
            _ => None,
        }
    }
}

/// Whether values of the kind are pointers that a projection dereferences implicitly.
fn is_pointer(k: &TyKind) -> bool {
    matches!(k, TyKind::Link { .. } | TyKind::Owner { .. } | TyKind::Raw { .. })
}

impl<'a> Machine<'a> {
    /// The address and type of a place of the current frame.
    #[inline]
    pub(crate) fn place(&mut self, place: &Place) -> Run<PlaceRef> {
        // the common case: a local itself
        if place.global.is_none() && place.projection.is_empty() {
            let ty = self.frame().body.local(place.local).ty;
            return Ok(PlaceRef { addr: self.local_addr(place.local), ty: PlaceTy::Ty(ty) });
        }
        self.projected_place(place)
    }

    /// The address and type of a global or a projected place.
    fn projected_place(&mut self, place: &Place) -> Run<PlaceRef> {
        let mut p = match place.global {
            Some(g) => PlaceRef { addr: self.global_addr(g)?, ty: PlaceTy::Ty(self.global_ty(g)) },
            None => {
                let ty = self.frame().body.local(place.local).ty;
                PlaceRef { addr: self.local_addr(place.local), ty: PlaceTy::Ty(ty) }
            }
        };
        for proj in &place.projection {
            p = self.project(p, proj)?;
        }
        Ok(p)
    }

    /// The type of the global `def`.
    pub(crate) fn global_ty(&self, def: DefId) -> TyId {
        self.typed.statics.get(&def).map_or(self.typed.common.error, |(t, _)| *t)
    }

    /// The index of an index projection.
    fn index(&mut self, proj: &Projection) -> Run<u64> {
        match proj {
            Projection::Index(l) => self.read_usize(*l),
            Projection::ConstIndex(c) => Ok(*c),
            _ => unreachable!("not an index"),
        }
    }

    /// Faults unless `index` lies below the current length of the slice or growable array at `addr` (of type `ty`,
    /// named `what`). The compiler checks every index before the access (or proves it in bounds), but a check made
    /// before a destructor or another write changed the length would let a native build read or write past the
    /// elements, or into storage the elements left: the interpreter reports that as undefined behaviour.
    fn within_len(&mut self, index: u64, addr: Addr, ty: TyId, what: &str) -> Run<()> {
        let len = self.read_member_u64(addr, ty, Member::Len)?;
        if index < len {
            return Ok(());
        }
        Err(self.fault(Fault(format!("access to element {index} of a {what} of length {len}"))))
    }

    /// The `usize` value of the local `l`.
    pub(crate) fn read_usize(&mut self, l: Local) -> Run<u64> {
        let addr = self.local_addr(l);
        self.mem.read_uint(addr, 8).or_fault(self)
    }

    /// `proj` applied to the target of the link, owner or raw pointer `p` (implicit dereference).
    fn project_through_deref(&mut self, p: PlaceRef, proj: &Projection) -> Run<PlaceRef> {
        let d = self.project(p, &Projection::Deref)?;
        self.project(d, proj)
    }

    /// The place `p` projected by `proj`.
    pub(crate) fn project(&mut self, p: PlaceRef, proj: &Projection) -> Run<PlaceRef> {
        match (proj, p.ty) {
            (Projection::Field(i), PlaceTy::Ty(ty)) => match self.layouts.kind(ty) {
                TyKind::Struct { def, .. } => {
                    let fty = self.layouts.struct_field(*def, *i as usize).unwrap_or(ty);
                    let addr = p.addr.offset_by(self.layouts.field_offset(ty, *i));
                    Ok(PlaceRef { addr, ty: PlaceTy::Ty(fty) })
                }
                k if is_pointer(k) => self.project_through_deref(p, proj),
                _ => Err(self.unsupported("a field of a value that is not a struct")),
            },
            (Projection::Index(_) | Projection::ConstIndex(_), PlaceTy::Ty(ty)) => match self.layouts.kind(ty) {
                TyKind::Array { elem, .. } => {
                    let elem = *elem;
                    let index = self.index(proj)?;
                    let size = self.layouts.size(elem);
                    Ok(PlaceRef { addr: p.addr.offset_by(index.wrapping_mul(size)), ty: PlaceTy::Ty(elem) })
                }
                TyKind::Slice { elem, .. } => {
                    let target = PlaceTy::SliceTarget { slice: ty, elem: *elem, fat: p.addr };
                    self.project(PlaceRef { ty: target, ..p }, proj)
                }
                TyKind::Buffer(elem) => {
                    let target = PlaceTy::BufferTarget { buffer: ty, elem: *elem, buf: p.addr };
                    self.project(PlaceRef { ty: target, ..p }, proj)
                }
                k if is_pointer(k) => self.project_through_deref(p, proj),
                _ => Err(self.unsupported("an index into a value that is not a sequence")),
            },
            (Projection::Index(_) | Projection::ConstIndex(_), PlaceTy::SliceTarget { slice, elem, fat }) => {
                let index = self.index(proj)?;
                self.within_len(index, fat, slice, "slice")?;
                let data = self.read_member_addr(fat, slice, Member::Ptr)?;
                let size = self.layouts.size(elem);
                Ok(PlaceRef { addr: data.offset_by(index.wrapping_mul(size)), ty: PlaceTy::Ty(elem) })
            }
            (Projection::Index(_) | Projection::ConstIndex(_), PlaceTy::BufferTarget { buffer, elem, buf }) => {
                let index = self.index(proj)?;
                self.within_len(index, buf, buffer, "growable array")?;
                let data = self.read_member_addr(buf, buffer, Member::Data)?;
                let size = self.layouts.size(elem);
                Ok(PlaceRef { addr: data.offset_by(index.wrapping_mul(size)), ty: PlaceTy::Ty(elem) })
            }
            (Projection::Deref, PlaceTy::Ty(ty)) => self.deref(p, ty),
            (Projection::Payload, PlaceTy::Ty(ty)) => match self.layouts.kind(ty) {
                TyKind::Optional(inner) => {
                    let inner = *inner;
                    let addr = match self.layouts.opt_repr(inner) {
                        OptRepr::Ptr | OptRepr::Fat => p.addr,
                        OptRepr::Tagged => p.addr.offset_by(self.layouts.member(ty, Member::Val)),
                    };
                    Ok(PlaceRef { addr, ty: PlaceTy::Ty(inner) })
                }
                TyKind::Result { ok, .. } => {
                    let ok = *ok;
                    Ok(PlaceRef { addr: p.addr.offset_by(self.layouts.member(ty, Member::Val)), ty: PlaceTy::Ty(ok) })
                }
                _ => Err(self.unsupported("the payload of a value that is not optional")),
            },
            (Projection::ErrorValue, PlaceTy::Ty(ty)) => match self.layouts.kind(ty) {
                TyKind::Result { err, .. } => {
                    let err = *err;
                    Ok(PlaceRef { addr: p.addr.offset_by(self.layouts.member(ty, Member::E)), ty: PlaceTy::Ty(err) })
                }
                _ => Err(self.unsupported("the error of a value that is not a result")),
            },
            (Projection::Downcast(vi), PlaceTy::Ty(ty)) => match self.layouts.kind(ty) {
                TyKind::Enum { def, .. } => Ok(PlaceRef { ty: PlaceTy::Variant { ty, def: *def, vi: *vi }, ..p }),
                k if is_pointer(k) => self.project_through_deref(p, proj),
                _ => Err(self.unsupported("a variant of a value that is not an enum")),
            },
            (Projection::Field(i), PlaceTy::Variant { ty, def, vi }) => {
                let variant = self.typed.enums.get(&def).and_then(|e| e.variants.get(vi as usize));
                let Some(fty) = variant.and_then(|v| v.fields.get(*i as usize).copied()) else {
                    return Err(self.unsupported("a field of an unknown variant"));
                };
                let addr = p.addr.offset_by(self.layouts.variant_field_offset(ty, vi, *i));
                Ok(PlaceRef { addr, ty: PlaceTy::Ty(fty) })
            }
            _ => Err(self.unsupported("a projection of an unsized place")),
        }
    }

    /// `*p` for a place of the owner, raw pointer, link, slice, growable array or optional type `ty`.
    fn deref(&mut self, p: PlaceRef, ty: TyId) -> Run<PlaceRef> {
        match self.layouts.kind(ty) {
            TyKind::Owner { target, .. } | TyKind::Raw { target, .. } => {
                let target = *target;
                let addr = self.mem.read_addr(p.addr).or_fault(self)?;
                Ok(PlaceRef { addr, ty: PlaceTy::Ty(target) })
            }
            TyKind::Link { target, .. } => {
                let target = *target;
                let addr = self.link_address(ty, p.addr)?;
                Ok(PlaceRef { addr, ty: PlaceTy::Ty(target) })
            }
            TyKind::Slice { elem, .. } => Ok(PlaceRef { ty: PlaceTy::SliceTarget { slice: ty, elem: *elem, fat: p.addr }, ..p }),
            TyKind::Buffer(elem) => Ok(PlaceRef { ty: PlaceTy::BufferTarget { buffer: ty, elem: *elem, buf: p.addr }, ..p }),
            // the dereference of an optional owner or link known to be some
            TyKind::Optional(_) => {
                let payload = self.project(p, &Projection::Payload)?;
                self.project(payload, &Projection::Deref)
            }
            _ => Err(self.unsupported("a dereference of a value that is not a pointer")),
        }
    }

    /// The address of the target of the link-like value of type `ty` (a link, a slice, or an optional of them known
    /// to be `some`) stored at `addr`.
    pub(crate) fn link_address(&mut self, ty: TyId, addr: Addr) -> Run<Addr> {
        if self.layouts.is_thin_link(ty) {
            return self.mem.read_addr(addr).or_fault(self);
        }
        let ty = match self.layouts.kind(ty) {
            TyKind::Optional(inner) => *inner,
            _ => ty,
        };
        self.read_member_addr(addr, ty, Member::Ptr)
    }

    /// The address stored in the member `m` of the aggregate of type `ty` at `addr`.
    pub(crate) fn read_member_addr(&mut self, addr: Addr, ty: TyId, m: Member) -> Run<Addr> {
        let at = addr.offset_by(self.layouts.member(ty, m));
        self.mem.read_addr(at).or_fault(self)
    }

    /// The `u64` stored in the member `m` of the aggregate of type `ty` at `addr`.
    pub(crate) fn read_member_u64(&mut self, addr: Addr, ty: TyId, m: Member) -> Run<u64> {
        let at = addr.offset_by(self.layouts.member(ty, m));
        self.mem.read_uint(at, 8).or_fault(self)
    }

    /// Stores the `u64` `v` into the member `m` of the aggregate of type `ty` at `addr`.
    pub(crate) fn write_member_u64(&mut self, addr: Addr, ty: TyId, m: Member, v: u64) -> Run<()> {
        let at = addr.offset_by(self.layouts.member(ty, m));
        self.mem.write_uint(at, 8, v).or_fault(self)
    }

    /// Dereferences links, owners and raw pointers.
    pub(crate) fn autoderef(&mut self, mut p: PlaceRef) -> Run<PlaceRef> {
        while let PlaceTy::Ty(t) = p.ty {
            if !is_pointer(self.layouts.kind(t)) {
                break;
            }
            p = self.project(p, &Projection::Deref)?;
        }
        Ok(p)
    }

    /// Dereferences links, owners and raw pointers until the place is an array, slice or growable array.
    pub(crate) fn autoderef_to_seq(&mut self, p: PlaceRef) -> Run<PlaceRef> {
        match p.ty {
            PlaceTy::Ty(t) if matches!(self.layouts.kind(t), TyKind::Array { .. } | TyKind::Slice { .. } | TyKind::Buffer(_)) => {
                Ok(p)
            }
            PlaceTy::Ty(_) => self.autoderef(p),
            _ => Ok(p),
        }
    }

    /// The handle of a (possibly linked) growable array: its address, the array type and the element type.
    pub(crate) fn buffer_handle(&mut self, p: PlaceRef) -> Run<(Addr, TyId, TyId)> {
        let p = self.autoderef(p)?;
        match p.ty {
            PlaceTy::BufferTarget { buffer, elem, buf } => Ok((buf, buffer, elem)),
            PlaceTy::Ty(t) => match self.layouts.kind(t) {
                TyKind::Buffer(elem) => Ok((p.addr, t, *elem)),
                _ => Err(self.unsupported("a growable array operation on another value")),
            },
            _ => Err(self.unsupported("a growable array operation on another value")),
        }
    }

    /// The length of an array, slice or growable array place.
    pub(crate) fn len(&mut self, p: PlaceRef) -> Run<u64> {
        let p = self.autoderef(p)?;
        match p.ty {
            PlaceTy::SliceTarget { slice, fat, .. } => self.read_member_u64(fat, slice, Member::Len),
            PlaceTy::BufferTarget { buffer, buf, .. } => self.read_member_u64(buf, buffer, Member::Len),
            PlaceTy::Ty(t) => match self.layouts.kind(t) {
                TyKind::Array { len, .. } => Ok(len.value()),
                TyKind::Slice { .. } | TyKind::Buffer(_) => self.read_member_u64(p.addr, t, Member::Len),
                _ => Err(self.unsupported("the length of a value that is not a sequence")),
            },
            PlaceTy::Variant { .. } => Err(self.unsupported("the length of a variant")),
        }
    }
}
