//! Assignments: the values of rvalues, written to their places. An rvalue is computed completely before the
//! destination is written, so reading its operands never sees a part of the destination already written.

use super::{Machine, OrFault, PlaceRef, PlaceTy};
use crate::datastructures::ir::mir::{AggregateKind, ErrorExit, Local, Operand, Place, Projection, Rvalue};
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::interpreter::layout::Member;
use crate::interpreter::layout::ScalarTy;
use crate::interpreter::limits::Run;
use crate::interpreter::memory::{Addr, AllocKind};
use crate::interpreter::values::{Val, convert, truncate};
use crate::passes::hbc::reinterpretation::moved_whole;

impl<'a> Machine<'a> {
    /// `place = rv`, and in an implicit destructor what unpacking its receiver does to the destroyed value.
    pub(crate) fn assign_statement(&mut self, place: &Place, rv: &Rvalue, span: Span) -> Run<()> {
        let vacated = self.vacated_place(rv)?;
        self.assign(place, rv, span)?;
        if let Some((addr, ty)) = vacated {
            self.vacate(addr, ty)?;
        }
        self.receiver_unpacked(rv)
    }

    /// The place in raw memory that `rv` moves a value out of, if there is one, with the type of the value.
    fn vacated_place(&mut self, rv: &Rvalue) -> Run<Option<(Addr, TyId)>> {
        let tcx = self.layouts.cx.tcx();
        let Some(moved) = moved_whole(&tcx, &self.frame().body.locals, rv) else { return Ok(None) };
        let p = self.place(moved)?;
        Ok(p.sized().map(|ty| (p.addr, ty)))
    }

    /// The value of type `ty` at `addr` in raw memory has ended: its place is cleared if links are looked for there
    /// (`statements::vacate` of the native backend).
    pub(crate) fn vacate(&mut self, addr: Addr, ty: TyId) -> Run<()> {
        if self.layouts.cx.looks_for_links_in(ty) {
            let size = self.layouts.size(ty);
            self.mem.zero(addr, size).or_fault(self)?;
        }
        Ok(())
    }

    /// In an implicit destructor, after `rv` if it moves the receiver as a whole: the destroyed value becomes the
    /// empty value, and the destruction is told not to destroy its parts (`c_parts::symbols::UNPACKED_PARAM`).
    fn receiver_unpacked(&mut self, rv: &Rvalue) -> Run<()> {
        let Some(args) = self.frame().destructor else { return Ok(()) };
        if *rv != Rvalue::Use(Operand::Move(Place::local(Local(1)))) {
            return Ok(());
        }
        let size = self.layouts.size(self.frame().body.local(Local(1)).ty);
        self.mem.zero(args.original, size).or_fault(self)?;
        if let Some(d) = &mut self.frames.last_mut().expect("a frame").destructor {
            d.unpacked = true;
        }
        Ok(())
    }

    /// `place = rv`.
    fn assign(&mut self, place: &Place, rv: &Rvalue, span: Span) -> Run<()> {
        let d = self.place(place)?;
        let Some(dty) = d.sized() else { return Err(self.unsupported("an assignment to an unsized place")) };
        if self.layouts.is_zst(dty) {
            return Ok(());
        }
        let v = match rv {
            Rvalue::Use(op) => {
                let (v, from) = self.operand_typed(op, Some(dty))?;
                self.scalar_as(v, from, dty)
            }
            Rvalue::Link { place, .. } => {
                let p = self.place(place)?;
                self.make_link(dty, p)?
            }
            Rvalue::RawAddr { place, .. } => Val::addr(self.raw_addr(place)?),
            Rvalue::Unary(op, a) => self.unary(dty, *op, a, span)?,
            Rvalue::Binary(op, a, b) => self.binary(dty, *op, a, b, Some(span))?,
            Rvalue::UncheckedBinary(op, a, b) => self.binary(dty, *op, a, b, None)?,
            Rvalue::Overflows(op, a, b) => self.overflows(dty, *op, a, b)?,
            Rvalue::Cast(op, to) => {
                let (v, from) = self.operand_typed(op, None)?;
                self.cast(from, *to, v)?
            }
            Rvalue::Some(op) => {
                let inner = match self.layouts.kind(dty) {
                    TyKind::Optional(i) => Some(*i),
                    _ => None,
                };
                let v = self.operand(op, inner)?;
                self.some_value(dty, v)?
            }
            Rvalue::Aggregate(kind, ops) => self.aggregate(dty, kind, ops)?,
            Rvalue::Repeat(op, n) => return self.repeat(d.addr, dty, op, *n),
            Rvalue::New(op) => Val::addr(self.new_object(dty, op)?),
            Rvalue::NewBuffer => self.zero_value(dty),
            Rvalue::SizeOf(t) => Val::Scalar(self.layouts.size(*t)),
            Rvalue::Len(p) => {
                let p = self.place(p)?;
                Val::Scalar(self.len(p)?)
            }
            Rvalue::IsSome(p) => {
                let p = self.place(p)?;
                match p.sized() {
                    Some(t) => Val::bool(self.is_some(t, p.addr)?),
                    None => Val::bool(true),
                }
            }
            Rvalue::SliceOf { place, lo, hi, checked, .. } => self.slice_of(dty, place, lo, hi.as_ref(), *checked, span)?,
            Rvalue::Failure(error, exit) => return self.failure(d.addr, dty, error, *exit),
            Rvalue::Discriminant(p) => self.discriminant(dty, p)?,
        };
        self.write_to_place(place, d.addr, dty, v)
    }

    /// The scalar `v` of type `from` converted to the scalar type of `to` as C converts it on assignment (other
    /// values are unchanged).
    pub(crate) fn scalar_as(&mut self, v: Val, from: Option<TyId>, to: TyId) -> Val {
        let (Val::Scalar(bits), Some(from)) = (&v, from) else { return v };
        match (self.layouts.scalar(from), self.layouts.scalar(to)) {
            (Some(f), Some(t)) if f != t => Val::Scalar(convert(*bits, f, t)),
            _ => v,
        }
    }

    /// The address of a place's storage, as a raw pointer.
    fn raw_addr(&mut self, place: &Place) -> Run<Addr> {
        let p = self.place(place)?;
        match p.ty {
            PlaceTy::Ty(_) | PlaceTy::Variant { .. } => Ok(p.addr),
            PlaceTy::SliceTarget { slice, fat, .. } => self.read_member_addr(fat, slice, Member::Ptr),
            PlaceTy::BufferTarget { buffer, buf, .. } => self.read_member_addr(buf, buffer, Member::Data),
        }
    }

    /// The value of type `dty` (a link, slice, or optional of those) linking to the place `p`.
    pub(crate) fn make_link(&mut self, dty: TyId, p: PlaceRef) -> Run<Val> {
        let target = match self.layouts.kind(dty) {
            TyKind::Optional(i) => *i,
            _ => dty,
        };
        if !matches!(self.layouts.kind(target), TyKind::Slice { .. }) {
            let addr = match p.ty {
                PlaceTy::Ty(_) | PlaceTy::Variant { .. } => p.addr,
                PlaceTy::SliceTarget { slice, fat, .. } => self.read_member_addr(fat, slice, Member::Ptr)?,
                PlaceTy::BufferTarget { buf, .. } => buf,
            };
            return Ok(self.link_value(dty, addr));
        }
        let p = self.autoderef_to_seq(p)?;
        match p.ty {
            PlaceTy::SliceTarget { slice, fat, .. } => self.read(slice, fat),
            PlaceTy::BufferTarget { buffer, buf, .. } => self.buffer_slice(dty, buffer, buf),
            PlaceTy::Ty(t) => match self.layouts.kind(t) {
                TyKind::Array { len, .. } => Ok(self.slice_value(dty, p.addr, len.value())),
                TyKind::Slice { .. } => self.read(t, p.addr),
                TyKind::Buffer(_) => self.buffer_slice(dty, t, p.addr),
                _ => Ok(self.slice_value(dty, p.addr, 1)),
            },
            PlaceTy::Variant { .. } => Ok(self.slice_value(dty, p.addr, 1)),
        }
    }

    /// The slice of type `ty` of all elements of the growable array of type `buffer` whose handle is at `buf`.
    fn buffer_slice(&mut self, ty: TyId, buffer: TyId, buf: Addr) -> Run<Val> {
        let data = self.read_member_addr(buf, buffer, Member::Data)?;
        let len = self.read_member_u64(buf, buffer, Member::Len)?;
        Ok(self.slice_value(ty, data, len))
    }

    /// The struct, array or enum variant value built from `ops`.
    fn aggregate(&mut self, dty: TyId, kind: &AggregateKind, ops: &[Operand]) -> Run<Val> {
        let mut bytes = vec![0u8; self.layouts.size(dty) as usize];
        match kind {
            AggregateKind::Struct(def) => {
                let def = *def;
                for (i, op) in ops.iter().enumerate() {
                    let Some(fty) = self.layouts.struct_field(def, i) else {
                        return Err(self.unsupported("a struct value with too many fields"));
                    };
                    let v = self.operand(op, Some(fty))?;
                    let at = self.layouts.field_offset(dty, i as u32);
                    self.put(&mut bytes, at, fty, &v);
                }
            }
            AggregateKind::Array(_) => {
                let TyKind::Array { elem, .. } = self.layouts.kind(dty) else {
                    return Err(self.unsupported("an array value of another type"));
                };
                let elem = *elem;
                let esize = self.layouts.size(elem);
                for (i, op) in ops.iter().enumerate() {
                    let v = self.operand(op, Some(elem))?;
                    self.put(&mut bytes, esize * i as u64, elem, &v);
                }
            }
            AggregateKind::Variant(vdef) => {
                let Some(parent) = self.program.def(*vdef).parent else { return Err(self.unsupported("a variant without enum")) };
                let Some(sig) = self.typed.enums.get(&parent) else { return Err(self.unsupported("a variant of an unknown enum")) };
                let Some((vi, v)) = sig.variants.iter().enumerate().find(|(_, v)| v.def == *vdef) else {
                    return Err(self.unsupported("an unknown variant"));
                };
                let (disc, fields) = (v.discriminant, v.fields.clone());
                if let Val::Bytes(tagged) = self.enum_with_tag(dty, parent, disc)? {
                    bytes = tagged;
                }
                for (i, op) in ops.iter().enumerate() {
                    let Some(&fty) = fields.get(i) else { return Err(self.unsupported("a variant value with too many fields")) };
                    let value = self.operand(op, Some(fty))?;
                    let at = self.layouts.variant_field_offset(dty, vi as u32, i as u32);
                    self.put(&mut bytes, at, fty, &value);
                }
            }
        }
        Ok(Val::Bytes(bytes))
    }

    /// Stores the value `v` of type `ty` at `offset` of the bytes of an aggregate being built.
    fn put(&mut self, bytes: &mut [u8], offset: u64, ty: TyId, v: &Val) {
        let o = offset as usize;
        match v {
            Val::Scalar(bits) => {
                let size = self.layouts.scalar(ty).map_or(8, |s| s.size) as usize;
                bytes[o..o + size].copy_from_slice(&bits.to_le_bytes()[..size]);
            }
            Val::Bytes(b) => bytes[o..o + b.len()].copy_from_slice(b),
            Val::Zst => {}
        }
    }

    /// `dst = [op; n]`: `n` copies of the value.
    fn repeat(&mut self, dst: Addr, dty: TyId, op: &Operand, n: u64) -> Run<()> {
        let TyKind::Array { elem, .. } = self.layouts.kind(dty) else {
            return Err(self.unsupported("a repetition into a non-array"));
        };
        let elem = *elem;
        let v = self.operand(op, Some(elem))?;
        let esize = self.layouts.size(elem);
        for i in 0..n {
            self.write(dst.offset_by(i * esize), elem, &v)?;
        }
        Ok(())
    }

    /// `new op`: allocates the value on the heap; the result is the owner (of type `dty`, an owner or optional
    /// owner).
    fn new_object(&mut self, dty: TyId, op: &Operand) -> Run<Addr> {
        let owner = match self.layouts.kind(dty) {
            TyKind::Optional(i) => *i,
            _ => dty,
        };
        let TyKind::Owner { target, .. } = self.layouts.kind(owner) else {
            return Err(self.unsupported("`new` into a non-owner"));
        };
        let target = *target;
        let v = self.operand(op, Some(target))?;
        let size = self.layouts.size(target);
        self.check_heap(size)?;
        let object = self.mem.alloc(AllocKind::Heap, size).or_fault(self)?;
        self.enter_object(object, target);
        self.proofs_allocated(object, target);
        self.write(object, target, &v)?;
        Ok(object)
    }

    /// `place[lo..hi]` as the slice of type `dty`, checking `lo <= hi <= len` if `checked`.
    fn slice_of(
        &mut self,
        dty: TyId,
        place: &Place,
        lo: &Operand,
        hi: Option<&Operand>,
        checked: bool,
        span: Span,
    ) -> Run<Val> {
        let p = self.place(place)?;
        let whole = self.make_link(dty, p)?;
        let TyKind::Slice { elem, .. } = self.layouts.kind(dty) else { return Err(self.unsupported("a slice of another type")) };
        let elem = *elem;
        let (ptr, len) = self.slice_parts(dty, &whole);
        let usize_ = self.typed.common.usize;
        let lo = self.operand(lo, Some(usize_))?.bits();
        let hi = match hi {
            Some(h) => self.operand(h, Some(usize_))?.bits(),
            None => len,
        };
        if checked && (lo > hi || hi > len) {
            return Err(self.panic_at("slice out of bounds", span));
        }
        // the element size of the C pointer arithmetic (GNU C counts `void *` in bytes)
        let esize = self.layouts.size(elem).max(1);
        Ok(self.slice_value(dty, ptr.offset_by(lo.wrapping_mul(esize)), hi.wrapping_sub(lo)))
    }

    /// `dst = failure(error)`: the result `dst` (of type `dty`) of a fallible function fails with `error`.
    fn failure(&mut self, dst: Addr, dty: TyId, error: &Operand, exit: ErrorExit) -> Run<()> {
        let e = self.operand(error, None)?;
        let err_at = dst.offset_by(self.layouts.member(dty, Member::Err));
        match self.layouts.cx.carried_error_value(dty) {
            // the error word is the variant id
            None => {
                self.mem.write_uint(err_at, 4, e.bits()).or_fault(self)?;
                self.trace_exit(exit, e.bits() as u32);
                Ok(())
            }
            // the word is 1, the error value is stored next to it (D228); the trace knows it by its key
            Some(error_ty) => {
                self.trace_exit(exit, super::traces::TRACE_VALUE);
                self.mem.write_uint(err_at, 4, 1).or_fault(self)?;
                if self.layouts.is_zst(error_ty) {
                    return Ok(());
                }
                let at = dst.offset_by(self.layouts.member(dty, Member::E));
                self.write(at, error_ty, &e)
            }
        }
    }

    /// `discriminant(p)` as a value of type `dty`: the tag of an enum, the error word of a result, whether an
    /// optional is set.
    fn discriminant(&mut self, dty: TyId, place: &Place) -> Run<Val> {
        let p = self.place(place)?;
        let to = self.layouts.scalar(dty).unwrap_or(ScalarTy::U64);
        let Some(ty) = p.sized() else { return Err(self.unsupported("the discriminant of an unsized place")) };
        let bits = match self.layouts.kind(ty) {
            TyKind::Enum { def, .. } => {
                let def = *def;
                let tag = self.layouts.enum_tag(def);
                let at = p.addr.offset_by(self.layouts.member(ty, Member::Tag));
                convert(self.mem.read_uint(at, tag.size).or_fault(self)?, tag, to)
            }
            TyKind::Result { .. } => {
                let at = p.addr.offset_by(self.layouts.member(ty, Member::Err));
                convert(self.mem.read_uint(at, 4).or_fault(self)?, ScalarTy::U32, to)
            }
            TyKind::Optional(_) => u64::from(self.is_some(ty, p.addr)?),
            _ => {
                let v = self.read(ty, p.addr)?;
                let from = self.layouts.scalar(ty).unwrap_or(ScalarTy::U64);
                convert(v.bits(), from, to)
            }
        };
        Ok(Val::Scalar(truncate(bits, to)))
    }

    /// `place = none`, without dropping (after a move out of it); in a destructor also in the destroyed value.
    pub(crate) fn set_none(&mut self, place: &Place) -> Run<()> {
        let p = self.place(place)?;
        let Some(ty) = p.sized() else { return Ok(()) };
        let none = self.zero_value(ty);
        self.write(p.addr, ty, &none)?;
        if let Some(original) = self.receiver_field_in_original(place)? {
            self.write(original, ty, &none)?;
        }
        Ok(())
    }

    /// In an implicit destructor, the address of the field `place` of the receiver (a copy) in the destroyed value
    /// itself; `None` elsewhere and for other places.
    fn receiver_field_in_original(&mut self, place: &Place) -> Run<Option<Addr>> {
        let Some(args) = self.frame().destructor else { return Ok(None) };
        let fields_only = place.projection.iter().all(|p| matches!(p, Projection::Field(_)));
        if place.global.is_some() || place.local != Local(1) || place.projection.is_empty() || !fields_only {
            return Ok(None);
        }
        let ty = self.frame().body.local(Local(1)).ty;
        let mut at = PlaceRef { addr: args.original, ty: PlaceTy::Ty(ty) };
        for proj in &place.projection {
            at = self.project(at, proj)?;
        }
        Ok(Some(at.addr))
    }
}
