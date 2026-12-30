//! Operands, constants, and the values of links, slices and optionals; the static storage of globals, string
//! literals and functions.

use super::{Machine, OrFault, PlaceTy};
use crate::datastructures::ir::mir::{Const, Operand, Place};
use crate::datastructures::types::def::{DefId, DefKind};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::interpreter::layout::Member;
use crate::interpreter::layout::Class;
use crate::interpreter::limits::Run;
use crate::interpreter::memory::{Addr, AllocKind};
use crate::interpreter::values::{Val, float_bits, truncate};
use crate::passes::c_parts::OptRepr;

impl<'a> Machine<'a> {
    /// The value of type `ty` at `addr`.
    pub(crate) fn read(&mut self, ty: TyId, addr: Addr) -> Run<Val> {
        if let Some(s) = self.layouts.scalar(ty) {
            return self.mem.read_uint(addr, s.size).map(Val::Scalar).or_fault(self);
        }
        let size = self.layouts.size(ty);
        if size == 0 {
            return Ok(Val::Zst);
        }
        self.mem.read(addr, size).map(|b| Val::Bytes(b.to_vec())).or_fault(self)
    }

    /// Stores the value `v` of type `ty` at `addr`. An audited run records the links the value holds
    /// ([`Self::links_stored`]): every caller stores a value that lives at `addr` from now on.
    pub(crate) fn write(&mut self, addr: Addr, ty: TyId, v: &Val) -> Run<()> {
        self.write_bytes(addr, ty, v)?;
        self.links_stored(addr, ty)
    }

    /// Writes the bytes of the value `v` of type `ty` at `addr`, for a copy that is no value of its own to the
    /// audit of the link counts: a value read through a raw pointer, or the scratch copy of a check.
    pub(crate) fn write_bytes(&mut self, addr: Addr, ty: TyId, v: &Val) -> Run<()> {
        match v {
            Val::Zst => Ok(()),
            Val::Scalar(bits) => {
                let size = self.layouts.scalar(ty).map_or(8, |s| s.size);
                self.mem.write_uint(addr, size, *bits).or_fault(self)
            }
            Val::Bytes(b) => self.mem.write(addr, b).or_fault(self),
        }
    }

    /// Stores `v` of type `ty` into the place `place` of the program, whose address is `at`.
    pub(crate) fn write_to_place(&mut self, place: &Place, at: Addr, ty: TyId, v: Val) -> Run<()> {
        if place.may_be_payload() { self.write_payload(at, ty, v) } else { self.write(at, ty, &v) }
    }

    /// Stores `v` of type `ty` at `addr`, which may be the payload of an optional.
    pub(crate) fn write_payload(&mut self, addr: Addr, ty: TyId, v: Val) -> Run<()> {
        let v = self.kept_some(ty, v)?;
        self.write(addr, ty, &v)
    }

    /// The value `v` of type `ty` as the payload of an optional: a slice without storage gets the address of the
    /// static empty buffer, since a null pointer would read as `none`.
    fn kept_some(&mut self, ty: TyId, v: Val) -> Run<Val> {
        let Val::Bytes(mut b) = v else { return Ok(v) };
        if matches!(self.layouts.kind(ty), TyKind::Slice { .. }) {
            let at = self.layouts.member(ty, Member::Ptr);
            if get_u64(&b, at) == 0 {
                let buffer = self.empty_buffer()?;
                put_u64(&mut b, at, buffer.0);
            }
        }
        Ok(Val::Bytes(b))
    }

    /// The value of an operand and its type, if known; `expected` is the type of the destination if known (for
    /// constants without a type of their own).
    pub(crate) fn operand_typed(&mut self, op: &Operand, expected: Option<TyId>) -> Run<(Val, Option<TyId>)> {
        if let Some(v) = self.scalar_local(op) {
            return v;
        }
        match op {
            Operand::Copy(p) | Operand::Move(p) => {
                let p = self.place(p)?;
                let (at, stored, ty) = match p.ty {
                    PlaceTy::Ty(t) => (p.addr, t, Some(t)),
                    PlaceTy::SliceTarget { slice, fat, .. } => (fat, slice, Some(slice)),
                    PlaceTy::BufferTarget { buffer, buf, .. } => (buf, buffer, Some(buffer)),
                    PlaceTy::Variant { ty, .. } => (p.addr, ty, None),
                };
                let v = self.read(stored, at)?;
                if matches!(op, Operand::Move(_)) {
                    self.links_moved_out(at, stored);
                }
                Ok((v, ty))
            }
            Operand::Const(c) => {
                let ty = self.const_ty(c);
                Ok((self.constant(c, expected)?, ty))
            }
        }
    }

    /// The value of an operand that is a scalar local itself (the most common operand), without the general
    /// path through places.
    #[inline]
    fn scalar_local(&mut self, op: &Operand) -> Option<Run<(Val, Option<TyId>)>> {
        let (Operand::Copy(p) | Operand::Move(p)) = op else { return None };
        if p.global.is_some() || !p.projection.is_empty() {
            return None;
        }
        let ty = self.frame().body.local(p.local).ty;
        let s = self.layouts.scalar(ty)?;
        let addr = self.local_addr(p.local);
        let v = self.mem.read_uint(addr, s.size).map(|bits| (Val::Scalar(bits), Some(ty))).or_fault(self);
        if matches!(op, Operand::Move(_)) {
            self.links_moved_out(addr, ty);
        }
        Some(v)
    }

    /// The value of an operand.
    pub(crate) fn operand(&mut self, op: &Operand, expected: Option<TyId>) -> Run<Val> {
        Ok(self.operand_typed(op, expected)?.0)
    }

    /// The type of a constant (`None` for function and payload-free variant constants).
    pub(crate) fn const_ty(&self, c: &Const) -> Option<TyId> {
        let common = &self.typed.common;
        match c {
            Const::Int { ty, .. } | Const::Float { ty, .. } | Const::Str { ty, .. } | Const::EmptySequence { ty } => {
                Some(*ty)
            }
            Const::Bool(_) => Some(common.bool),
            Const::Char(_) => Some(common.char),
            Const::Unit => Some(common.unit),
            Const::None { ty } => matches!(self.layouts.kind(*ty), TyKind::Optional(_)).then_some(*ty),
            Const::VariantId(_) => Some(common.u32),
            Const::Fn(_) | Const::Def(_) => None,
        }
    }

    /// The value of a constant (`expected`: the type of the destination, for `none` and variants).
    pub(crate) fn constant(&mut self, c: &Const, expected: Option<TyId>) -> Run<Val> {
        Ok(match c {
            Const::Int { value, ty } => match self.layouts.scalar(*ty) {
                Some(s) if s.class == Class::Float => Val::Scalar(float_bits(*value as u64 as f64, s)),
                Some(s) => Val::Scalar(truncate(*value as u64, s)),
                None => Val::Zst,
            },
            Const::Float { value, ty } => match self.layouts.scalar(*ty) {
                Some(s) => Val::Scalar(float_bits(*value, s)),
                None => Val::Zst,
            },
            Const::Bool(b) => Val::bool(*b),
            Const::Char(c) => Val::Scalar(u64::from(*c)),
            Const::Unit => Val::Zst,
            Const::Str { bytes, ty } => {
                let data = self.literal(bytes)?;
                match self.layouts.kind(*ty) {
                    TyKind::Slice { .. } => self.slice_value(*ty, data, bytes.len() as u64),
                    _ => self.link_value(*ty, data),
                }
            }
            Const::EmptySequence { ty } => match self.layouts.kind(*ty) {
                TyKind::Slice { .. } => self.slice_value(*ty, Addr::NULL, 0),
                _ => {
                    let buffer = self.empty_buffer()?;
                    self.link_value(*ty, buffer)
                }
            },
            Const::Fn(d) => Val::addr(self.function_addr(*d)?),
            Const::VariantId(d) => Val::Scalar(u64::from(self.typed.variant_ids.code(*d))),
            Const::Def(d) => self.def_constant(*d, expected)?,
            Const::None { ty } => {
                let opt = match expected {
                    Some(e) if matches!(self.layouts.kind(e), TyKind::Optional(_)) => e,
                    _ => *ty,
                };
                self.zero_value(opt)
            }
        })
    }

    /// The value of type `ty` whose bytes are all zero.
    pub(crate) fn zero_value(&mut self, ty: TyId) -> Val {
        if self.layouts.scalar(ty).is_some() {
            return Val::Scalar(0);
        }
        match self.layouts.size(ty) {
            0 => Val::Zst,
            size => Val::Bytes(vec![0; size as usize]),
        }
    }

    /// The constant of a payload-free variant (an enum value with its tag) or of another definition (its number).
    fn def_constant(&mut self, d: DefId, expected: Option<TyId>) -> Run<Val> {
        let number = Val::Scalar(u64::from(d.0));
        if (d.0 as usize) >= self.program.defs.len() {
            return Ok(number);
        }
        let def = self.program.def(d);
        let (DefKind::Variant, Some(parent)) = (def.kind, def.parent) else { return Ok(number) };
        let Some(sig) = self.typed.enums.get(&parent) else { return Ok(number) };
        let disc = sig.variants.iter().find(|v| v.def == d).map_or(0, |v| v.discriminant);
        let is_enum = |t: &TyId| matches!(self.layouts.kind(*t), TyKind::Enum { def, .. } if *def == parent);
        let ty = expected
            .filter(is_enum)
            .or_else(|| self.typed.types.find(&TyKind::Enum { def: parent, args: Vec::new() }));
        let Some(ty) = ty else { return Err(self.unsupported("a variant constant of an enum without its type")) };
        self.enum_with_tag(ty, parent, disc)
    }

    /// The value of the enum type `ty` (enum `def`) with the tag `disc` and zeroed payloads.
    pub(crate) fn enum_with_tag(&mut self, ty: TyId, def: DefId, disc: i128) -> Run<Val> {
        let mut bytes = vec![0u8; self.layouts.size(ty) as usize];
        let tag = self.layouts.enum_tag(def);
        let at = self.layouts.member(ty, Member::Tag) as usize;
        let bits = truncate(disc as u64, tag).to_le_bytes();
        bytes[at..at + tag.size as usize].copy_from_slice(&bits[..tag.size as usize]);
        Ok(Val::Bytes(bytes))
    }

    /// The link of type `ty` (or optional link type) to the address `addr`: an address if links of the type are
    /// thin, else `oofrt_link { ptr, root }` (the interpreter keeps no root in it: its metadata is beside the bytes).
    pub(crate) fn link_value(&mut self, ty: TyId, addr: Addr) -> Val {
        if self.layouts.is_thin_link(ty) {
            return Val::addr(addr);
        }
        let link = match self.layouts.kind(ty) {
            TyKind::Optional(inner) => *inner,
            _ => ty,
        };
        let mut bytes = vec![0u8; self.layouts.size(link) as usize];
        put_u64(&mut bytes, self.layouts.member(link, Member::Ptr), addr.0);
        Val::Bytes(bytes)
    }

    /// The slice of type `ty` (or optional slice type) of `len` elements at `ptr`.
    pub(crate) fn slice_value(&mut self, ty: TyId, ptr: Addr, len: u64) -> Val {
        let slice = match self.layouts.kind(ty) {
            TyKind::Optional(inner) => *inner,
            _ => ty,
        };
        let mut bytes = vec![0u8; self.layouts.size(slice) as usize];
        put_u64(&mut bytes, self.layouts.member(slice, Member::Ptr), ptr.0);
        put_u64(&mut bytes, self.layouts.member(slice, Member::Len), len);
        Val::Bytes(bytes)
    }

    /// The address and length of the slice value `v` of type `ty`.
    pub(crate) fn slice_parts(&mut self, ty: TyId, v: &Val) -> (Addr, u64) {
        let slice = match self.layouts.kind(ty) {
            TyKind::Optional(inner) => *inner,
            _ => ty,
        };
        let Val::Bytes(b) = v else { return (Addr::NULL, 0) };
        let ptr = get_u64(b, self.layouts.member(slice, Member::Ptr));
        let len = get_u64(b, self.layouts.member(slice, Member::Len));
        (Addr(ptr), len)
    }

    /// The address of the target of the link value `v` of type `ty`.
    pub(crate) fn link_target(&mut self, ty: TyId, v: &Val) -> Addr {
        match v {
            Val::Scalar(a) => Addr(*a),
            Val::Bytes(b) => {
                let link = match self.layouts.kind(ty) {
                    TyKind::Optional(inner) => *inner,
                    _ => ty,
                };
                Addr(get_u64(b, self.layouts.member(link, Member::Ptr)))
            }
            Val::Zst => Addr::NULL,
        }
    }

    /// `some(v)` of the optional type `opt` (`v` of its payload type).
    pub(crate) fn some_value(&mut self, opt: TyId, v: Val) -> Run<Val> {
        let TyKind::Optional(inner) = self.layouts.kind(opt) else {
            return Err(self.unsupported("`some` of a value that is not optional"));
        };
        let inner = *inner;
        Ok(match self.layouts.opt_repr(inner) {
            OptRepr::Ptr | OptRepr::Fat => self.kept_some(inner, v)?,
            OptRepr::Tagged => {
                let mut bytes = vec![0u8; self.layouts.size(opt) as usize];
                bytes[self.layouts.member(opt, Member::Some) as usize] = 1;
                let at = self.layouts.member(opt, Member::Val) as usize;
                match v {
                    Val::Scalar(bits) => {
                        let size = self.layouts.scalar(inner).map_or(8, |s| s.size) as usize;
                        bytes[at..at + size].copy_from_slice(&bits.to_le_bytes()[..size]);
                    }
                    Val::Bytes(b) => bytes[at..at + b.len()].copy_from_slice(&b),
                    Val::Zst => {}
                }
                Val::Bytes(bytes)
            }
        })
    }

    /// Whether the optional value of type `opt` at `addr` holds `some` (a value of another type always does).
    pub(crate) fn is_some(&mut self, opt: TyId, addr: Addr) -> Run<bool> {
        let TyKind::Optional(inner) = self.layouts.kind(opt) else { return Ok(true) };
        let inner = *inner;
        let word = match self.layouts.opt_repr(inner) {
            OptRepr::Ptr => self.mem.read_uint(addr, 8),
            OptRepr::Fat => self.mem.read_uint(addr.offset_by(self.layouts.member(inner, Member::Ptr)), 8),
            OptRepr::Tagged => self.mem.read_uint(addr.offset_by(self.layouts.member(opt, Member::Some)), 1),
        };
        Ok(word.or_fault(self)? != 0)
    }

    /// The address and type of the payload of the optional value of type `opt` at `addr` (known to be `some`).
    pub(crate) fn payload(&mut self, opt: TyId, addr: Addr) -> (Addr, TyId) {
        let TyKind::Optional(inner) = self.layouts.kind(opt) else { return (addr, opt) };
        let inner = *inner;
        match self.layouts.opt_repr(inner) {
            OptRepr::Ptr | OptRepr::Fat => (addr, inner),
            OptRepr::Tagged => (addr.offset_by(self.layouts.member(opt, Member::Val)), inner),
        }
    }

    /// The storage of the global `def`, allocated (zeroed, or holding its folded constant) when first named, and with
    /// lazy globals initialized then; a `@tls` global has storage per task.
    pub(crate) fn global_addr(&mut self, def: DefId) -> Run<Addr> {
        let tls = self.typed.tls_statics.contains(&def);
        let known = if tls { self.task().tls.get(&def) } else { self.globals.get(&def) };
        if let Some(a) = known {
            return Ok(*a);
        }
        let ty = self.global_ty(def);
        let addr = self.mem.alloc(AllocKind::Global, self.layouts.size(ty)).or_fault(self)?;
        if let Some(&value) = self.typed.static_consts.get(&def) {
            let v = self.constant(&Const::Int { value: value as u128, ty }, Some(ty))?;
            self.write(addr, ty, &v)?;
        }
        match tls {
            true => self.task_mut().tls.insert(def, addr),
            false => self.globals.insert(def, addr),
        };
        if self.layouts.cx.rooted_global(def) {
            let sync = self.typed.sync_statics.contains(&def);
            self.enter_alloc_root(addr, if sync { super::SMU_UNLOCKED } else { 0 });
        }
        if self.lazy_globals {
            self.init_global(def)?;
        }
        Ok(addr)
    }

    /// The static storage of the string literal `bytes` (with the C terminator after it).
    pub(crate) fn literal(&mut self, bytes: &[u8]) -> Run<Addr> {
        if let Some(a) = self.literals.get(bytes) {
            return Ok(*a);
        }
        let addr = self.static_bytes(bytes)?;
        self.literals.insert(bytes.to_vec(), addr);
        Ok(addr)
    }

    /// A new read-only allocation holding `bytes` and a terminating zero.
    pub(crate) fn static_bytes(&mut self, bytes: &[u8]) -> Run<Addr> {
        let mut data = bytes.to_vec();
        data.push(0);
        self.mem.alloc_literal(&data).or_fault(self)
    }

    /// The runtime's static empty growable array, which `[]` links to.
    fn empty_buffer(&mut self) -> Run<Addr> {
        if let Some(a) = self.empty_buffer {
            return Ok(a);
        }
        let a = self.static_bytes(&[0; 23])?;
        self.empty_buffer = Some(a);
        Ok(a)
    }

    /// The address of the function `d` (a function pointer).
    pub(crate) fn function_addr(&mut self, d: DefId) -> Run<Addr> {
        if let Some(a) = self.functions.get(&d) {
            return Ok(*a);
        }
        let a = self.mem.alloc(AllocKind::Function(d), 0).or_fault(self)?;
        self.functions.insert(d, a);
        Ok(a)
    }
}

/// Stores the `u64` `v` at `offset` of `bytes`.
pub(crate) fn put_u64(bytes: &mut [u8], offset: u64, v: u64) {
    let o = offset as usize;
    bytes[o..o + 8].copy_from_slice(&v.to_le_bytes());
}

/// The `u64` at `offset` of `bytes`.
pub(crate) fn get_u64(bytes: &[u8], offset: u64) -> u64 {
    let o = offset as usize;
    let mut b = [0u8; 8];
    b.copy_from_slice(&bytes[o..o + 8]);
    u64::from_le_bytes(b)
}
