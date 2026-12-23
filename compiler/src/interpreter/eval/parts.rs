//! The parts of a value, as the code generator's glue visits them (`c_parts::glue::visit_parts`): the fields of a
//! struct, the payload of the variant an enum holds, the payload of an optional that is `some`, the elements of an
//! array or growable array, the value of a `sync` type, and the object an owner points to.

use super::{Machine, OrFault};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::interpreter::layout::Member;
use crate::interpreter::limits::Run;
use crate::interpreter::memory::Addr;

impl<'a> Machine<'a> {
    /// Appends the parts of the value of type `ty` at `addr` to `out`, in declaration order: its inline parts, and
    /// the object an owner points to if `through_owners` (owners are skipped otherwise).
    pub(crate) fn parts(&mut self, addr: Addr, ty: TyId, through_owners: bool, out: &mut Vec<(Addr, TyId)>) -> Run<()> {
        match self.layouts.kind(ty) {
            TyKind::Owner { target, .. } if through_owners => {
                let target = *target;
                let p = self.mem.read_addr(addr).or_fault(self)?;
                if !p.is_null() {
                    out.push((p, target));
                }
            }
            TyKind::Struct { def, .. } => {
                let def = *def;
                for i in 0..self.layouts.struct_field_count(def) {
                    let Some(f) = self.layouts.struct_field(def, i) else { break };
                    out.push((addr.offset_by(self.layouts.field_offset(ty, i as u32)), f));
                }
            }
            TyKind::Enum { def, .. } => {
                let def = *def;
                self.variant_parts(addr, ty, def, out)?;
            }
            TyKind::Buffer(elem) if !self.layouts.is_zst(*elem) => {
                let elem = *elem;
                let data = self.read_member_addr(addr, ty, Member::Data)?;
                let len = self.read_member_u64(addr, ty, Member::Len)?;
                let size = self.layouts.size(elem);
                out.extend((0..len).map(|i| (data.offset_by(i * size), elem)));
            }
            TyKind::Array { elem, len } => {
                let (elem, len) = (*elem, len.value());
                let size = self.layouts.size(elem);
                out.extend((0..len).map(|i| (addr.offset_by(i * size), elem)));
            }
            TyKind::Optional(inner) => {
                let inner = *inner;
                let owner = matches!(self.layouts.kind(inner), TyKind::Owner { .. });
                if (through_owners || !owner) && self.is_some(ty, addr)? {
                    out.push(self.payload(ty, addr));
                }
            }
            TyKind::Sync { inner, .. } => out.push((addr, *inner)),
            _ => {}
        }
        Ok(())
    }

    /// Appends the payload fields of the variant the enum value of type `ty` (enum `def`) at `addr` holds.
    fn variant_parts(&mut self, addr: Addr, ty: TyId, def: DefId, out: &mut Vec<(Addr, TyId)>) -> Run<()> {
        let v = self.read(ty, addr)?;
        let tag = self.tag_of(ty, def, &v);
        let Some(sig) = self.typed.enums.get(&def) else { return Ok(()) };
        let Some((vi, variant)) = sig.variants.iter().enumerate().find(|(_, v)| v.discriminant == tag) else {
            return Ok(());
        };
        for (i, f) in variant.fields.iter().enumerate() {
            out.push((addr.offset_by(self.layouts.variant_field_offset(ty, vi as u32, i as u32)), *f));
        }
        Ok(())
    }

    /// Visits the value of type `ty` at `addr` and its parts depth first in declaration order (parents before
    /// children), with a work list instead of recursion: `visit` handles a part and says whether to enter its
    /// parts; `enter(ty)` prunes the types in which the walk has nothing to do.
    pub(crate) fn walk(
        &mut self,
        (addr, ty): (Addr, TyId),
        through_owners: bool,
        enter: &dyn Fn(&Self, TyId) -> bool,
        visit: &mut dyn FnMut(&mut Self, Addr, TyId) -> Run<bool>,
    ) -> Run<()> {
        // most values have no part the walk enters: nothing to allocate for them
        if !enter(self, ty) {
            return Ok(());
        }
        let mut work = vec![(addr, ty)];
        let mut parts = Vec::new();
        while let Some((addr, ty)) = work.pop() {
            if !enter(self, ty) || !visit(self, addr, ty)? {
                continue;
            }
            parts.clear();
            self.parts(addr, ty, through_owners, &mut parts)?;
            work.extend(parts.drain(..).rev());
        }
        Ok(())
    }
}
