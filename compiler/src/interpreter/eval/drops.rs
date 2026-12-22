//! Destruction: drops and destruction groups (book: `hbc/destruction.md`, "The protocol").
//!
//! A group runs its phases over all members, one phase after the other: the user destructors (`hooks`, parents
//! before children), then the release of the storage (`free`). The phases that only keep metadata (`tally`,
//! `release`) and the lifetime checks (`precheck`, `check`) have nothing to do: the interpreter stops at the first
//! retained link (`Retain` is not supported yet), so every link count it would check is zero and every check passes.
//!
//! Both phases walk the value with a work list instead of recursion, so destroying a long list does not deepen the
//! host's stack.

use super::{DestructorArgs, Machine, OrFault};
use crate::datastructures::ir::mir::{FieldAvailability, PartialMember, Place};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::interpreter::limits::Run;
use crate::interpreter::memory::Addr;
use crate::passes::codegen::Phase;

/// How a member of a destruction group takes part in the protocol.
#[derive(Debug, Clone, PartialEq)]
pub(crate) enum Member {
    /// a value: all its parts take part
    Value,
    /// an owner whose target has been (partially) moved out: only the target's storage is freed
    Shell,
    /// a struct whose fields have been partially moved out: only its destructor runs
    Destructor,
    /// only the storage root containing the place takes part (in the checks)
    Storage,
}

/// An item of the work list of a phase.
enum Work {
    /// the value of the type at the address
    Visit(Addr, TyId),
    /// the heap object at the address, after its parts
    FreeObject(Addr),
    /// the element storage of the growable array of the type whose handle is at the address, after its elements
    FreeBuffer(Addr, TyId),
}

impl<'a> Machine<'a> {
    /// `drop(place)`: destroys the value completely.
    pub(crate) fn drop_place(&mut self, place: &Place) -> Run<()> {
        let p = self.place(place)?;
        let Some(ty) = p.sized() else { return Ok(()) };
        if self.layouts.cx.needs_drop(ty) {
            self.destroy_values(&[(p.addr, ty, Member::Value)])?;
        }
        Ok(())
    }

    /// Destroys the values of `places` as one destruction group; `partial` lists the members that take part only in
    /// some steps.
    pub(crate) fn destroy_group(&mut self, places: &[Place], partial: &[(usize, PartialMember)]) -> Run<()> {
        let mut members = Vec::with_capacity(places.len());
        for (i, place) in places.iter().enumerate() {
            let p = self.place(place)?;
            let Some(ty) = p.sized() else { continue };
            let member = match partial.iter().find(|(k, _)| *k == i).map(|(_, m)| m) {
                Some(PartialMember::Shell) => Member::Shell,
                Some(PartialMember::Storage) => Member::Storage,
                Some(PartialMember::Destructor(fields)) => {
                    self.check_availability(fields)?;
                    Member::Destructor
                }
                None => Member::Value,
            };
            members.push((p.addr, ty, member));
        }
        self.destroy_values(&members)
    }

    /// The fields of a partially moved receiver are told to its destructor only for bookkeeping the interpreter does
    /// not keep (ownership parents); reading the drop flags checks that they exist.
    fn check_availability(&mut self, fields: &[FieldAvailability]) -> Run<()> {
        for f in fields {
            if let FieldAvailability::Flags(flags) = f {
                for l in flags {
                    let addr = self.local_addr(*l);
                    self.mem.read_uint(addr, 1).or_fault(self)?;
                }
            }
        }
        Ok(())
    }

    /// Runs the protocol on the members: first the destructors of all of them, then the release of their storage.
    pub(crate) fn destroy_values(&mut self, members: &[(Addr, TyId, Member)]) -> Run<()> {
        for (addr, ty, member) in members {
            match member {
                Member::Value => self.hooks(*addr, *ty)?,
                Member::Destructor => {
                    if let TyKind::Struct { def, .. } = self.layouts.kind(*ty) {
                        let def = *def;
                        self.run_destructor(def, *addr, *ty)?;
                    }
                }
                Member::Shell | Member::Storage => {}
            }
        }
        for (addr, ty, member) in members {
            match member {
                Member::Value => self.free_parts(*addr, *ty)?,
                Member::Shell => self.free_shell(*addr, *ty)?,
                Member::Destructor | Member::Storage => {}
            }
        }
        Ok(())
    }

    /// Runs the implicit destructor of the struct or enum `def` (if it has one) on the value of type `ty` at `addr`;
    /// whether the destructor unpacked its receiver (then its parts are no longer the value's).
    fn run_destructor(&mut self, def: crate::datastructures::types::def::DefId, addr: Addr, ty: TyId) -> Run<bool> {
        let Some(dtor) = self.typed.implicit_destructor(def) else { return Ok(false) };
        let value = self.read(ty, addr)?;
        let args = DestructorArgs { original: addr, unpacked: false };
        let (_, args) = self.call_nested(dtor, vec![value], Some(args))?;
        Ok(args.is_some_and(|a| a.unpacked))
    }

    /// The `hooks` phase on the value of type `ty` at `addr`: the user destructors, parents before children.
    fn hooks(&mut self, addr: Addr, ty: TyId) -> Run<()> {
        let mut work = vec![(addr, ty)];
        while let Some((addr, ty)) = work.pop() {
            if !self.layouts.cx.phase_needed(Phase::Hooks, ty) {
                continue;
            }
            let start = work.len();
            match self.layouts.kind(ty) {
                TyKind::Struct { def, .. } => {
                    let def = *def;
                    if self.run_destructor(def, addr, ty)? {
                        continue;
                    }
                    for (i, f) in self.layouts.struct_fields(def).into_iter().enumerate() {
                        work.push((addr.offset_by(self.layouts.field_offset(ty, i as u32)), f));
                    }
                }
                TyKind::Enum { def, .. } => {
                    let def = *def;
                    if self.run_destructor(def, addr, ty)? {
                        continue;
                    }
                    self.push_payload(&mut work, addr, ty, def)?;
                }
                _ => self.push_parts(&mut work, addr, ty)?,
            }
            // the parts in declaration order
            work[start..].reverse();
        }
        Ok(())
    }

    /// Pushes the payload fields of the variant the enum value of type `ty` (enum `def`) at `addr` holds.
    fn push_payload(&mut self, work: &mut Vec<(Addr, TyId)>, addr: Addr, ty: TyId, def: crate::datastructures::types::def::DefId) -> Run<()> {
        let v = self.read(ty, addr)?;
        let tag = self.tag_of(ty, def, &v);
        let Some(sig) = self.typed.enums.get(&def) else { return Ok(()) };
        let Some((vi, variant)) = sig.variants.iter().enumerate().find(|(_, v)| v.discriminant == tag) else { return Ok(()) };
        for (i, f) in variant.fields.iter().enumerate() {
            work.push((addr.offset_by(self.layouts.variant_field_offset(ty, vi as u32, i as u32)), *f));
        }
        Ok(())
    }

    /// Pushes the parts of a value that is not a struct or enum: the target of an owner, the elements of a growable
    /// array or array, the payload of an optional, the value of a `sync` type.
    fn push_parts(&mut self, work: &mut Vec<(Addr, TyId)>, addr: Addr, ty: TyId) -> Run<()> {
        match self.layouts.kind(ty) {
            TyKind::Owner { target, .. } => {
                let target = *target;
                let p = self.mem.read_addr(addr).or_fault(self)?;
                if !p.is_null() {
                    work.push((p, target));
                }
            }
            TyKind::Buffer(elem) => {
                let elem = *elem;
                let data = self.read_member_addr(addr, ty, "data")?;
                let len = self.read_member_u64(addr, ty, "len")?;
                let size = self.layouts.size(elem);
                work.extend((0..len).map(|i| (data.offset_by(i * size), elem)));
            }
            TyKind::Array { elem, len } => {
                let (elem, len) = (*elem, len.value());
                let size = self.layouts.size(elem);
                work.extend((0..len).map(|i| (addr.offset_by(i * size), elem)));
            }
            TyKind::Optional(_) => {
                if self.is_some(ty, addr)? {
                    let (at, inner) = self.payload(ty, addr);
                    work.push((at, inner));
                }
            }
            TyKind::Sync { inner, .. } => work.push((addr, *inner)),
            _ => {}
        }
        Ok(())
    }

    /// The `free` phase on the value of type `ty` at `addr`: frees the heap objects and element storage it owns,
    /// each after its parts, and clears the owners and handles.
    fn free_parts(&mut self, addr: Addr, ty: TyId) -> Run<()> {
        let mut work = vec![Work::Visit(addr, ty)];
        while let Some(item) = work.pop() {
            match item {
                Work::Visit(addr, ty) => self.visit_for_free(&mut work, addr, ty)?,
                Work::FreeObject(p) => self.mem.free(p).or_fault(self)?,
                Work::FreeBuffer(buf, ty) => {
                    let data = self.read_member_addr(buf, ty, "data")?;
                    if !data.is_null() {
                        self.mem.free(data).or_fault(self)?;
                    }
                    let size = self.layouts.size(ty);
                    self.mem.zero(buf, size).or_fault(self)?;
                }
            }
        }
        Ok(())
    }

    /// One step of the `free` phase: the value of type `ty` at `addr`.
    fn visit_for_free(&mut self, work: &mut Vec<Work>, addr: Addr, ty: TyId) -> Run<()> {
        if !self.layouts.cx.needs_drop(ty) {
            return Ok(());
        }
        match self.layouts.kind(ty) {
            TyKind::Owner { target, .. } => {
                let target = *target;
                let p = self.mem.read_addr(addr).or_fault(self)?;
                if !p.is_null() {
                    self.mem.write_uint(addr, 8, 0).or_fault(self)?;
                    work.push(Work::FreeObject(p));
                    work.push(Work::Visit(p, target));
                }
            }
            TyKind::Buffer(_) => {
                work.push(Work::FreeBuffer(addr, ty));
                let mut parts = Vec::new();
                self.push_parts(&mut parts, addr, ty)?;
                work.extend(parts.into_iter().map(|(a, t)| Work::Visit(a, t)));
            }
            TyKind::Struct { def, .. } => {
                let def = *def;
                for (i, f) in self.layouts.struct_fields(def).into_iter().enumerate() {
                    work.push(Work::Visit(addr.offset_by(self.layouts.field_offset(ty, i as u32)), f));
                }
            }
            TyKind::Enum { def, .. } => {
                let def = *def;
                let mut parts = Vec::new();
                self.push_payload(&mut parts, addr, ty, def)?;
                work.extend(parts.into_iter().map(|(a, t)| Work::Visit(a, t)));
            }
            _ => {
                let mut parts = Vec::new();
                self.push_parts(&mut parts, addr, ty)?;
                work.extend(parts.into_iter().map(|(a, t)| Work::Visit(a, t)));
            }
        }
        Ok(())
    }

    /// The `free` phase of a shell member: the owner at `addr` (of type `ty`) whose target has been moved out; only
    /// the target's storage is freed.
    fn free_shell(&mut self, addr: Addr, ty: TyId) -> Run<()> {
        if !matches!(self.layouts.kind(ty), TyKind::Owner { .. }) {
            return Err(self.unsupported("the shell of a value that is not an owner"));
        }
        let p = self.mem.read_addr(addr).or_fault(self)?;
        if !p.is_null() {
            self.mem.free(p).or_fault(self)?;
            self.mem.write_uint(addr, 8, 0).or_fault(self)?;
        }
        Ok(())
    }
}
