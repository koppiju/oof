//! Destruction: drops and destruction groups (book: `hbc/destruction.md`, "The protocol").
//!
//! A group runs its phases over all members, one phase after the other: the user destructors (`hooks`, parents
//! before children), the release of the links the members store (`release`), the lifetime checks of the roots they
//! destroy (`check`), then the release of the storage (`free`). A checked group with `sync` objects whose parts have
//! destructors first records the links to `sync` objects it stores itself (`tally`) and checks that no other link
//! points into those objects (`precheck`).
//!
//! Every phase walks the value with a work list instead of recursion, so destroying a long list does not deepen the
//! host's stack.

use super::links::LINKED;
use super::{DestructorArgs, Machine, OrFault};
use crate::datastructures::ir::mir::{BlockEnd, FieldAvailability, InstrId, PartialMember, Place};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::interpreter::layout;
use crate::interpreter::limits::Run;
use crate::interpreter::memory::Addr;
use crate::passes::c_parts::Phase;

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
    /// a block of `sal.heap` as a whole, whose values do not end
    Block(BlockEnd),
    /// a local holding only uncounted links: a value that releases nothing
    UncountedHolder,
}

/// An item of the work list of the `free` phase.
enum Work {
    /// the value of the type at the address
    Visit(Addr, TyId),
    /// the heap object at the address, after its parts
    FreeObject(Addr),
    /// the element storage of the growable array of the type whose handle is at the address, after its elements
    FreeBuffer(Addr, TyId),
}

/// A member of a destruction group: the address and type of its place, how it takes part, and the root containing
/// the place (checked in the `check` phase, as the C backend checks a member's root expression).
pub(crate) struct GroupMember {
    pub(crate) addr: Addr,
    pub(crate) ty: TyId,
    pub(crate) member: Member,
    pub(crate) root: Option<Addr>,
    /// whether the place is the target of a raw pointer
    pub(crate) in_raw_memory: bool,
}

impl<'a> Machine<'a> {
    /// `drop(place)`: destroys the value completely ([`Self::destroy_value`]).
    pub(crate) fn drop_place(&mut self, place: &Place) -> Run<()> {
        let p = self.place(place)?;
        match p.sized() {
            Some(ty) => self.drop_in_place(p.addr, ty),
            None => Ok(()),
        }
    }

    /// Destroys the `ty` value at `addr` in place ([`Self::destroy_value`]), frozen while it is walked.
    pub(crate) fn drop_in_place(&mut self, addr: Addr, ty: TyId) -> Run<()> {
        let frozen = self.freeze_span(addr, ty, 1);
        self.destroy_value(addr, ty)?;
        self.thaw(&[frozen]);
        Ok(())
    }

    /// Freezes the `count` values of type `ty` from `addr` on as a span while a destruction walks them in place, if the
    /// walk runs destructors and frozen checks remain (`oofrt_freeze_span`); returns whether it did, for
    /// [`Self::thaw`].
    fn freeze_span(&mut self, addr: Addr, ty: TyId, count: u64) -> bool {
        if !self.layouts.cx.freezes || !self.layouts.phase_needed(Phase::Hooks, ty) {
            return false;
        }
        let size = self.layouts.size(ty) * count;
        if size == 0 {
            return false;
        }
        let mark = self.layouts.cx.frozen_mark_text(ty);
        self.roots.freeze_span(addr, size, mark);
        true
    }

    /// Ends the spans [`Self::freeze_span`] froze (`oofrt_thaw_span`).
    fn thaw(&mut self, frozen: &[bool]) {
        for _ in frozen.iter().filter(|f| **f) {
            self.roots.thaw_span();
        }
    }

    /// Freezes the root that starts at `p` as the walk of a `ty` value enters it (`oofrt_freeze_at`).
    fn freeze_at(&mut self, p: Addr, ty: TyId) {
        if self.layouts.cx.freezes
            && self.layouts.phase_needed(Phase::Hooks, ty)
            && self.roots.root_at(p) == Some(p)
            && self.roots.frozen(p).is_none()
        {
            self.roots.freeze(p, self.layouts.cx.frozen_mark_text(ty));
        }
    }

    /// Destroys the value of type `ty` at `addr` as the destroy glue does: the destructors, then the storage. No
    /// links are released and nothing is checked; hybrid borrow checking emits that separately.
    pub(crate) fn destroy_value(&mut self, addr: Addr, ty: TyId) -> Run<()> {
        if self.layouts.needs_drop(ty) {
            self.hooks(addr, ty)?;
            self.free_parts(addr, ty)?;
        }
        Ok(())
    }

    /// Destroys the values of `places` as one destruction group; `partial` lists the members that take part only in
    /// some steps, `check` is the site of the group's lifetime checks (none: proven).
    pub(crate) fn destroy_group(
        &mut self,
        places: &[Place],
        partial: &[(usize, PartialMember)],
        check: Option<InstrId>,
    ) -> Run<()> {
        let mut members = Vec::with_capacity(places.len());
        let mut frozen = Vec::new();
        for (i, place) in places.iter().enumerate() {
            let p = self.place(place)?;
            let Some(ty) = p.sized() else { continue };
            let member = match partial.iter().find(|(k, _)| *k == i).map(|(_, m)| m) {
                Some(PartialMember::Shell) => Member::Shell,
                Some(PartialMember::Storage) => Member::Storage,
                Some(PartialMember::Block(end)) => Member::Block(*end),
                Some(PartialMember::Elements(count)) => {
                    let count = self.local_addr(*count);
                    let count = self.mem.read_uint(count, 8).or_fault(self)?;
                    frozen.push(self.freeze_span(p.addr, ty, count));
                    let size = self.layouts.size(ty);
                    for i in 0..count {
                        let addr = p.addr.offset_by(i * size);
                        let root = self.roots.root_at(addr);
                        members.push(GroupMember { addr, ty, member: Member::Value, root, in_raw_memory: true });
                    }
                    continue;
                }
                Some(PartialMember::Destructor(fields)) => {
                    self.check_availability(fields)?;
                    Member::Destructor
                }
                None if self.uncounted_holder(place) => Member::UncountedHolder,
                None => Member::Value,
            };
            let root = self.roots.root_at(p.addr);
            let in_raw_memory = self.layouts.cx.tcx().is_raw_target(&self.frame().body.locals, place);
            members.push(GroupMember { addr: p.addr, ty, member, root, in_raw_memory });
        }
        self.run_protocol(&members, check)?;
        self.thaw(&frozen);
        for m in members.iter().filter(|m| m.in_raw_memory && m.member == Member::Value) {
            self.vacate(m.addr, m.ty)?;
        }
        Ok(())
    }

    /// The lifetime check of the member `m` in raw memory (`check_raw_memory` of the native backend).
    fn check_raw_memory(&mut self, m: &GroupMember, site: InstrId) -> Run<()> {
        let linked = match m.member {
            Member::Block(BlockEnd::Freed) if self.layouts.cx.looks_for_links_in(m.ty) => self.linked_from_outside(m)?,
            Member::Value | Member::Storage if self.layouts.cx.headers.counted_by_value(m.ty) => {
                let size = self.layouts.size(m.ty);
                size > 0 && self.roots.values_linked(m.addr, size)
            }
            _ => return self.check_root_unlinked(m.root, site),
        };
        match linked {
            true => Err(self.check_failed(site, LINKED, self.span)),
            false => Ok(()),
        }
    }

    /// Whether links lead into the block of values that starts at the member `m`, besides those stored in the block.
    fn linked_from_outside(&mut self, m: &GroupMember) -> Run<bool> {
        let Some(root) = m.root else { return Ok(false) };
        let count = self.roots.meta(root).count;
        let size = self.layouts.size(m.ty);
        if count == 0 || root != m.addr || size == 0 {
            return Ok(count != 0);
        }
        let mut own = 0;
        for i in 0..self.mem.size_of(root).or_fault(self)? / size {
            self.each_inline_link(root.offset_by(i * size), m.ty, &mut |machine, addr, ty| {
                let link = machine.read(ty, addr)?;
                own += i64::from(machine.link_root(ty, &link) == Some(root));
                Ok(())
            })?;
        }
        Ok(count != own)
    }

    /// Whether `place` is a whole local holding only uncounted links (`Body::uncounted_links`): destroying it
    /// releases nothing.
    fn uncounted_holder(&self, place: &Place) -> bool {
        place.whole_local().is_some_and(|l| self.frame().body.uncounted_links.contains(&l))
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

    /// Runs the protocol on the members, each phase on all members before the next: the user destructors, the
    /// release of the links the members store, the lifetime checks (if the group has a site), the release of the
    /// storage.
    fn run_protocol(&mut self, members: &[GroupMember], check: Option<InstrId>) -> Run<()> {
        if let Some(site) = check {
            self.precheck_group(members, site)?;
        }
        let mut frozen = Vec::new();
        for m in members {
            // frozen as the walk enters it (`destroy_group` of the native backend)
            if !matches!(m.member, Member::Shell | Member::Storage | Member::Block(_)) {
                frozen.push(self.freeze_span(m.addr, m.ty, 1));
            }
            match m.member {
                Member::Value | Member::UncountedHolder => self.hooks(m.addr, m.ty)?,
                Member::Destructor => {
                    if let TyKind::Struct { def, .. } = self.layouts.kind(m.ty) {
                        let def = *def;
                        self.run_destructor(def, m.addr, m.ty)?;
                    }
                }
                Member::Shell | Member::Storage | Member::Block(_) => {}
            }
        }
        for m in members.iter().filter(|m| m.member == Member::Value) {
            self.release_parts(m.addr, m.ty)?;
        }
        if let Some(site) = check {
            for m in members {
                // a destructor member destroys no storage; the root is checked before the parts
                if m.in_raw_memory {
                    self.check_raw_memory(m, site)?;
                } else if m.member != Member::Destructor {
                    self.check_root_unlinked(m.root, site)?;
                }
                match m.member {
                    Member::Value | Member::UncountedHolder => self.check_parts(m.addr, m.ty, site)?,
                    Member::Shell => self.check_shell(m.addr, m.ty, site)?,
                    Member::Destructor | Member::Storage | Member::Block(_) => {}
                }
            }
        }
        for m in members {
            match m.member {
                Member::Value | Member::UncountedHolder => self.free_parts(m.addr, m.ty)?,
                Member::Shell => self.free_shell(m.addr, m.ty)?,
                Member::Destructor | Member::Storage | Member::Block(_) => {}
            }
        }
        self.thaw(&frozen);
        Ok(())
    }

    /// The `tally` and `precheck` phases of a checked group: the roots of the links to `sync` objects the members
    /// store outside of `sync` objects are tallied (only if some member has a `sync` object to precheck), then no
    /// counted link may point into a `sync` object of the group but the tallied ones.
    fn precheck_group(&mut self, members: &[GroupMember], site: InstrId) -> Run<()> {
        if !members.iter().any(|m| self.layouts.phase_needed(Phase::Precheck, m.ty)) {
            return Ok(());
        }
        let tys: Vec<TyId> = members.iter().map(|m| m.ty).collect();
        let mut tally = Vec::new();
        if self.layouts.cx.group_tallies(&tys) {
            for m in members.iter().filter(|m| m.member == Member::Value) {
                self.tally_parts(m.addr, m.ty, &mut tally)?;
            }
        }
        for m in members.iter().filter(|m| matches!(m.member, Member::Value | Member::UncountedHolder)) {
            self.precheck_parts(m.addr, m.ty, &tally, site)?;
        }
        Ok(())
    }

    /// The `tally` phase on the value of type `ty` at `addr`: adds the roots of the links to `sync` objects it stores
    /// (inline or in the objects it owns, not inside `sync` objects) to `tally`.
    fn tally_parts(&mut self, addr: Addr, ty: TyId, tally: &mut Vec<Addr>) -> Run<()> {
        let enter = |m: &Self, t: TyId| m.layouts.phase_needed(Phase::Tally, t);
        self.walk((addr, ty), true, &enter, &mut |m, addr, ty| {
            if !m.is_link_like(ty) {
                return Ok(true);
            }
            let v = m.read(ty, addr)?;
            tally.extend(m.link_root(ty, &v));
            Ok(false)
        })
    }

    /// The `precheck` phase on the value of type `ty` at `addr`: every `sync` object it owns may only be linked by
    /// the links in `tally`.
    fn precheck_parts(&mut self, addr: Addr, ty: TyId, tally: &[Addr], site: InstrId) -> Run<()> {
        let enter = |m: &Self, t: TyId| m.layouts.phase_needed(Phase::Precheck, t);
        self.walk((addr, ty), true, &enter, &mut |m, addr, ty| {
            if let TyKind::Owner { target, .. } = m.layouts.kind(ty)
                && matches!(m.layouts.kind(*target), TyKind::Sync { .. })
            {
                let object = m.mem.read_addr(addr).or_fault(m)?;
                if let Some(root) = m.roots.root_at(object) {
                    let tallied = tally.iter().filter(|r| **r == root).count() as i64;
                    m.check_root_linked_at_most(Some(root), tallied, site)?;
                }
            }
            Ok(true)
        })
    }

    /// The `release` phase on the value of type `ty` at `addr`: releases the counted links it stores, also in the
    /// objects it owns.
    fn release_parts(&mut self, addr: Addr, ty: TyId) -> Run<()> {
        let enter = |m: &Self, t: TyId| m.layouts.phase_needed(Phase::Release, t);
        self.walk((addr, ty), true, &enter, &mut |m, addr, ty| {
            if !m.is_link_like(ty) {
                return Ok(true);
            }
            let v = m.read(ty, addr)?;
            m.release_link(addr, ty, &v)?;
            Ok(false)
        })
    }

    /// The `check` phase on the value of type `ty` at `addr`: no counted link may point into the heap objects and
    /// element storage it owns, each checked before its parts.
    pub(crate) fn check_parts(&mut self, addr: Addr, ty: TyId, site: InstrId) -> Run<()> {
        let enter = |m: &Self, t: TyId| m.layouts.phase_needed(Phase::Check, t);
        self.walk((addr, ty), true, &enter, &mut |m, addr, ty| {
            let storage = match m.layouts.kind(ty) {
                TyKind::Owner { .. } => m.mem.read_addr(addr).or_fault(m)?,
                TyKind::Buffer(_) => m.read_member_addr(addr, ty, layout::Member::Data)?,
                _ => return Ok(true),
            };
            m.check_root_unlinked(m.roots.root_at(storage), site)?;
            Ok(true)
        })
    }

    /// The `check` phase of a shell member: the object the owner at `addr` (of type `ty`) points to.
    fn check_shell(&mut self, addr: Addr, ty: TyId, site: InstrId) -> Run<()> {
        if matches!(self.layouts.kind(ty), TyKind::Owner { .. }) {
            let object = self.mem.read_addr(addr).or_fault(self)?;
            self.check_root_unlinked(self.roots.root_at(object), site)?;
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

    /// The `hooks` phase on the value of type `ty` at `addr`: the user destructors, parents before children; the
    /// parts of a value whose destructor unpacked it are no longer its own.
    fn hooks(&mut self, addr: Addr, ty: TyId) -> Run<()> {
        let enter = |m: &Self, t: TyId| m.layouts.phase_needed(Phase::Hooks, t);
        self.walk((addr, ty), true, &enter, &mut |m, addr, ty| match m.layouts.kind(ty) {
            TyKind::Struct { def, .. } | TyKind::Enum { def, .. } => {
                let def = *def;
                Ok(!m.run_destructor(def, addr, ty)?)
            }
            // the walk enters the object or the element storage: frozen from now on
            TyKind::Owner { target, .. } => {
                let (target, object) = (*target, m.mem.read_addr(addr).or_fault(m)?);
                if !object.is_null() {
                    m.freeze_at(object, target);
                }
                Ok(true)
            }
            TyKind::Buffer(elem) => {
                let elem = *elem;
                let data = m.read_member_addr(addr, ty, layout::Member::Data)?;
                if !data.is_null() {
                    m.freeze_at(data, elem);
                }
                Ok(true)
            }
            _ => Ok(true),
        })
    }

    /// The `free` phase on the value of type `ty` at `addr`: frees the heap objects and element storage it owns,
    /// each after its parts, and clears the owners and handles.
    fn free_parts(&mut self, addr: Addr, ty: TyId) -> Run<()> {
        if !self.layouts.needs_drop(ty) {
            return Ok(());
        }
        let mut work = vec![Work::Visit(addr, ty)];
        let mut parts = Vec::new();
        while let Some(item) = work.pop() {
            match item {
                Work::Visit(addr, ty) if self.layouts.needs_drop(ty) => {
                    parts.clear();
                    self.parts(addr, ty, true, &mut parts)?;
                    match self.layouts.kind(ty) {
                        TyKind::Owner { .. } => {
                            if let Some(&(object, _)) = parts.first() {
                                self.mem.write_uint(addr, 8, 0).or_fault(self)?;
                                work.push(Work::FreeObject(object));
                            }
                        }
                        TyKind::Buffer(_) => work.push(Work::FreeBuffer(addr, ty)),
                        _ => {}
                    }
                    work.extend(parts.drain(..).rev().map(|(a, t)| Work::Visit(a, t)));
                }
                Work::Visit(..) => {}
                Work::FreeObject(p) => self.free_heap(p)?,
                Work::FreeBuffer(buf, ty) => {
                    let data = self.read_member_addr(buf, ty, layout::Member::Data)?;
                    if !data.is_null() {
                        self.free_heap(data)?;
                    }
                    let size = self.layouts.size(ty);
                    self.mem.zero(buf, size).or_fault(self)?;
                }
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
            self.free_heap(p)?;
            self.mem.write_uint(addr, 8, 0).or_fault(self)?;
        }
        Ok(())
    }
}
