//! Runtime operations of hybrid borrow checking (`RtOpKind`) and the failures of runtime checks.
//!
//! Link counting, lifetime checks (`L`, `R`), held views and access checks (`a`, `A`), the isolation check (`T`),
//! locks (`K`) and the deadlock checks (`D`) run as in the C runtime with the metadata in a table. The ownership
//! check (`O`) is decided by a descent of the moved value (as `--ownership-repr=descent` lowers it), which needs no
//! ownership parents: their bookkeeping (`o`) has nothing to do. Exposing a link (`Expose`) records nothing either,
//! as with the table.

use super::Machine;
use crate::datastructures::instrumentation::ViewHolder;
use crate::datastructures::ir::mir::{InstrId, Place, Projection, RtOp, RtOpKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::interpreter::layout::Member;
use crate::interpreter::limits::{Run, Stop};
use crate::interpreter::memory::Addr;
use crate::interpreter::values::Val;
use crate::interpreter::views::{self, PartView};
use crate::passes::c_parts::Phase;
use crate::utils::items;

impl<'a> Machine<'a> {
    /// Executes the runtime operation `op` at `span`.
    pub(crate) fn rt_op(&mut self, op: &RtOp, span: Span) -> Run<()> {
        if let Some(result) = &op.test {
            let passes = self.test_passes(&op.kind, op.id)?;
            return self.store_result(result, Val::bool(passes));
        }
        let site = op.id;
        match &op.kind {
            RtOpKind::Retain { link } => self.retain(link),
            RtOpKind::Release { link } => self.release(link),
            RtOpKind::Replace { new, old } => self.replace_link(new, old),
            // the table finds the root of every address; parents are not needed by the descent (module documentation)
            RtOpKind::Expose { .. } | RtOpKind::SetParent { .. } => Ok(()),
            RtOpKind::CheckUnlinked { place } => self.check_unlinked(place, 0, site),
            RtOpKind::CheckNotFrozen { place } => self.check_not_frozen(place, site),
            RtOpKind::CheckBufferUnlinked { buffer } => {
                self.frame_mut().last_r_site = Some(site);
                let p = self.place(buffer)?;
                let (buf, buffer, _) = self.buffer_handle(p)?;
                let data = self.read_member_addr(buf, buffer, Member::Data)?;
                self.check_root_unlinked(self.roots.root_at(data), site)
            }
            RtOpKind::EnterView { place, part, mutable, holder } => {
                let Some(root) = self.place_root(place)? else { return Ok(()) };
                let (start, size) = self.extent(part.as_ref().unwrap_or(place))?;
                let beside = views::parts_beside(&self.task().parts, root, (start, size)).unwrap_or(0);
                let thread = self.task().thread;
                let meta = self.roots.meta(root);
                match views::add_lock_view(meta.views, *mutable, beside, thread) {
                    Ok(v) => {
                        meta.views = v;
                        if *holder == ViewHolder::Guard {
                            self.task_mut().parts.push(PartView { root, start, size });
                        }
                        Ok(())
                    }
                    Err(why) => Err(self.check_failed(site, why, span)),
                }
            }
            RtOpKind::ExitView { place, mutable, holder } => {
                if let Some(root) = self.place_root(place)? {
                    if *holder == ViewHolder::Guard {
                        self.task_mut().parts.pop();
                    }
                    let beside = views::parts_beside(&self.task().parts, root, (Addr::NULL, 0)).unwrap_or(0);
                    let meta = self.roots.meta(root);
                    meta.views = views::remove_lock_view(meta.views, *mutable, beside);
                }
                Ok(())
            }
            RtOpKind::CheckAccess { place, part, write, lent, beside, .. } => {
                // (the views of guards beside the access are found by their place)
                let guards = |m: &Self| m.frame().body.guard_views().filter(|v| beside.contains(v)).count();
                let own = if beside.is_empty() { 0 } else { beside.len() - guards(self) };
                match self.access_conflict((place, part.as_ref()), *write, self.lent(lent), own)? {
                    Some(why) => Err(self.check_failed(site, why, span)),
                    None => Ok(()),
                }
            }
            RtOpKind::CheckNotAncestor { owner, destination } => {
                if self.owns_destination(owner, destination)? {
                    return Err(self.check_failed(site, "moving the owner here would make the object own itself", span));
                }
                Ok(())
            }
            RtOpKind::CheckBounds { index, len } => {
                let usize_ = Some(self.typed.common.usize);
                let (i, n) = (self.operand(index, usize_)?.bits(), self.operand(len, usize_)?.bits());
                if i >= n {
                    return Err(self.check_failed(site, &format!("index {i} out of range for length {n}"), span));
                }
                Ok(())
            }
            RtOpKind::CheckMeasure { new, old } => {
                let (now, before) = (self.operand(new, None)?.bits(), self.operand(old, None)?.bits());
                if now >= before {
                    let msg = format!("the measure did not decrease (from {before} to {now})");
                    return Err(self.check_failed(site, &msg, span));
                }
                Ok(())
            }
            RtOpKind::FailAssumption { text, .. } => {
                Err(self.check_failed(site, &format!("the assumed condition `{text}` does not hold"), span))
            }
            RtOpKind::FailPrecondition { text, callee, .. } => {
                Err(self.check_failed(op.id, &RtOpKind::precondition_message(text, callee.as_deref()), span))
            }
            RtOpKind::FailUnreachable { claim } => Err(self.check_failed(site, &claim.message(), span)),
            RtOpKind::AcquireLocks { targets } => {
                // a task that waits for a lock acquires again on its next turn
                if !self.acquire_locks(site, targets)? {
                    self.frame_mut().stmt -= 1;
                }
                Ok(())
            }
            // no other block runs between the inner locks of one (`locks.rs`)
            RtOpKind::InnerMark { .. } => Ok(()),
            RtOpKind::InnerLock { targets, .. } => self.inner_lock(targets, site),
            RtOpKind::CheckNoLocksHeld => match self.locks_held_conflict() {
                Some(why) => Err(self.check_failed(site, why, span)),
                None => Ok(()),
            },
            RtOpKind::CheckLockOrder { targets } => self.check_lock_order(targets, site),
            RtOpKind::CheckOpenedRoot { opened, .. } => self.check_opened_root(opened, site),
            RtOpKind::CheckOpenedElement { opened, beside, .. } => self.check_opened_element(opened, beside, site),
            RtOpKind::CheckDistinctLocks { pairs } => self.check_distinct_locks(pairs, site),
            RtOpKind::CheckIsolated { place } => self.check_isolated(place, site),
        }
    }

    /// Whether the test of a memory predicate (`unlinked`, `unviewed`, `unlocked`, `owns`) succeeds: its check
    /// would pass.
    fn test_passes(&mut self, kind: &RtOpKind, site: InstrId) -> Run<bool> {
        match kind {
            RtOpKind::CheckUnlinked { place } => {
                let path = i64::from(self.through_counted_link(place)?);
                match self.check_unlinked(place, path, site) {
                    Ok(()) => Ok(true),
                    Err(Stop::Panic(_)) => Ok(false),
                    Err(stop) => Err(stop),
                }
            }
            RtOpKind::CheckAccess { place, part, write, .. } => {
                Ok(self.access_conflict((place, part.as_ref()), *write, false, 0)?.is_none())
            }
            RtOpKind::CheckNoLocksHeld => Ok(self.locks_held_conflict().is_none()),
            RtOpKind::CheckNotAncestor { owner, destination } => Ok(!self.owns_destination(owner, destination)?),
            _ => Err(self.unsupported("the test of a runtime check that has none natively")),
        }
    }

    /// The lifetime check of destroying the value at `place` without destroying it (`c_parts`'s `check_unlinked`):
    /// the root containing `place` if it ends with the value (up to `path` links allowed), then the heap roots the
    /// value owns.
    fn check_unlinked(&mut self, place: &Place, path: i64, site: InstrId) -> Run<()> {
        let p = self.place(place)?;
        if place.ends_with_its_value() {
            let at = self.storage_address(p)?;
            self.check_root_linked_at_most(self.roots.root_at(at), path, site)?;
        }
        match p.sized() {
            Some(ty) if self.layouts.phase_needed(Phase::Check, ty) => self.check_parts(p.addr, ty, site),
            _ => Ok(()),
        }
    }

    /// Whether `place` is reached through a counted link (D130): the last dereference in its projection follows a
    /// link whose count is kept, held by a local that is no uncounted holder.
    fn through_counted_link(&mut self, place: &Place) -> Run<bool> {
        let Some(k) = place.projection.iter().rposition(|p| *p == Projection::Deref) else { return Ok(false) };
        let link = Place { projection: place.projection[..k].to_vec(), ..place.clone() };
        let p = self.place(&link)?;
        let counted = match p.sized().map(|t| self.layouts.kind(t)) {
            Some(TyKind::Link { target, .. }) => {
                self.layouts.cx.link_repr.is_counted(*target) && !self.layouts.is_zst(*target)
            }
            _ => false,
        };
        let uncounted_holder = link.whole_local().is_some_and(|l| self.frame().body.uncounted_links.contains(&l));
        Ok(counted && !uncounted_holder)
    }

    /// Why an access (a write if `write`) to `place` conflicts with the views held on its root, if it does; through
    /// a `lent` link only the views of tasks and the locks of shared-mutable storage count, and `beside` shared views of
    /// arms do not. A write conflicts with the view of a guard if the storage they concern (`part` of `place`)
    /// overlaps.
    fn access_conflict(
        &mut self,
        (place, part): (&Place, Option<&Place>),
        write: bool,
        lent: bool,
        beside: usize,
    ) -> Run<Option<&'static str>> {
        let Some(root) = self.place_root(place)? else { return Ok(None) };
        let mut beside = beside as i32;
        if write && !self.task().parts.is_empty() {
            let extent = self.extent(part.unwrap_or(place))?;
            match views::parts_beside(&self.task().parts, root, extent) {
                Some(parts) => beside += parts,
                None => return Ok(Some("access conflicts with a held view")),
            }
        }
        let mut state = self.roots.meta(root).views;
        if lent {
            state = views::views(0, views::thread_views(state));
        } else if beside > 0 {
            state = views::views(views::lock_views(state) - beside, views::thread_views(state));
        }
        Ok(views::access_conflict(state, write, self.task().thread, self.has_inner_writes()))
    }

    /// The address and the size of the storage of `place`; all addresses for the elements of a sequence and the variant
    /// of an enum.
    fn extent(&mut self, place: &Place) -> Run<(Addr, u64)> {
        let p = self.place(place)?;
        Ok(p.sized().map_or((Addr::NULL, u64::MAX), |ty| (p.addr, self.layouts.size(ty))))
    }

    /// Whether the value at `owner` owns (transitively) the storage that `destination` lies in: installing the value
    /// there would make an object own itself. A descent of the value through its owners and arrays.
    fn owns_destination(&mut self, owner: &Place, destination: &Place) -> Run<bool> {
        let d = self.place(destination)?;
        let target = self.storage_address(d)?;
        let o = self.place(owner)?;
        let Some(ty) = o.sized() else { return Ok(false) };
        let mut found = false;
        let enter = |m: &Self, t: TyId| m.layouts.phase_needed(Phase::Free, t);
        self.walk((o.addr, ty), true, &enter, &mut |m, addr, ty| {
            let storage = match m.layouts.kind(ty) {
                TyKind::Owner { .. } => m.mem.read_addr(addr).ok(),
                TyKind::Buffer(_) => Some(m.read_member_addr(addr, ty, Member::Data)?),
                _ => None,
            };
            found |= storage.is_some_and(|s: Addr| !s.is_null() && s.alloc() == target.alloc());
            Ok(!found)
        })?;
        Ok(found)
    }

    /// The frozen check `F` of the storage at `place` (`oofrt_check_not_frozen`).
    fn check_not_frozen(&mut self, place: &Place, site: InstrId) -> Run<()> {
        let p = self.place(place)?;
        let mut what = self.roots.frozen_at(p.addr, 1).map(str::to_string);
        // a growable array: its elements too (`oofrt_check_not_frozen_buffer`)
        if what.is_none()
            && let Some(ty) = p.sized()
            && let TyKind::Buffer(elem) = self.layouts.kind(ty)
        {
            let elem = *elem;
            let len = self.read_member_u64(p.addr, ty, Member::Len)?;
            let bytes = len * self.layouts.size(elem);
            if bytes > 0 {
                let data = self.read_member_addr(p.addr, ty, Member::Data)?;
                what = self.roots.frozen_at(data, bytes).map(str::to_string);
            }
        }
        let Some(what) = what else { return Ok(()) };
        let msg = format!(
            "the ownership of storage changes while {what} walks it, which would then destroy a value twice, keep a \
             destroyed one or miss one. Take the value out of this storage before the destruction starts, let the \
             destructor record the change and make it after the destruction, or, if the storage is destroyed beside \
             the value whose destructor changes it, let it be destroyed after that value (fields: declare it later; \
             variables: earlier)"
        );
        Err(self.check_failed(site, &msg, self.span))
    }

    /// The failure of the runtime check `id` with `msg` at `span`, as `oofrt_fail` writes it.
    pub(crate) fn check_failed(&self, id: InstrId, msg: &str, span: Span) -> Stop {
        let failure = self.check_failure(id, msg, span);
        self.wrong_check_proof(id, &failure).unwrap_or(failure)
    }

    /// The failure of the runtime check `id` as a native build reports it ([`Self::check_failed`]).
    fn check_failure(&self, id: InstrId, msg: &str, span: Span) -> Stop {
        let item = items::item_path(self.program, id.item);
        let failure = self.layouts.cx.failures.get(id).cloned().unwrap_or_default();
        let (module, span) = failure.called_at.unwrap_or((self.frame().module, span));
        let (file, line, col) = items::location(self.program, module, span.lo);
        let note = failure.note;
        Stop::Panic(format!("panic: runtime check {id} in {item} failed: {msg}\n  at {file}:{line}:{col}\n{note}"))
    }
}
