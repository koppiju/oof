//! The isolation check `T` (book: `concurrency.md`, "Isolation"): a value that moves into a task, or that a task
//! uses by link, must not contain a link to storage outside of it, and no counted link from outside may point into
//! the objects it owns (`oofrt_iso_*`).
//!
//! The walk collects the roots of the objects and element storage the value owns, and the roots of the links it
//! stores; then every link must point into a collected root (or into the value's own root, or into shared-mutable
//! storage), and the count of every collected root must be the number of links the value itself holds into it.

use super::{Machine, OrFault};
use crate::datastructures::ir::mir::{InstrId, Place};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::interpreter::layout::Member;
use crate::interpreter::limits::Run;
use crate::interpreter::memory::{Addr, AllocKind};
use crate::interpreter::values::Val;
use crate::interpreter::views;

/// The roots of a value and the roots its links point into (`oofrt_iso`).
#[derive(Default)]
struct Isolation {
    /// the roots of the objects and element storage the value owns
    roots: Vec<Addr>,
    /// the root of every counted link the value stores
    links: Vec<Addr>,
}

impl<'a> Machine<'a> {
    /// `CheckIsolated(place)`: the value at `place` is isolated.
    pub(crate) fn check_isolated(&mut self, place: &Place, site: InstrId) -> Run<()> {
        let p = self.place(place)?;
        let Some(ty) = p.sized() else { return Ok(()) };
        let mut iso = Isolation::default();
        self.isolation_walk(p.addr, ty, &mut iso)?;
        self.finish_isolation(&iso, None, site)
    }

    /// The isolation check of the argument `v` of type `ty` of a task that starts: of the target of a link, or of
    /// the value moved into the task.
    pub(crate) fn check_value_isolated(&mut self, ty: TyId, v: &Val, site: InstrId) -> Run<()> {
        let mut iso = Isolation::default();
        if let TyKind::Link { target, .. } = self.layouts.kind(ty) {
            let target = *target;
            let own = self.link_root(ty, v);
            let at = self.link_target(ty, v);
            self.isolation_walk(at, target, &mut iso)?;
            return self.finish_isolation(&iso, own, site);
        }
        // the value lives in the caller's operands: walk a copy of it
        let size = self.layouts.size(ty);
        let copy = self.mem.alloc(AllocKind::Heap, size.max(1)).or_fault(self)?;
        self.write_bytes(copy, ty, v)?;
        let walked = self.isolation_walk(copy, ty, &mut iso);
        self.mem.free(copy).or_fault(self)?;
        walked?;
        self.finish_isolation(&iso, None, site)
    }

    /// Collects the roots of the value of type `ty` at `addr` (`c_parts`'s isolation glue).
    fn isolation_walk(&mut self, addr: Addr, ty: TyId, iso: &mut Isolation) -> Run<()> {
        let enter = |m: &Self, t: TyId| m.layouts.cx.needs_isolation_glue(t);
        self.walk((addr, ty), true, &enter, &mut |m, addr, ty| {
            if m.is_link_like(ty) {
                let v = m.read(ty, addr)?;
                iso.links.extend(m.link_root(ty, &v));
                return Ok(false);
            }
            let storage = match m.layouts.kind(ty) {
                // the contents of shared-mutable storage are not part of the value
                TyKind::Sync { .. } => return Ok(false),
                TyKind::Owner { target, .. } => {
                    let target = *target;
                    if matches!(m.layouts.kind(target), TyKind::Sync { .. }) || m.layouts.is_zst(target) {
                        return Ok(false);
                    }
                    m.mem.read_addr(addr).or_fault(m)?
                }
                TyKind::Buffer(_) => m.read_member_addr(addr, ty, Member::Data)?,
                _ => return Ok(true),
            };
            if !storage.is_null() {
                iso.roots.extend(m.roots.root_at(storage).filter(|r| *r == storage));
            }
            Ok(true)
        })
    }

    /// `oofrt_iso_finish`: fails at `site` if a link of the value points outside of it, or a counted link from
    /// outside points into it. `own`: the root of a value used by link.
    fn finish_isolation(&mut self, iso: &Isolation, own: Option<Addr>, site: InstrId) -> Run<()> {
        let mut internal = vec![0i64; iso.roots.len()];
        for link in &iso.links {
            match iso.roots.iter().position(|r| r == link) {
                Some(k) => internal[k] += 1,
                None if Some(*link) == own || self.is_sync_root(*link) => {}
                None => {
                    let why = "the value is not isolated: it contains a link to storage outside of it";
                    return Err(self.check_failed(site, why, self.span));
                }
            }
        }
        if own.is_some_and(|r| self.is_read_by_tasks(r)) {
            return Ok(());
        }
        for (root, inside) in iso.roots.iter().zip(&internal) {
            self.audit_read(*root)?;
            if self.roots.get(*root).map_or(0, |m| m.count) != *inside {
                let why = "the value is not isolated: a link from outside points into it";
                return Err(self.check_failed(site, why, self.span));
            }
        }
        Ok(())
    }

    /// Whether the root is shared-mutable storage.
    fn is_sync_root(&self, root: Addr) -> bool {
        self.roots.get(root).is_some_and(|m| views::thread_views(m.views) >= views::SMU)
    }

    /// Whether running tasks hold shared views on the root (`oofrt_is_read_by_tasks`).
    fn is_read_by_tasks(&self, root: Addr) -> bool {
        let thread = self.roots.get(root).map_or(0, |m| views::thread_views(m.views));
        thread > 0 && thread < views::SMU
    }
}
