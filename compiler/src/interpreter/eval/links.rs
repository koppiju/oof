//! Link counting (`l`) and the roots it counts against (book: `hbc/links-views.md`): which storage the C runtime
//! registers as a root, the count updates of links and slices, and the lifetime check `L`/`R` of a root.
//!
//! The interpreter counts exactly the links the C code counts: a link whose target type is counted
//! (`link_repr`), into storage registered as a root (`roots.rs`); empty slices and links to values without storage
//! refer to no root; releases of links whose count nothing reads are left out (`RootHeaders::unread_link_target`).

use super::places::{PlaceRef, PlaceTy};
use super::{Machine, OrFault};
use crate::datastructures::ir::mir::{InstrId, Place};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::interpreter::layout::Member;
use crate::interpreter::limits::Run;
use crate::interpreter::memory::Addr;
use crate::interpreter::values::Val;
use crate::passes::codegen::OptRepr;

/// The message of a failed lifetime check (`oofrt_check_unlinked`).
const LINKED: &str = "the object is destroyed or relocated while links to it still exist";

impl<'a> Machine<'a> {
    /// Registers the new heap object at `object` of type `target` as a root if objects of its type have metadata
    /// (a header, or a count kept as a start root); a `sync` object starts unlocked.
    pub(crate) fn enter_object(&mut self, object: Addr, target: TyId) {
        let headers = self.layouts.cx.headers;
        if headers.object(target).words() > 0 || headers.start_root(target) {
            let sync = matches!(self.layouts.kind(target), TyKind::Sync { .. });
            self.roots.enter_alloc(object, if sync { super::SMU_UNLOCKED } else { 0 });
        }
    }

    /// Registers the new element storage at `data` of a growable array of `elem` as a root if its type has
    /// metadata.
    pub(crate) fn enter_storage(&mut self, data: Addr, elem: TyId) {
        if self.layouts.cx.headers.buffer(elem).words() > 0 {
            self.roots.enter_alloc(data, 0);
        }
    }

    /// Frees the heap block at `addr`, ending its root.
    pub(crate) fn free_heap(&mut self, addr: Addr) -> Run<()> {
        self.roots.leave_alloc(addr);
        self.mem.free(addr).or_fault(self)
    }

    /// The address of the storage of the place `p`: its own, or the first element of an unsized slice or array
    /// target.
    pub(crate) fn storage_address(&mut self, p: PlaceRef) -> Run<Addr> {
        match p.ty {
            PlaceTy::Ty(_) | PlaceTy::Variant { .. } => Ok(p.addr),
            PlaceTy::SliceTarget { slice, fat, .. } => self.read_member_addr(fat, slice, Member::Ptr),
            PlaceTy::BufferTarget { buffer, buf, .. } => self.read_member_addr(buf, buffer, Member::Data),
        }
    }

    /// The key of the root containing the place `place`, if it lies in a registered root.
    pub(crate) fn place_root(&mut self, place: &Place) -> Run<Option<Addr>> {
        let p = self.place(place)?;
        let at = self.storage_address(p)?;
        Ok(self.roots.root_at(at))
    }

    /// The lifetime check (`L`, `R`) of the root `root` (none: nothing to check) at the site `site` of the current
    /// statement: no counted link may point into it.
    pub(crate) fn check_root_unlinked(&mut self, root: Option<Addr>, site: InstrId) -> Run<()> {
        self.check_root_linked_at_most(root, 0, site)
    }

    /// The lifetime check of the test of `unlinked` through a counted link (D130): up to `path` links may point into
    /// the root, being the access path itself.
    pub(crate) fn check_root_linked_at_most(&mut self, root: Option<Addr>, path: i64, site: InstrId) -> Run<()> {
        match root {
            Some(key) if self.roots.meta(key).count > path => Err(self.check_failed(site, LINKED, self.span)),
            _ => Ok(()),
        }
    }

    /// Whether values of the type are links or slices (possibly optional): the values count updates apply to.
    pub(crate) fn is_link_like(&self, ty: TyId) -> bool {
        match self.layouts.kind(ty) {
            TyKind::Link { .. } | TyKind::Slice { .. } => true,
            TyKind::Optional(inner) => {
                self.layouts.opt_repr(*inner) != OptRepr::Tagged
                    && matches!(self.layouts.kind(*inner), TyKind::Link { .. } | TyKind::Slice { .. })
            }
            _ => false,
        }
    }

    /// The address a counted link or slice value `v` of type `ty` counts against: none for `none`, an empty slice,
    /// a link to a value without storage, an uncounted link, or (for a release, `delta < 0`) a link whose count
    /// nothing reads (`codegen::link_glue::count_link`, `release_link`).
    fn counted_address(&mut self, ty: TyId, v: &Val, delta: i64) -> Option<Addr> {
        let cx = &self.layouts.cx;
        let link = match self.layouts.kind(ty) {
            TyKind::Optional(inner) => *inner,
            _ => ty,
        };
        let (target, addr) = match self.layouts.kind(link) {
            TyKind::Link { target, .. } if cx.link_repr.is_counted(*target) && !cx.is_zst(*target) => {
                let target = *target;
                (target, self.link_target(link, v))
            }
            TyKind::Slice { elem, .. } if !cx.is_zst(*elem) => {
                let elem = *elem;
                let (ptr, len) = self.slice_parts(link, v);
                (elem, if len == 0 { Addr::NULL } else { ptr })
            }
            _ => return None,
        };
        let unread = delta < 0 && self.layouts.cx.headers.unread_link_target(target);
        (!unread && !addr.is_null()).then_some(addr)
    }

    /// The root the counted link or slice value `v` of type `ty` points into, if any (`codegen`'s `link_root`).
    pub(crate) fn link_root(&mut self, ty: TyId, v: &Val) -> Option<Addr> {
        let addr = self.counted_address(ty, v, 1)?;
        self.roots.root_at(addr)
    }

    /// Adds `delta` to the count of the root the link or slice value `v` of type `ty` points into, if the link is
    /// counted (`oofrt_retain_at`, `oofrt_release_at`).
    pub(crate) fn count_link(&mut self, ty: TyId, v: &Val, delta: i64) -> Run<()> {
        if let Some(addr) = self.counted_address(ty, v, delta)
            && let Some(root) = self.roots.root_at(addr)
        {
            self.roots.meta(root).count += delta;
        }
        Ok(())
    }

    /// `Retain(link)`: the links the value at `link` stores now count — the value itself if it is a link, else the
    /// links among its inline parts (the retain glue).
    pub(crate) fn retain(&mut self, link: &Place) -> Run<()> {
        let p = self.place(link)?;
        let Some(ty) = p.sized() else { return Ok(()) };
        let enter = |m: &Self, t: TyId| !m.layouts.cx.is_zst(t) && m.layouts.cx.stores_counted_links(t);
        self.walk((p.addr, ty), false, &enter, &mut |m, addr, ty| {
            if !m.is_link_like(ty) {
                return Ok(true);
            }
            let v = m.read(ty, addr)?;
            m.count_link(ty, &v, 1)?;
            Ok(false)
        })
    }

    /// `Release(link)`: the link at `link` no longer counts.
    pub(crate) fn release(&mut self, link: &Place) -> Run<()> {
        let p = self.place(link)?;
        match p.sized() {
            Some(ty) if self.is_link_like(ty) => {
                let v = self.read(ty, p.addr)?;
                self.count_link(ty, &v, -1)
            }
            _ => Ok(()),
        }
    }

    /// `Replace(new, old)`: the link at `new` counts and the link at `old` no longer does, unless both point to the
    /// same address (then the counts stay as they are).
    pub(crate) fn replace_link(&mut self, new: &Place, old: &Place) -> Run<()> {
        let (n, o) = (self.place(new)?, self.place(old)?);
        let (Some(nty), Some(oty)) = (n.sized(), o.sized()) else { return Ok(()) };
        let (nv, ov) = (self.read(nty, n.addr)?, self.read(oty, o.addr)?);
        let (na, oa) = (self.counted_address(nty, &nv, 1), self.counted_address(oty, &ov, -1));
        if na.is_some() && oa.is_some() && self.link_target(nty, &nv) == self.link_target(oty, &ov) {
            return Ok(());
        }
        self.count_link(nty, &nv, 1)?;
        self.count_link(oty, &ov, -1)
    }
}
