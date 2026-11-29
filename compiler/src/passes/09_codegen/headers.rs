//! Header expressions and allocation calls of heap roots. Which metadata fields the header of the roots of a
//! type holds is decided by hybrid borrow checking ([`RootHeaders`], `passes::hbc::headers`); all generated code
//! that names the header of a heap root, allocates or frees one goes through these functions, so that the header
//! is always found at the distance its layout says, and roots without header are never asked for one.
//!
//! [`RootHeaders`]: crate::datastructures::layout::RootHeaders

use super::Cx;
use crate::datastructures::types::ty::TyId;

impl Cx<'_> {
    /// C expression of the header of the heap object `o` (a non-null payload pointer) of type `target`, or `None`
    /// if objects of the type have no header.
    pub(crate) fn object_header(&self, target: TyId, o: &str) -> Option<String> {
        let words = self.headers.object(target).words();
        (words > 0).then(|| format!("oofrt_header_at({o}, {words})"))
    }

    /// [`Self::object_header`] for the ownership operations: `None` also if the header has no ownership parent.
    pub(crate) fn object_parent_header(&self, target: TyId, o: &str) -> Option<String> {
        self.object_header(target, o).filter(|_| self.headers.object(target).has_parent())
    }

    /// C expression of the root header of the heap object the owner expression `owner` (possibly null) points to;
    /// `NULL` for types without header.
    pub(crate) fn object_root(&self, target: TyId, owner: &str) -> String {
        null_safe_header(owner, self.headers.object(target).words())
    }

    /// C expression of the root header of the element storage `data` (possibly null) of a growable array `[elem]`;
    /// `NULL` for storage without header.
    pub(crate) fn storage_root(&self, elem: TyId, data: &str) -> String {
        null_safe_header(data, self.headers.buffer(elem).words())
    }

    /// [`Self::storage_root`] for the ownership operations: `None` if the header has no ownership parent.
    pub(crate) fn storage_parent_header(&self, elem: TyId, data: &str) -> Option<String> {
        self.headers.buffer(elem).has_parent().then(|| self.storage_root(elem, data))
    }

    /// C expression allocating a heap object of type `target` with the given size and alignment expressions.
    pub(crate) fn alloc_call(&self, target: TyId, size: &str, align: &str) -> String {
        format!("oofrt_alloc({size}, {align}, {})", self.headers.object(target).words())
    }

    /// C statement freeing the heap object `o` of type `target`.
    pub(crate) fn free_call(&self, target: TyId, o: &str) -> String {
        format!("oofrt_free({o}, {});", self.headers.object(target).words())
    }

    /// C statement freeing the element storage of the growable array `buf` (a pointer to the handle) of `[elem]`.
    pub(crate) fn buffer_free_call(&self, elem: TyId, buf: &str) -> String {
        format!("oofrt_buffer_free({buf}, {});", self.headers.buffer(elem).words())
    }

    /// C statement freeing the element storage `data` (its payload address) of a growable array of `[elem]`, without
    /// clearing a handle.
    pub(crate) fn storage_free_call(&self, elem: TyId, data: &str) -> String {
        format!("oofrt_free({data}, {});", self.headers.buffer(elem).words())
    }

    /// C statement growing the growable array `buf` (an `oofrt_buffer` lvalue) of `[elem]` by one free slot;
    /// `elem_layout` are the size and alignment arguments, `holder` the header expression of the root holding the
    /// handle and `site` the site expression of the relocation check. Storage whose header has no ownership parent
    /// records no holder, and no relocation check inspects storage without header.
    pub(crate) fn reserve_one(&self, elem: TyId, buf: &str, elem_layout: &str, holder: &str, site: &str) -> String {
        let layout = self.headers.buffer(elem);
        let owner = if layout.has_parent() { self.storage_owner(holder) } else { "NULL".to_string() };
        let site = if layout.words() > 0 { site } else { "NULL" };
        format!("oofrt_buffer_reserve_one(&{buf}, {elem_layout}, {}, {owner}, {site});", layout.words())
    }
}

/// C expression of the header of `words` fields in front of the payload `payload` (possibly null).
fn null_safe_header(payload: &str, words: u32) -> String {
    if words == 0 { "NULL".to_string() } else { format!("oof_hdr({payload}, {words})") }
}
