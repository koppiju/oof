//! Header expressions and allocation functions of heap roots. Whether the roots of a type carry a metadata
//! header is decided by hybrid borrow checking ([`HeaderlessRoots`], `passes::hbc::headers`); all generated code
//! that names the header of a heap root, allocates or frees one goes through these functions, so that roots
//! without header are never asked for one.
//!
//! The isolation glue (`concurrency.rs`) is the exception: programs that start contexts keep all headers.

use super::Cx;
use crate::datastructures::types::ty::TyId;

impl Cx<'_> {
    /// C expression of the header of the heap object `o` (a non-null payload pointer) of type `target`, or `None`
    /// if objects of the type have no header.
    pub(crate) fn object_header(&self, target: TyId, o: &str) -> Option<String> {
        (!self.headerless.object(target)).then(|| format!("oofrt_header_of({o})"))
    }

    /// C expression of the root header of the heap object the owner expression `owner` (possibly null) points to;
    /// `NULL` for types without header.
    pub(crate) fn object_root(&self, target: TyId, owner: &str) -> String {
        if self.headerless.object(target) { "NULL".to_string() } else { format!("oof_hdr({owner})") }
    }

    /// C expression of the root header of the element storage `data` (possibly null) of a growable array `[elem]`;
    /// `NULL` for storage without header.
    pub(crate) fn storage_root(&self, elem: TyId, data: &str) -> String {
        if self.headerless.buffer(elem) { "NULL".to_string() } else { format!("oof_hdr({data})") }
    }

    /// The runtime function allocating a heap object of type `target`.
    pub(crate) fn alloc_fn(&self, target: TyId) -> &'static str {
        if self.headerless.object(target) { "oofrt_alloc_bare" } else { "oofrt_alloc" }
    }

    /// The runtime function freeing a heap object of type `target`.
    pub(crate) fn free_fn(&self, target: TyId) -> &'static str {
        if self.headerless.object(target) { "oofrt_free_bare" } else { "oofrt_free" }
    }

    /// The runtime function freeing the element storage of a growable array `[elem]`.
    pub(crate) fn buffer_free_fn(&self, elem: TyId) -> &'static str {
        if self.headerless.buffer(elem) { "oofrt_buffer_free_bare" } else { "oofrt_buffer_free" }
    }

    /// C statement growing the growable array `buf` (an `oofrt_buffer` lvalue) of `[elem]` by one free slot;
    /// `elem_layout` are the size and alignment arguments, `holder` the header expression of the root holding the
    /// handle and `site` the site expression of the relocation check (both unused for storage without header:
    /// it records no holder, and no relocation check inspects it).
    pub(crate) fn reserve_one(&self, elem: TyId, buf: &str, elem_layout: &str, holder: &str, site: &str) -> String {
        if self.headerless.buffer(elem) {
            return format!("oofrt_buffer_reserve_one_bare(&{buf}, {elem_layout});");
        }
        let owner = self.storage_owner(holder);
        format!("oofrt_buffer_reserve_one(&{buf}, {elem_layout}, {owner}, {site});")
    }
}
