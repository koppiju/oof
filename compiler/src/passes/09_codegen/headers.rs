//! Header expressions and allocation calls of heap roots, and the variables that are roots. Which metadata fields
//! the roots of a type use is decided by hybrid borrow checking ([`RootHeaders`], `passes::hbc::headers`); all
//! generated code that names the header of a root, allocates or frees one goes through these functions, so that
//! the metadata is always found where its layout says, and roots without metadata are never asked for any.
//!
//! A "header expression" is a C expression of type `oofrt_header *` that names a root to the runtime. With
//! [`Metadata::Header`] it points to the header in front of a heap root or next to a variable; with
//! [`Metadata::Table`] it is the address of the root itself, the key of its metadata in the table of the runtime
//! (`oofrt_table.h`). The runtime's functions for heap roots take the same arguments in both cases, so only the
//! code for variables differs here.
//!
//! [`RootHeaders`]: crate::datastructures::layout::RootHeaders

use std::fmt::Write as _;

use super::Cx;
use super::units::DataDef;
use crate::datastructures::layout::Metadata;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyId;

/// The C definition (without storage class and name) of the storage of a variable of C type `cty` that is a root:
/// the value is the member `v`. With the metadata in a table the variable starts a granule of its own.
fn variable_storage(metadata: Metadata, cty: &str) -> String {
    format!("struct {}", variable_members(metadata, cty))
}

/// The member list (`{ ... }`) of [`variable_storage`].
fn variable_members(metadata: Metadata, cty: &str) -> String {
    match metadata {
        Metadata::Header => format!("{{ oofrt_frame_header h; {cty} v; }}"),
        Metadata::Table => format!("{{ _Alignas(OOFRT_GRANULE) {cty} v; }}"),
    }
}

/// The header expression of the variable with the C name `name` defined as [`variable_storage`].
fn variable_root(metadata: Metadata, name: &str) -> String {
    match metadata {
        Metadata::Header => format!("({name}.h.words)"),
        Metadata::Table => format!("((oofrt_header *)&{name})"),
    }
}

impl Cx<'_> {
    /// The C declaration of the local `_{local}` of C type `cty` stored as a root (`_{local}_r`, its value is
    /// `_{local}_r.v`), with its initial metadata: a frame root, unlocked if it is shared-mutable (`sync`).
    pub(crate) fn frame_root_decl(&self, local: u32, cty: &str, sync: bool) -> String {
        let storage = variable_storage(self.headers.metadata(), cty);
        match self.headers.metadata() {
            Metadata::Header => format!("{storage} _{local}_r = {{{}}};", frame_header(sync)),
            Metadata::Table => format!("{storage} _{local}_r; {}", self.frame_root_reset(local, sync)),
        }
    }

    /// The C type of the storage of a variable of type `ty` stored as a root (an unnamed struct, for the checks of
    /// the layouts other backends compute, `passes::llvm`).
    pub(crate) fn frame_storage_type(&mut self, ty: TyId) -> String {
        let cty = self.cty(ty);
        variable_storage(self.headers.metadata(), &cty)
    }

    /// The header expression of the local `_{local}` stored as a root.
    pub(crate) fn frame_root(&self, local: u32) -> String {
        variable_root(self.headers.metadata(), &format!("_{local}_r"))
    }

    /// C statement giving the local `_{local}` stored as a root its initial metadata again (its storage starts
    /// anew).
    pub(crate) fn frame_root_reset(&self, local: u32, sync: bool) -> String {
        match self.headers.metadata() {
            Metadata::Header => format!("_{local}_r.h = {};", frame_header(sync)),
            Metadata::Table => format!("oofrt_variable_enter(&_{local}_r, sizeof _{local}_r, {sync}, true);"),
        }
    }

    /// C statement that ends the storage of the local `_{local}` stored as a root when its function returns, if
    /// one is needed: its metadata leaves the table.
    pub(crate) fn frame_root_end(&self, local: u32) -> Option<String> {
        (self.headers.metadata() == Metadata::Table).then(|| format!("oofrt_root_leave(&_{local}_r);"))
    }

    /// The definition of the rooted global `def` of C type `cty` ([`Cx::rooted_global`]), a root of
    /// its own: its value is `oof_g_N.v`, next to its metadata — the lock of a `sync` global, the views of `lock`
    /// blocks and arms of another (thread-local for a `@tls` one). Its storage type is named (`struct oof_gs_N`), so
    /// that the units of a split program declare the global with the type that defines it.
    pub(crate) fn rooted_global_def(&mut self, def: DefId, cty: &str) -> DataDef {
        let tag = format!("oof_gs_{}", def.0);
        let _ = writeln!(self.defs, "struct {tag} {};", variable_members(self.headers.metadata(), cty));
        let storage = if self.typed.tls_statics.contains(&def) { "OOFPORT_TLS " } else { "" };
        let decl = format!("{storage}struct {tag} oof_g_{}", def.0);
        let sync = self.typed.sync_statics.contains(&def);
        let init = match self.headers.metadata() {
            // the other globals start without views or owner: zero
            Metadata::Header if sync => Some("{OOFRT_SMU_GLOBAL_HEADER}".to_string()),
            Metadata::Header | Metadata::Table => None,
        };
        DataDef::internal(decl, init)
    }

    /// The header expression of the rooted global `def`.
    pub(crate) fn global_root(&self, def: DefId) -> String {
        variable_root(self.headers.metadata(), &format!("oof_g_{}", def.0))
    }

    /// C statement that gives the rooted global `def` its initial metadata before the globals of its group are
    /// initialized (every thread's `oof_init_tls` for a `@tls` one), if it does not have it from its definition.
    pub(crate) fn rooted_global_enter(&self, def: DefId) -> Option<String> {
        let sync = self.typed.sync_statics.contains(&def);
        (self.headers.metadata() == Metadata::Table)
            .then(|| format!("oofrt_variable_enter(&oof_g_{0}, sizeof oof_g_{0}, {sync}, false);", def.0))
    }

    /// C statement that ends the metadata of the rooted global `def` with its storage (after the globals of its
    /// group are destroyed), if one is needed. A `sync` global's storage lasts until the process ends.
    pub(crate) fn rooted_global_leave(&self, def: DefId) -> Option<String> {
        let sync = self.typed.sync_statics.contains(&def);
        (self.headers.metadata() == Metadata::Table && !sync).then(|| format!("oofrt_root_leave(&oof_g_{});", def.0))
    }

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
        if self.headers.start_root(target) {
            return format!("oofrt_alloc_start({size}, {align})");
        }
        format!("oofrt_alloc({size}, {align}, {})", self.headers.object(target).words())
    }

    /// C statement freeing the heap object `o` of type `target`.
    pub(crate) fn free_call(&self, target: TyId, o: &str) -> String {
        if self.headers.start_root(target) {
            return format!("oofrt_free_start({o});");
        }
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
        format!("oofrt_buffer_reserve_one(&{buf}, {});", self.growth_args(elem, elem_layout, holder, site))
    }

    /// C expression (a `bool`) growing the growable array `buf` of `[elem]` by `extra` free slots without
    /// panicking when no memory is left (`buffer_reserve`); the other arguments are those of [`Self::reserve_one`].
    pub(crate) fn try_reserve(&self, elem: TyId, buf: &str, extra: &str, elem_layout: &str, holder: &str, site: &str) -> String {
        format!("oofrt_buffer_try_reserve(&{buf}, {extra}, {})", self.growth_args(elem, elem_layout, holder, site))
    }

    /// The arguments of the runtime's growth functions after the handle (and count): layout, header words, storage
    /// owner and relocation check site.
    fn growth_args(&self, elem: TyId, elem_layout: &str, holder: &str, site: &str) -> String {
        let layout = self.headers.buffer(elem);
        let owner = if layout.has_parent() { self.storage_owner(holder) } else { "NULL".to_string() };
        let site = if layout.words() > 0 { site } else { "NULL" };
        format!("{elem_layout}, {}, {owner}, {site}", layout.words())
    }
}

/// The initial header of a local stored with a header: unlocked for a shared-mutable variable.
fn frame_header(sync: bool) -> &'static str {
    if sync { "OOFRT_SMU_FRAME_HEADER" } else { "OOFRT_FRAME_HEADER" }
}

/// C expression of the header of the heap root with `words` metadata fields at `payload` (possibly null).
fn null_safe_header(payload: &str, words: u32) -> String {
    if words == 0 { "NULL".to_string() } else { format!("oof_hdr({payload}, {words})") }
}
