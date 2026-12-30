//! Link-count glue: `void oof_retain_N(T *p)` retains every link stored (by value) in a value of type `T`.
//!
//! A copy of a value that stores links needs one retain per copied link. MIR construction names the links of
//! structs and arrays individually, but not those in enum payloads and inline optionals, whose presence depends on
//! the variant held at run time; their retains name the whole value, and this glue visits the parts that are
//! present (the releases are part of the destruction glue, `destruction.rs`).

use std::fmt::Write as _;

use super::Cx;
use super::types::OptRepr;
use super::units::INTERNAL;
use crate::datastructures::layout::Metadata;
use crate::datastructures::types::ty::{TyId, TyKind};

impl<'a> Cx<'a> {
    /// The C statement retaining the links stored in the value `*ptr` of type `ty` (empty if it stores none).
    pub(crate) fn retain_links(&mut self, ty: TyId, ptr: &str) -> String {
        match self.kind(ty) {
            // an optional link is `none` or the link: one retain covers both, `none` has no root
            TyKind::Link { .. } | TyKind::Slice { .. } => self.count_link("oofrt_retain", ty, &format!("(*({ptr}))")),
            TyKind::Optional(inner) if self.opt_repr(*inner) != OptRepr::Tagged => {
                let inner = *inner;
                self.retain_links(inner, ptr)
            }
            _ if self.is_zst(ty) || !self.stores_counted_links(ty) => String::new(),
            _ => {
                let g = self.retain_glue(ty);
                format!("{g}({ptr});")
            }
        }
    }

    /// The C statement calling the link-count operation `op` (`oofrt_retain` or `oofrt_release`) for the link or
    /// slice value `e` of type `ty`; empty if the value never has a root.
    pub(crate) fn count_link(&self, op: &str, ty: TyId, e: &str) -> String {
        let root = self.link_root(ty, e);
        if root == "NULL" {
            return String::new();
        }
        let target = self.link_target(ty);
        let sfx = self.atomic_suffix(target);
        match self.headers.metadata() {
            Metadata::Header => format!("{op}{sfx}({root});"),
            // the count is the byte of the address (typed count updates, `hbc::start_roots`)
            Metadata::Table if sfx.is_empty() && self.points_to_start(ty) => format!("{op}_start({e});"),
            // the runtime finds the root and its count in one step
            Metadata::Table => format!("{op}_at{sfx}({});", self.counted_address(ty, e)),
        }
    }

    /// The C statement releasing the link or slice value `e` of type `ty` (`oofrt_release`); empty if the value
    /// never has a root, or if nothing observes the release (`RootHeaders::unread_link_target`).
    pub(crate) fn release_link(&self, ty: TyId, e: &str) -> String {
        if self.headers.unread_link_target(self.link_target(ty)) {
            return String::new();
        }
        self.count_link("oofrt_release", ty, e)
    }

    /// Whether the link value of type `ty` (possibly optional; not a slice) points to the first byte of a live start
    /// root whenever it is a link: its target type is a start link type.
    fn points_to_start(&self, ty: TyId) -> bool {
        match self.kind(ty) {
            TyKind::Optional(inner) => self.points_to_start(*inner),
            TyKind::Link { target, .. } => self.headers.start_link(*target),
            _ => false,
        }
    }

    /// With the metadata in a table: C expression of the address whose root the link-like value `e` of type `ty`
    /// counts against; `NULL` for `none` and for an empty slice, which refers to no storage (see
    /// `oofrt_slice_root`).
    fn counted_address(&self, ty: TyId, e: &str) -> String {
        match self.kind(ty) {
            TyKind::Optional(inner) => self.counted_address(*inner, e),
            TyKind::Slice { .. } => format!("({e}).len ? (const void *)({e}).ptr : NULL"),
            _ => e.to_string(),
        }
    }

    /// Whether the end of a block of `sal.heap` for values of type `ty` looks for the links stored in its places
    /// ([`Cx::own_links`]).
    pub(crate) fn looks_for_links_in(&self, ty: TyId) -> bool {
        self.headers.counted_by_value(ty) && self.stores_counted_links(ty)
    }

    /// The C statements adding the number of links stored in the value `*ptr` of type `ty` that lead into the root `h` to
    /// `n` (empty if it stores none). A place that holds no value is zero, and stores no link.
    pub(crate) fn own_links(&mut self, ty: TyId, ptr: &str) -> String {
        match self.kind(ty) {
            TyKind::Link { .. } | TyKind::Slice { .. } if self.link_root(ty, &format!("(*({ptr}))")) != "NULL" => {
                format!("n += oofrt_root_at({}) == h;", self.counted_address(ty, &format!("(*({ptr}))")))
            }
            TyKind::Optional(inner) if self.opt_repr(*inner) != OptRepr::Tagged => {
                let inner = *inner;
                self.own_links(inner, ptr)
            }
            TyKind::Link { .. } | TyKind::Slice { .. } => String::new(),
            _ if self.is_zst(ty) || !self.stores_counted_links(ty) => String::new(),
            _ => {
                let g = self.own_links_glue(ty);
                format!("n += {g}({ptr}, h);")
            }
        }
    }

    /// Name of the glue `uint64_t g(T *p, const oofrt_header *h)` for the links in a value of type `ty` that lead into
    /// the root `h` ([`Cx::own_links`]), requesting its emission.
    fn own_links_glue(&mut self, ty: TyId) -> String {
        let name = format!("oof_own_links_{}", ty.0);
        if self.own_links_done.insert(ty) {
            let cty = self.cty_ref(ty);
            let _ = writeln!(self.glue_protos, "{INTERNAL} uint64_t {name}({cty} *p, const oofrt_header *h);");
            self.own_links_queue.push(ty);
        }
        name
    }

    /// Emits the body of the glue of `ty` that counts its links into a root.
    pub(crate) fn gen_own_links_glue(&mut self, ty: TyId) {
        let cty = self.cty(ty);
        let mut b = String::new();
        self.visit_parts(ty, &mut b, &mut |cx, b, part| {
            let s = cx.own_links(part.ty, part.ptr);
            if !s.is_empty() {
                let _ = writeln!(b, "{}{s}", part.indent);
            }
        });
        let head = format!("uint64_t oof_own_links_{}({cty} *p, const oofrt_header *h)", ty.0);
        self.define_glue(format!("{INTERNAL} {head} {{\n    uint64_t n = 0;\n{b}    return n;\n}}\n"));
    }

    /// Name of the retain glue of `ty`, requesting its emission.
    fn retain_glue(&mut self, ty: TyId) -> String {
        if let Some(name) = self.retain_names.get(&ty) {
            return name.clone();
        }
        let name = format!("oof_retain_{}", ty.0);
        let cty = self.cty_ref(ty);
        let _ = writeln!(self.glue_protos, "{INTERNAL} void {name}({cty} *p);");
        self.retain_names.insert(ty, name.clone());
        self.retain_queue.push(ty);
        name
    }

    /// Emits the body of the retain glue of `ty`.
    pub(crate) fn gen_retain_glue(&mut self, ty: TyId) {
        let name = self.retain_names[&ty].clone();
        let cty = self.cty(ty);
        let mut b = String::new();
        self.visit_parts(ty, &mut b, &mut |cx, b, part| {
            let s = cx.retain_links(part.ty, part.ptr);
            if !s.is_empty() {
                let _ = writeln!(b, "{}{s}", part.indent);
            }
        });
        self.define_glue(format!("{INTERNAL} void {name}({cty} *p) {{\n{b}}}\n"));
    }
}
