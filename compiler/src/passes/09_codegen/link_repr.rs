//! Links at run time: which links are counted, and how links are represented in C.
//!
//! # Counted links
//!
//! A link counts against the storage root that contains its target — if that root has metadata. Hybrid borrow
//! checking often proves for a whole program that no root a link of some target type `T` can point into has any:
//! the heap roots of the types involved got none (`hbc::headers`), the linked locals are uncounted roots. Then no
//! link `&T` / `&mut T` has a root at run time, and retains and releases of such links are omitted, and so is the
//! release glue of values that store only such links (there is no destruction-time walk over them).
//!
//! A link target type is *counted* if the program creates a link of that target type (`Rvalue::Link`) to a place
//! whose root expression is not the null constant. The root expression of a place reached through an uncounted
//! link is null, so the decision is a fixpoint: starting with every target type uncounted, [`decide`] marks target
//! types counted until no creation of an uncounted link has a root. A link created to the target of a raw pointer
//! has the root that contains its address, looked up at run time ([`Cx::with_exposed_root`]). Target types are
//! counted outright if links of them cross the boundary to C (an extern function's parameter or result stores
//! one) or the program starts a context (context environments and isolation glue read the roots of links). The
//! links to shared-mutable storage `&sync T` and `&mut sync T` take the decision of `&T`: the writable one converts
//! to the read-only one, so both need the same representation.
//!
//! *Soundness.* Every link value is made by a link creation and then copied, moved or projected. By induction over
//! the execution of the program, every value of an uncounted link type has no root: a creation of an uncounted
//! type has a null root expression (by the fixpoint), and a link derived from a place behind an uncounted link
//! has the null root of that place. Omitting operations on a root that is always null changes nothing observable:
//! the runtime treats a null root as "no metadata" (retains and releases do nothing, checks pass).
//!
//! # Representation
//!
//! With the metadata in a table ([`Metadata::Table`]) a link is the C pointer `T*` to its target and a slice the
//! pair of a pointer and a length: values that store links have the declared C layout. The root of a counted link
//! is found from its address when an operation needs it ([`Cx::link_root`], runtime: `oofrt_root_at`).
//!
//! With headers ([`Metadata::Header`]) a counted link is the pair `oofrt_link { ptr, root }`, where `root` is the
//! header of the root containing the target (`NULL` if that root has no header), and a slice carries its root as
//! well; only uncounted links are plain pointers (*thin links*, D135).

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

use super::Cx;
use crate::datastructures::ir::mir::{Callee, TerminatorKind};
use crate::datastructures::layout::Metadata;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};

/// The runtime's static empty growable array (`oofrt_empty_buffer`), which every read-only link `&[T]` made from the
/// empty list `[]` points to (`mir::Const::EmptySequence`). It has no header: such links are uncounted, and nothing
/// writes through a read-only link.
pub(crate) const EMPTY_BUFFER: &str = "oofrt_empty_buffer";

/// The link target types whose links are counted, and the representation of links that follows from it.
#[derive(Debug, Clone, Default)]
pub(crate) struct LinkRepr {
    /// every link is counted (no decision has been made, or the program starts contexts)
    all_counted: bool,
    /// the counted target types, as their [`LinkRepr::decided`] types
    counted: HashSet<TyId>,
    /// the shared-mutable types `sync T` / `mut sync T` of the program, each with the type `T` in it
    shared: HashMap<TyId, TyId>,
    metadata: Metadata,
}

impl LinkRepr {
    /// Every link is counted.
    pub(crate) fn all_counted(metadata: Metadata) -> LinkRepr {
        LinkRepr { all_counted: true, metadata, ..LinkRepr::default() }
    }

    /// The type whose decision applies to links with target type `target`: `T` for `sync T` and `mut sync T`. A
    /// writable link to shared-mutable storage converts to a read-only one, and a lock binding links the `T` inside,
    /// so these links must agree on being counted (and on their C representation).
    fn decided(&self, target: TyId) -> TyId {
        self.shared.get(&target).copied().unwrap_or(target)
    }

    /// Whether links with target type `target` may have a root.
    pub(crate) fn is_counted(&self, target: TyId) -> bool {
        self.all_counted || self.counted.contains(&self.decided(target))
    }

    /// Marks links with target type `target` as counted; whether that is new.
    fn count(&mut self, target: TyId) -> bool {
        let t = self.decided(target);
        self.counted.insert(t)
    }

    /// Whether links with target type `target` are plain C pointers.
    pub(crate) fn is_thin(&self, target: TyId) -> bool {
        self.metadata == Metadata::Table || !self.is_counted(target)
    }
}

/// Decides which links of the program of `cx` are counted (see the module documentation). `cx` is a scratch
/// context: deciding translates places, which requests type definitions as a side effect.
pub(crate) fn decide(cx: &mut Cx) -> LinkRepr {
    let metadata = cx.headers.metadata();
    let mut defs: Vec<_> = cx.bodies.keys().copied().collect();
    defs.sort();
    if defs.iter().any(|d| starts_context(cx, *d)) {
        return LinkRepr::all_counted(metadata);
    }
    cx.link_repr = LinkRepr { all_counted: false, shared: shared_types(cx), metadata, ..LinkRepr::default() };
    for target in extern_link_targets(cx, &defs) {
        cx.link_repr.count(target);
    }
    loop {
        let mut grown = false;
        for d in &defs {
            let body = &cx.bodies[d];
            for target in cx.rooted_link_targets(body) {
                grown |= cx.link_repr.count(target);
            }
        }
        if !grown {
            return std::mem::take(&mut cx.link_repr);
        }
    }
}

/// The shared-mutable types of the program, each with the type of the value in it (`T` for `mut sync T`).
fn shared_types(cx: &Cx) -> HashMap<TyId, TyId> {
    let peel = |mut t: TyId| {
        while let TyKind::Sync { inner, .. } = cx.kind(t) {
            t = *inner;
        }
        t
    };
    (0..cx.typed.types.len())
        .map(|i| TyId(i as u32))
        .filter(|t| matches!(cx.kind(*t), TyKind::Sync { .. }))
        .map(|t| (t, peel(t)))
        .collect()
}

/// Whether the body of `def` starts a context.
fn starts_context(cx: &Cx, def: DefId) -> bool {
    cx.bodies[&def]
        .blocks
        .iter()
        .any(|b| matches!(&b.terminator.kind, TerminatorKind::Call { callee: Callee::Spawn(_), .. }))
}

/// The target types of the links stored in the parameters and results of the extern functions the bodies `defs`
/// call.
fn extern_link_targets(cx: &mut Cx, defs: &[DefId]) -> HashSet<TyId> {
    let mut types = Vec::new();
    for d in defs {
        for b in &cx.bodies[d].blocks {
            if let TerminatorKind::Call { callee: Callee::Fn(f), .. } = &b.terminator.kind
                && let Some(sig) = cx.typed.fns.get(f)
                && sig.is_extern
            {
                types.extend(sig.params.iter().map(|p| p.ty));
                types.push(sig.result);
            }
        }
    }
    let targets = RefCell::new(HashSet::new());
    for t in types {
        cx.tcx().reaches(t, true, &|k| {
            if let TyKind::Link { target, .. } = k {
                targets.borrow_mut().insert(*target);
            }
            false
        });
    }
    targets.into_inner()
}

impl Cx<'_> {
    /// Whether values of the link type `ty` (or of an optional link type) are plain C pointers.
    pub(crate) fn is_thin_link(&self, ty: TyId) -> bool {
        match self.kind(ty) {
            TyKind::Link { target, .. } => self.link_repr.is_thin(*target),
            TyKind::Optional(inner) => self.is_thin_link(*inner),
            _ => false,
        }
    }

    /// The C address of the target of the link-like value `e` of type `ty` (a link, a slice, or an optional of
    /// them known to be `some`).
    pub(crate) fn link_address(&self, ty: TyId, e: &str) -> String {
        if self.is_thin_link(ty) { format!("({e})") } else { format!("({e}).ptr") }
    }

    /// The value of the link type `ty` (or optional link type) to the C address `addr` in the root `root`.
    pub(crate) fn new_link(&mut self, ty: TyId, addr: &str, root: &str) -> String {
        if self.is_thin_link(ty) {
            let target = self.link_target(ty);
            return format!("(({} *)({addr}))", self.cty_ref(target));
        }
        self.uses_mklink = true;
        format!("oof_mklink((void *)({addr}), {root})")
    }

    /// The value of the slice type with the C type `scty` of `len` elements at the C address `ptr` (of the C type
    /// of a pointer to an element) in the root `root`.
    pub(crate) fn new_slice(&self, scty: &str, ptr: &str, root: &str, len: &str) -> String {
        match self.headers.metadata() {
            Metadata::Header => format!("(({scty}){{{ptr}, {root}, {len}}})"),
            Metadata::Table => format!("(({scty}){{{ptr}, {len}}})"),
        }
    }

    /// C expression of the root (`oofrt_header *`) that the link-like value `e` of type `ty` (a link, a slice, or
    /// an optional of them, possibly `none`) counts against; `NULL` for a value that never has one.
    pub(crate) fn link_root(&self, ty: TyId, e: &str) -> String {
        let table = self.headers.metadata() == Metadata::Table;
        match self.kind(ty) {
            TyKind::Optional(inner) => self.link_root(*inner, e),
            TyKind::Slice { elem, .. } => self.slice_root(*elem, e),
            // a link to a value without storage refers to no root: its address may be the end of one
            TyKind::Link { target, .. } if !self.link_repr.is_counted(*target) || (table && self.is_zst(*target)) => {
                "NULL".to_string()
            }
            TyKind::Link { .. } if table => format!("oofrt_root_at({e})"),
            TyKind::Link { .. } => format!("({e}).root"),
            _ => "NULL".to_string(),
        }
    }

    /// [`Self::link_root`] of the slice value `e` of `[]elem`.
    pub(crate) fn slice_root(&self, elem: TyId, e: &str) -> String {
        match self.headers.metadata() {
            Metadata::Header => format!("({e}).root"),
            Metadata::Table if self.is_zst(elem) => "NULL".to_string(),
            Metadata::Table => format!("oofrt_slice_root(({e}).ptr, ({e}).len)"),
        }
    }

    /// Whether a value of the type stores links whose count is kept inline: counted links or slices.
    pub(crate) fn stores_counted_links(&self, ty: TyId) -> bool {
        self.tcx().reaches(ty, false, &|k| match k {
            TyKind::Link { target, .. } => self.link_repr.is_counted(*target),
            TyKind::Slice { .. } => true,
            _ => false,
        })
    }

    /// Whether destroying a value of the type releases links: it stores, inline or in the objects it owns, counted
    /// links or slices whose release is emitted ([`Cx::release_link`]).
    pub(crate) fn stores_released_links(&self, ty: TyId) -> bool {
        let released = |target: &TyId| !self.headers.unread_link_target(*target);
        self.tcx().reaches(ty, true, &|k| match k {
            TyKind::Link { target, .. } => self.link_repr.is_counted(*target) && released(target),
            TyKind::Slice { elem, .. } => released(elem),
            _ => false,
        })
    }
}
