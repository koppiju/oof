//! Thin links (D135): the C representation of the link types none of whose links is ever counted.
//!
//! A link is in general the pair `oofrt_link { ptr, root }`, where `root` is the header of the storage root that
//! contains the target, or `NULL` for a root without header (an uncounted link). Hybrid borrow checking often
//! proves for a whole program that no root a link of some target type `T` can point into carries a header: the
//! heap roots of the types involved got no header (`hbc::headers`), the linked locals are uncounted roots. Then the
//! root word of every `&T` / `&mut T` value is `NULL` at run time, so code generation drops it: such a link is
//! a *thin link*, the plain C pointer `T*`, and values storing it have the declared C layout. Retains and releases
//! of thin links are no-ops on a null root, so they are omitted, and so is the release glue of values that store
//! only thin links (there is no destruction-time walk over them).
//!
//! # Decision
//!
//! A link target type is *fat* if the program creates a link of that target type (`Rvalue::Link`) to a place whose
//! root expression is not the null constant. The root expression of a place reached through a thin link is null,
//! so the decision is a fixpoint: starting with every target type thin, [`decide`] marks target types fat until no
//! creation of a thin link has a root. A link created to the target of a raw pointer has the root of the exposed
//! object containing it (looked up at run time) if the program exposes any link (`Cx::with_exposed_root`). Target types are fat outright if links of them cross the boundary to C (an
//! extern function's parameter or result stores one: the C code may expect the pair) or the program starts a
//! context (context environments and isolation glue read the roots of links).
//!
//! *Soundness.* Every link value is made by a link creation and then copied, moved or projected. By induction over
//! the execution of the fat-represented program, every value of a thin link type has a null root word: a creation
//! of a thin type has a null root expression (by the fixpoint), and a link derived from a place behind a thin link
//! copies its null root. Dropping a word that is always null changes nothing observable: the runtime treats a null
//! root as "no metadata" (retains and releases do nothing, checks pass), which code generation now spells out.

use std::cell::RefCell;
use std::collections::HashSet;

use super::Cx;
use crate::datastructures::ir::mir::{Callee, TerminatorKind};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};

/// The link target types whose links are fat (`oofrt_link`); links of all other target types are thin (`T*`).
#[derive(Debug, Clone, Default)]
pub(crate) struct LinkRepr {
    /// every link is fat (no decision has been made, or the program starts contexts)
    all_fat: bool,
    fat: HashSet<TyId>,
}

impl LinkRepr {
    /// The representation in which every link is fat.
    pub(crate) fn all_fat() -> LinkRepr {
        LinkRepr { all_fat: true, fat: HashSet::new() }
    }

    /// Whether links with target type `target` are thin.
    pub(crate) fn is_thin(&self, target: TyId) -> bool {
        !self.all_fat && !self.fat.contains(&target)
    }
}

/// Decides the representation of the links of the program of `cx` (see the module documentation). `cx` is a
/// scratch context: deciding translates places, which requests type definitions as a side effect.
pub(crate) fn decide(cx: &mut Cx) -> LinkRepr {
    let mut defs: Vec<_> = cx.bodies.keys().copied().collect();
    defs.sort();
    if defs.iter().any(|d| starts_context(cx, *d)) {
        return LinkRepr::all_fat();
    }
    cx.link_repr = LinkRepr { all_fat: false, fat: extern_link_targets(cx, &defs) };
    loop {
        let mut grown = false;
        for d in &defs {
            let body = &cx.bodies[d];
            for target in cx.rooted_link_targets(body) {
                grown |= cx.link_repr.fat.insert(target);
            }
        }
        if !grown {
            return std::mem::take(&mut cx.link_repr);
        }
    }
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
    /// Whether values of the link type `ty` (or of an optional link type) are thin links.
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
        self.fat_link(addr, root)
    }

    /// The `oofrt_link` value `{addr, root}` (also requests the helper `oof_mklink`).
    pub(crate) fn fat_link(&mut self, addr: &str, root: &str) -> String {
        self.uses_mklink = true;
        format!("oof_mklink((void *)({addr}), {root})")
    }

    /// Whether a value of the type stores links whose count is kept: fat links or slices, inline (and in the
    /// objects it owns, with `through_owners`).
    pub(crate) fn stores_counted_links(&self, ty: TyId, through_owners: bool) -> bool {
        self.tcx().reaches(ty, through_owners, &|k| match k {
            TyKind::Link { target, .. } => !self.link_repr.is_thin(*target),
            TyKind::Slice { .. } => true,
            _ => false,
        })
    }
}
