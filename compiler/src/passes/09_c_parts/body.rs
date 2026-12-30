//! What the C parts know about MIR bodies, whose code the LLVM backend generates: which locals are stored as roots,
//! with a header (see [`Cx::find_headered`]), and the C expressions the helpers of the LLVM backend's bridge are
//! written in. Every place is translated into a C lvalue together with the header expression of the storage root it
//! lies in ([`PlaceC`]).
//!
//! **Files** (sub-modules in `body/`, each an `impl Cx` block): `places` (places and storage roots), `operands`
//! (constants, optional values, format specifications), `cix` (the `cix` intrinsics), `mirrors` (ownership checks
//! along mirrored back links).

mod cix;
mod mirrors;
mod operands;
mod places;

use std::collections::HashSet;

pub(crate) use self::operands::c_spec;
use super::Cx;
use crate::datastructures::ir::mir::{Body, Local, Place, RtOpKind, Rvalue, StatementKind};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyId;

/// Type of a place: a sized oof type, or the unsized target of a slice / buffer.
#[derive(Debug, Clone)]
enum PlaceTy {
    Ty(TyId),
    /// `*s` for a slice `s`; the string is the C expression of the slice value
    SliceTarget { elem: TyId, fat: String },
    /// `*b` for a buffer `b`; the string is the C lvalue of the `oofrt_buffer`
    BufferTarget { elem: TyId, buf: String },
    /// variant `vi` of the enum `def` (after `Downcast`); the place's expression is the enum value
    Variant { def: DefId, vi: u32 },
}

/// A place translated to C.
#[derive(Debug, Clone)]
struct PlaceC {
    /// C lvalue (meaningless for unsized targets)
    expr: String,
    ty: PlaceTy,
    /// C expression of the `oofrt_header *` of the storage root containing the place (may be `NULL`)
    root: String,
    /// the place lies in the target of a raw pointer (not behind a link or owner reached from there): its root is
    /// not known statically and `root` is `NULL`; a link created to it looks the root up among the exposed objects
    /// ([`Cx::with_exposed_root`])
    in_raw: bool,
}

impl PlaceC {
    /// A sized place with the root `NULL`.
    fn unrooted(expr: String, ty: TyId, in_raw: bool) -> PlaceC {
        PlaceC { expr, ty: PlaceTy::Ty(ty), root: "NULL".into(), in_raw }
    }
}

/// Root expression marking the frame storage of the place's local (used to find the locals that need a header).
const LOCAL_ROOT: &str = "@local";

/// A body with its locals stored with a header.
struct FnCx<'b> {
    body: &'b Body,
    headered: HashSet<Local>,
}

impl<'b> FnCx<'b> {
    fn new(body: &'b Body) -> FnCx<'b> {
        FnCx { body, headered: HashSet::new() }
    }
}

impl Cx<'_> {
    /// The target types of the links that `body` creates into places with a root expression other than `NULL`
    /// (`link_repr::decide`).
    pub(crate) fn rooted_link_targets(&mut self, body: &Body) -> Vec<TyId> {
        let mut f = FnCx::new(body);
        self.find_headered(&mut f);
        let mut targets = Vec::new();
        for stmt in body.blocks.iter().flat_map(|b| &b.statements) {
            if let StatementKind::Assign(dest, Rvalue::Link { place, .. }) = &stmt.kind
                && self.linked_place(&f, place).root != "NULL"
                && let dest = self.place(&f, dest)
                && let Some(ty) = self.place_ty(&dest)
            {
                targets.push(self.link_target(ty));
            }
        }
        targets
    }

    /// The locals of `body` that are stored as roots, with a header (see [`Cx::find_headered`]): another backend
    /// stores the same locals as roots (`passes::llvm`).
    pub(crate) fn headered_locals(&mut self, body: &Body) -> HashSet<Local> {
        let mut f = FnCx::new(body);
        self.find_headered(&mut f);
        f.headered
    }

    /// Locals that are the storage root of a linked place or of a place inspected by a runtime operation.
    fn find_headered(&mut self, f: &mut FnCx) {
        let mut places: Vec<&Place> = Vec::new();
        for block in &f.body.blocks {
            for stmt in &block.statements {
                match &stmt.kind {
                    // links into roots that hybrid borrow checking proved uncounted carry a null root
                    StatementKind::Assign(_, rv) => {
                        if let Some(place) = rv.linked_place()
                            && (place.global.is_some() || !f.body.uncounted_roots.contains(&place.local))
                        {
                            places.push(place)
                        }
                    }
                    StatementKind::Rt(op) => match &op.kind {
                        RtOpKind::CheckUnlinked { place }
                        | RtOpKind::ExitView { place, .. }
                        => places.push(place),
                        RtOpKind::EnterView { place, part, .. } | RtOpKind::CheckAccess { place, part, .. } => {
                            places.extend([place].into_iter().chain(part))
                        }
                        RtOpKind::SetParent { parent_place: Some(p), .. } => places.push(p),
                        RtOpKind::AcquireLocks { targets } => places.extend(targets.iter().map(|(p, _)| p)),
                        RtOpKind::CheckLockOrder { targets } => places.extend(targets),
                        RtOpKind::CheckOpenedRoot { opened, .. } => places.push(opened),
                        RtOpKind::CheckDistinctLocks { pairs } => {
                            places.extend(pairs.iter().flat_map(|(a, b)| [a, b]))
                        }
                        // a check that only descends the moved value reads no header
                        RtOpKind::CheckNotAncestor { destination, .. } if self.ownership.reads_forest_words(op.id) => {
                            places.push(destination)
                        }
                        _ => {}
                    },
                    _ => {}
                }
            }
        }
        for p in places {
            if p.global.is_some() || self.is_zst(f.body.local(p.local).ty) {
                continue;
            }
            if self.walk_place(f, p, Some(LOCAL_ROOT)).root == LOCAL_ROOT {
                f.headered.insert(p.local);
            }
        }
    }
}

/// The C lvalue of a local.
fn local_expr(f: &FnCx, l: Local) -> String {
    if f.headered.contains(&l) { format!("_{}_r.v", l.0) } else { format!("_{}", l.0) }
}
