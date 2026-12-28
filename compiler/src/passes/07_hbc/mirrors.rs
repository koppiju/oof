//! Mirrors: back links that are found from their target (book: `hbc/runtime-checks.md`, "Mirrored links").
//!
//! A link stored in a field, `x.f = n`, is *mirrored* while an owner field `g` of its target leads back to its
//! holder: `n.g` owns `x` (the back link of an owner field: `prev` of `next`, `parent` of `left` and `right`).
//! Whether a field can be mirrored is a matter of type shape alone ([`shapes`]); nothing has to be proven about
//! the program, because a link whose mirror is missing is simply treated like any other link.
//!
//! **Ownership checks** ([`MirrorTier::Walk`]): if `n.g` owns `x`, then `n` is the ownership parent of `x`, so the
//! walk of an `O` check follows mirrored back links and reads the ownership word of a root only where a mirror is
//! missing. The owner fields that mirror such a link read `none` once their owner has been moved out (the code
//! generator clears them), so a link is never mirrored by an owner that is gone. A back link is followed only if
//! every move out of its mirror fields is one the code generator clears ([`OwnerMoves`]).

use std::collections::HashSet;

use super::concurrency::shared_types;
use super::sorted_defs;
use super::types::TypeRel;
use crate::datastructures::instrumentation::OwnershipRepr;
use crate::datastructures::ir::mir::{Body, Operand, Place, Projection, Rvalue, StatementKind, TerminatorKind};
use crate::datastructures::layout::{BackLink, Metadata, MirrorPlan, MirrorTier};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::mir_build::TyCx;
use crate::utils::fx_hash::FxHashMap;

/// A field of a struct type.
type Cell = (TyId, u32);

/// The mirrors the compiled program uses (see the module documentation).
pub(crate) fn plan(
    rel: &TypeRel,
    bodies: &FxHashMap<DefId, Body>,
    tier: MirrorTier,
    metadata: Metadata,
    repr: OwnershipRepr,
) -> MirrorPlan {
    // with headers a link carries its root and an owner points behind a header: the mirror tests compare plain
    // addresses, which only the table layout has everywhere; only ownership parents are walked
    if tier == MirrorTier::Off || metadata != Metadata::Table || repr != OwnershipRepr::Parent {
        return MirrorPlan::default();
    }
    let tcx = rel.tcx;
    let shared = shared_types(tcx, bodies);
    let owned: Vec<BackLink> = shapes(tcx)
        .into_iter()
        .filter(|l| l.owned && !shared.contains(&l.holder) && !shared.contains(&l.target))
        .collect();
    if owned.is_empty() {
        return MirrorPlan::default();
    }
    let moves = OwnerMoves::collect(rel, bodies, &owned);
    MirrorPlan::new(owned.into_iter().filter(|l| moves.supported(l)).collect())
}

/// The struct type a link or owner of type `ty` (or an optional of one) points to, with whether it is an owner.
fn pointee(tcx: &TyCx, ty: TyId) -> Option<(TyId, bool)> {
    let pointer = match tcx.kind(ty) {
        TyKind::Optional(inner) => *inner,
        _ => ty,
    };
    let (target, owner) = match tcx.kind(pointer) {
        TyKind::Link { target, .. } => (*target, false),
        TyKind::Owner { target, .. } => (*target, true),
        _ => return None,
    };
    let concrete = !tcx.reaches(target, false, &|k| matches!(k, TyKind::Param { .. }));
    (matches!(tcx.kind(target), TyKind::Struct { .. }) && concrete && !tcx.is_zst(target)).then_some((target, owner))
}

/// The link fields that can be mirrored, by type shape: a link field `f` of a struct `S` to a struct `P`, with
/// the fields of `P` that can lead back — the owners of an `S` if `P` has any (the link is then the back link of
/// an owner field), else the other links to an `S`, else (for a link to `S` itself) the field `f`: a symmetric
/// partner field.
fn shapes(tcx: &TyCx) -> Vec<BackLink> {
    let mut out = Vec::new();
    for holder in (0..tcx.typed.types.len() as u32).map(TyId) {
        if !matches!(tcx.kind(holder), TyKind::Struct { .. }) {
            continue;
        }
        for (field, ty) in tcx.struct_fields(holder).into_iter().enumerate() {
            let Some((target, false)) = pointee(tcx, ty) else { continue };
            let back: Vec<(u32, bool)> = tcx
                .struct_fields(target)
                .into_iter()
                .enumerate()
                .filter_map(|(g, gty)| pointee(tcx, gty).filter(|(t, _)| *t == holder).map(|(_, own)| (g as u32, own)))
                .collect();
            let field = field as u32;
            let owners: Vec<u32> = back.iter().filter(|(_, own)| *own).map(|(g, _)| *g).collect();
            let others: Vec<u32> =
                back.iter().filter(|(g, own)| !*own && (target != holder || *g != field)).map(|(g, _)| *g).collect();
            let (mirrors, owned) = match (owners.is_empty(), others.is_empty()) {
                (false, _) => (owners, true),
                (true, false) => (others, false),
                (true, true) if target == holder => (vec![field], false),
                (true, true) => continue,
            };
            out.push(BackLink { holder, field, target, mirrors, owned });
        }
    }
    out
}

/// The moves out of the owner fields that mirror back links which the code generator does not clear: an owner
/// moved out as an argument or inside another value, or one a raw pointer can reach.
struct OwnerMoves {
    /// the mirror fields of the back links
    cells: HashSet<Cell>,
    /// the mirror fields moved out in a way the code generator does not clear
    unsupported: HashSet<Cell>,
}

impl OwnerMoves {
    fn collect(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>, links: &[BackLink]) -> OwnerMoves {
        let tcx = rel.tcx;
        let cells: HashSet<Cell> = links.iter().flat_map(|l| l.mirrors.iter().map(|g| (l.target, *g))).collect();
        let mut moves = OwnerMoves { cells, unsupported: HashSet::new() };
        // a raw pointer to a value or to one of the fields may move an owner out unseen
        for raw in (0..tcx.typed.types.len() as u32).map(TyId) {
            if let TyKind::Raw { target, .. } = tcx.kind(raw) {
                let fields = cells_of_type(tcx, &moves.cells, *target);
                moves.unsupported.extend(fields);
            }
        }
        for def in sorted_defs(bodies) {
            moves.body(tcx, &bodies[&def]);
        }
        moves
    }

    /// Whether every move out of the owner fields that mirror `link` is one the code generator clears.
    fn supported(&self, link: &BackLink) -> bool {
        link.mirrors.iter().all(|g| !self.unsupported.contains(&(link.target, *g)))
    }

    /// The mirror field that `place` is (also the payload of an optional field).
    fn cell(&self, tcx: &TyCx, body: &Body, place: &Place) -> Option<Cell> {
        let (cell, _) = field_of(tcx, body, place)?;
        self.cells.contains(&cell).then_some(cell)
    }

    /// The moves of one body: a field is moved out into a variable by a plain use or `some(..)` (which the code
    /// generator clears); every other move out of it, and an owner passed straight out of its field, is not.
    fn body(&mut self, tcx: &TyCx, body: &Body) {
        for block in &body.blocks {
            for st in &block.statements {
                let StatementKind::Assign(dest, rv) = &st.kind else { continue };
                let plain = matches!(rv, Rvalue::Use(_) | Rvalue::Some(_))
                    && dest.whole_local().is_some()
                    && self.cell(tcx, body, dest).is_none();
                for op in rv.operands() {
                    if let Operand::Move(p) = op
                        && let Some(cell) = self.cell(tcx, body, p)
                        && !plain
                    {
                        self.unsupported.insert(cell);
                    }
                }
            }
            if let TerminatorKind::Call { args, .. } = &block.terminator.kind {
                let moved = args.iter().filter_map(|a| match a {
                    Operand::Move(p) => Some(p),
                    _ => None,
                });
                for p in moved {
                    if let Some(cell) = self.cell(tcx, body, p) {
                        self.unsupported.insert(cell);
                    }
                }
            }
        }
    }
}

/// The fields among `cells` that hold a value of the type `ty`, or an optional of one.
fn cells_of_type(tcx: &TyCx, cells: &HashSet<Cell>, ty: TyId) -> Vec<Cell> {
    let holds = |(s, f): &Cell| {
        let field = tcx.struct_fields(*s)[*f as usize];
        field == ty || matches!(tcx.kind(field), TyKind::Optional(inner) if *inner == ty)
    };
    cells.iter().copied().filter(holds).collect()
}

/// The struct field that `place` is (also the payload of an optional field), with the place of the struct value.
pub(crate) fn field_of(tcx: &TyCx, body: &Body, place: &Place) -> Option<(Cell, Place)> {
    let mut holder = tcx.explicit_derefs(&body.locals, place);
    while holder.projection.last() == Some(&Projection::Payload) {
        holder.projection.pop();
    }
    let Some(Projection::Field(field)) = holder.projection.pop() else { return None };
    let ty = tcx.place_ty_id(&body.locals, &holder)?;
    matches!(tcx.kind(ty), TyKind::Struct { .. }).then_some(((ty, field), holder))
}
