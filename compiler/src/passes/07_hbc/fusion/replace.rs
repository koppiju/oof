//! Replaced links: a store `x.f = l` of a counted link over a counted link retains the new link and releases the
//! old one. If both are the same link (a back link stored again after the structure around it changed), neither
//! count changes. Where the retain and the release follow each other with nothing but moves of locals between
//! them, they become one operation ([`RtOpKind::Replace`]) that compares the two links first.
//!
//! *Soundness.* The retain moves down to the release, past statements that only assign whole locals (no check, no
//! call, no write to memory), so no observer sees the count in between and the retained link is unchanged; it is
//! read from the local it has been moved to. Two links with the same address point into the same root: leaving
//! out both updates changes no count.

use crate::datastructures::ir::mir::{Body, Local, Operand, Place, RtOp, RtOpKind, Rvalue, Statement, StatementKind};
use crate::passes::hbc::types::TypeRel;

use super::slots::Slots;

/// Fuses the retains of `body` with the release of the link they replace (see the module documentation).
pub(crate) fn replaced_links(rel: &TypeRel, body: &mut Body) {
    let mut found: Vec<(usize, usize, usize, RtOp)> = Vec::new();
    {
        let slots = Slots::new(rel, body);
        for (b, bb) in body.blocks.iter().enumerate() {
            let mut next = 0;
            while let Some(i) = (next..bb.statements.len()).find(|i| retained(&bb.statements[*i]).is_some()) {
                next = i + 1;
                if let Some((j, op)) = replacement(&slots, &bb.statements, i) {
                    found.push((b, i, j, op));
                    next = j + 1;
                }
            }
        }
    }
    for (b, i, j, op) in found {
        let statements = &mut body.blocks[b].statements;
        statements[i].kind = StatementKind::Nop;
        statements[j].kind = StatementKind::Rt(op);
    }
    for bb in &mut body.blocks {
        bb.statements.retain(|st| !matches!(st.kind, StatementKind::Nop));
    }
}

/// The local whose link the statement retains, with the operation.
fn retained(st: &Statement) -> Option<(Local, &RtOp)> {
    match &st.kind {
        StatementKind::Rt(op) if op.test.is_none() => match &op.kind {
            RtOpKind::Retain { link } => link.whole_local().map(|l| (l, op)),
            _ => None,
        },
        _ => None,
    }
}

/// For the retain at `statements[i]`: the index of the destruction of the link it replaces and the operation to
/// put there. The pattern, with only moves between whole locals in between:
///
/// ```text
/// retain(new);  old = move <place>;  DestroyGroup([old]);  <place> = move new
/// ```
fn replacement(slots: &Slots, statements: &[Statement], i: usize) -> Option<(usize, RtOp)> {
    let (mut new, retain) = retained(&statements[i])?;
    let link = |l: Local| slots.ty(&Place::local(l)).and_then(|t| slots.thin_link(t));
    let target = link(new)?;
    let mut old: Option<(Local, &Place)> = None;
    for (j, st) in statements.iter().enumerate().skip(i + 1) {
        match &st.kind {
            StatementKind::StorageLive(l) | StatementKind::StorageDead(l) if *l != new => {}
            StatementKind::Assign(dest, Rvalue::Use(Operand::Move(source)) | Rvalue::Some(Operand::Move(source))) => {
                let dest = dest.whole_local()?;
                if source.whole_local() == Some(new) {
                    // the retained link moves on
                    new = dest;
                } else if old.is_none() && dest != new {
                    old = Some((dest, source));
                } else {
                    return None;
                }
            }
            StatementKind::DestroyGroup { places, partial, check: None } if partial.is_empty() => {
                let (old, from) = old?;
                let counted = !slots.body.uncounted_links.contains(&old);
                let replaces = places.as_slice() == [Place::local(old)] && link(old) == Some(target) && counted;
                // the store of the new link over the old one follows
                let stored = statements[j + 1..].iter().find_map(|st| match &st.kind {
                    StatementKind::StorageLive(_) | StatementKind::StorageDead(_) => None,
                    StatementKind::Assign(dest, Rvalue::Use(Operand::Move(source)) | Rvalue::Some(Operand::Move(source))) => {
                        Some(dest == from && source.whole_local() == Some(new))
                    }
                    _ => Some(false),
                });
                let kind = RtOpKind::Replace { new: Place::local(new), old: Place::local(old) };
                return (replaces && stored == Some(true)).then_some((j, RtOp { id: retain.id, kind, test: None }));
            }
            _ => return None,
        }
    }
    None
}
