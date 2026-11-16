//! Verdicts of lifetime checks (`L`) and relocation checks (`R`), from the results of the analyses of this module.

use super::header_free::LocalLinks;
use super::link_counts::{buffer_roots, destruction_roots};
use super::linkable::heap_reasons;
use crate::datastructures::instrumentation::{Reason, Verdict};
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{Body, Callee, InstrId, Operand, Place, RtOpKind, StatementKind, TerminatorKind};
use crate::passes::hbc::types::{Crossing, TySet};
use crate::passes::hbc::Hbc;

/// A lifetime or relocation check of a body.
enum CheckSite<'b> {
    /// the lifetime check of a destruction group, or of one place (`CheckUnlinked`)
    Lifetime(&'b [Place]),
    /// the relocation check of a growable array (`CheckBufferUnlinked`, or the check of `push`; `None`: the buffer
    /// is not known)
    Relocation(Option<&'b Place>),
}

/// The lifetime and relocation checks of a body, in block and statement order.
fn check_sites(body: &Body) -> Vec<(InstrId, CheckSite<'_>)> {
    let mut out = Vec::new();
    for bb in &body.blocks {
        for st in &bb.statements {
            match &st.kind {
                StatementKind::DestroyGroup { places, check: Some(id), .. } => out.push((*id, CheckSite::Lifetime(places))),
                StatementKind::Rt(op) => match &op.kind {
                    RtOpKind::CheckUnlinked { place } => {
                        out.push((op.id, CheckSite::Lifetime(std::slice::from_ref(place))))
                    }
                    RtOpKind::CheckBufferUnlinked { buffer } => out.push((op.id, CheckSite::Relocation(Some(buffer)))),
                    _ => {}
                },
                _ => {}
            }
        }
        if let TerminatorKind::Call { callee: Callee::Intrinsic { kind: Intrinsic::Push, site: Some(id) }, args, .. } =
            &bb.terminator.kind
        {
            out.push((*id, CheckSite::Relocation(args.first().and_then(Operand::place))));
        }
    }
    out
}

impl Hbc<'_, '_> {
    /// Verdicts of the lifetime checks of destruction groups and of the relocation checks of one body: proven
    /// unless a checked root may be linked by a counted link (a counted local, or a heap root of one of the
    /// `counted` heap root types, see the module documentation of `lifetime`).
    pub(in crate::passes::hbc) fn lifetime_checks(&mut self, body: &Body, links: &LocalLinks, counted: &TySet) {
        let rel = self.rel;
        let heap = |roots: &TySet, reasons: &mut Vec<Reason>| {
            if roots.intersects(counted) {
                reasons.extend(heap_reasons(rel, roots, counted));
            }
        };
        let place_reasons = |p: &Place, reasons: &mut Vec<Reason>| {
            // heap roots by type; the counted local roots of this body by the local-link analysis
            heap(&destruction_roots(rel, body, std::slice::from_ref(p), true, &|_| false), reasons);
            if p.global.is_none()
                && rel.last_crossing(&body.locals, p) == Crossing::None
                && links.linked.contains(&p.local)
                && !links.header_free.contains(&p.local)
            {
                reasons.extend(links.reasons.get(&p.local).cloned().unwrap_or_default());
            }
        };
        for (id, site) in check_sites(body) {
            let mut reasons = Vec::new();
            match site {
                CheckSite::Lifetime(places) => places.iter().for_each(|p| place_reasons(p, &mut reasons)),
                CheckSite::Relocation(buf) => heap(&buffer_roots(rel, body, buf), &mut reasons),
            }
            reasons.sort();
            reasons.dedup();
            let v = if reasons.is_empty() { Verdict::Proven } else { Verdict::Residual(reasons) };
            self.verdicts.insert(id, v);
        }
    }
}
