//! Lifetime checks of moves out of statically tracked places (D13; book: `ownership/copy-move.md`, "Moves out of
//! linked places").
//!
//! Moving a non-optional value out of a place leaves a hole that the compiler tracks statically for the place itself,
//! but not for links: a link that targets the moved-out place, or a place containing it (from which the moved-out part
//! is reached through fields and owners), would see moved-out memory — and destroying or overwriting the value
//! through it would destroy the moved value a second time. Before such a move, every storage root through which a
//! link could reach the moved-out place is therefore checked to have no links (`L`, the same check as before a
//! destruction):
//!
//! - the frame storage of the place's local, if some link is created to a place overlapping the moved-out place (a
//!   part of it, or a place containing it): links to other parts of the frame cannot reach it;
//! - the heap object behind every owner on the place's path (`*o` in `T x = *o`, `o.f`, `o.p.f`, ...): links into an
//!   outer object reach the moved-out part through the owners in between.
//!
//! Each check is a destruction group with the root as its only member, taking part as storage
//! ([`PartialMember::Storage`]): only its lifetime check runs, nothing is destroyed.
//!
//! The check of a heap object is coarse: a link to another part of the object fails it as well. Hybrid borrow checking
//! removes the check where it proves that no counted link can point into the root; otherwise it is reported like any
//! other lifetime check. Optional places are not affected (moving out of them leaves `none`), and nor are places
//! reached through links (moving a field out through a link marks it unavailable instead, D34).

use super::rewrite::Rewriter;
use crate::datastructures::ir::mir::{
    Operand, Origin, PartialMember, Place, Projection, RtKind, Statement, StatementKind,
};
use crate::datastructures::types::ty::TyKind;

impl Rewriter<'_, '_, '_> {
    /// The lifetime checks (see the module documentation) before the moves of `operands`.
    pub(super) fn move_checks<'o>(
        &mut self,
        operands: impl IntoIterator<Item = &'o Operand>,
        origin: Origin,
    ) -> Vec<Statement> {
        let mut out = Vec::new();
        for op in operands {
            let Operand::Move(p) = op else { continue };
            for root in self.roots_reaching(p) {
                let desc = format!(
                    "lifetime check: moving out of `{}` while links may reach it through `{}`",
                    self.cx.tcx.place_desc(&self.locals, p),
                    self.cx.tcx.place_desc(&self.locals, &root)
                );
                let check = Some(self.sites.add(self.owner, RtKind::LifetimeCheck, origin, desc));
                let partial = vec![(0, PartialMember::Storage)];
                let kind = StatementKind::DestroyGroup { places: vec![root], partial, check };
                out.push(Statement { kind, origin });
            }
        }
        out
    }

    /// Places naming the storage roots through which a link could reach the place `p` after a value has been moved
    /// out of it: the local's frame storage (if a link to an overlapping place is created) and the target of every
    /// owner on the path. Empty if the move leaves no hole (copy and optional values, payloads, places reached through
    /// links).
    fn roots_reaching(&self, p: &Place) -> Vec<Place> {
        let tcx = self.cx.tcx;
        let Some(ty) = tcx.place_ty_id(&self.locals, p) else { return vec![] };
        if p.global.is_some()
            || tcx.is_copy(ty)
            || matches!(tcx.kind(ty), TyKind::Optional(_))
            || matches!(p.projection.last(), Some(Projection::Payload))
        {
            return vec![];
        }
        let mut roots = Vec::new();
        let frame_linked = self.cx.frame_links.get(&p.local).is_some_and(|ls| ls.iter().any(|l| l.may_overlap(p)));
        if frame_linked {
            roots.push(Place::local(p.local));
        }
        let mut prefix = Place::local(p.local);
        for proj in &p.projection {
            if *proj == Projection::Deref {
                match tcx.place_kind(&self.locals, &prefix) {
                    Some(TyKind::Owner(_)) => roots.push(prefix.project(Projection::Deref)),
                    // reached through a link: not tracked statically
                    _ => return vec![],
                }
            }
            prefix = prefix.project(proj.clone());
        }
        roots
    }
}
