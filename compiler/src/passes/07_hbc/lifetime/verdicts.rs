//! Verdicts of lifetime checks (`L`), relocation checks (`R`) and link counts (`l`), from the results of the
//! analyses of this module.

use std::collections::HashSet;

use super::explain;
use super::header_free::LocalLinks;
use super::link_counts::{Retains, buffer_roots, destruction_roots, erase_link_counts, group_inspected};
use super::linkable::heap_reasons;
use super::refutation::Refutation;
use crate::datastructures::instrumentation::{InstrInfo, Reason, Verdict, category};
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Body, Callee, InstrId, Local, Operand, Place, RtKind, RtOpKind, Rvalue, StatementKind, TerminatorKind,
};
use crate::passes::hbc::types::{Crossing, TySet};
use crate::passes::hbc::{Hbc, sorted_defs};
use crate::passes::mir_build::{MirOutput, pretty};
use crate::utils::diag::Diag;
use crate::utils::items::def_module;

/// A lifetime or relocation check of a body.
enum CheckSite<'b> {
    /// the lifetime check of a destruction group, or of one place (`CheckUnlinked`)
    Lifetime(&'b [Place]),
    /// the relocation check of a growable array (`CheckBufferUnlinked`, or the check of `push` or `pop`; `None`: the
    /// buffer is not known)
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
        if let TerminatorKind::Call {
            callee: Callee::Intrinsic { kind: Intrinsic::Push | Intrinsic::Pop, site: Some(id) }, args, ..
        } = &bb.terminator.kind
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

    /// Reports a check that always fails (a compile error) and records it as refuted.
    pub(in crate::passes::hbc) fn refute(&mut self, body: &Body, instrs: &[InstrInfo], r: Refutation) {
        let Some(info) = instrs.iter().find(|i| i.id == r.check) else { return };
        let desc = |l| self.rel.tcx.place_desc(&body.locals, &Place::local(l));
        let mut what =
            info.description.split_once(": ").map(|(_, w)| w.to_string()).unwrap_or_else(|| info.description.clone());
        // a temporary holding a value moved out of a variable (`discard x`) is named by that variable
        let source = moved_from_variable(body, r.target);
        if let Some(x) = source.filter(|x| *x != r.target) {
            what = what.replace(&format!("`{}`", desc(r.target)), &format!("the value moved out of `{}`", desc(x)));
        }
        let msg = format!(
            "{} check {} always fails: {what}, but `{}` still links into it",
            category(r.check.kind),
            pretty::instr_id(&r.check),
            desc(r.holder)
        );
        let module = def_module(self.program, body.owner);
        let named = body.local(r.holder).name.is_some();
        let holder = match named {
            true => format!("the link stored in `{}`", desc(r.holder)),
            false => "the link".to_string(),
        };
        let (why, hint) = match (r.check.kind, source) {
            (RtKind::RelocationCheck, _) => (
                format!("{holder} must end before the growable array may grow: growing may move its elements to new \
                         storage, and the link would dangle"),
                "use an index instead of a link, or create the link after the last `push`".to_string(),
            ),
            (_, Some(x)) => (
                format!("{holder} must end before `{}` is destroyed: the link would dangle", desc(x)),
                format!("use {holder} only before this point, or keep `{}` alive until its last use", desc(x)),
            ),
            (_, None) => (
                format!("{holder} must end before the linked object is destroyed: the link would dangle"),
                format!("use {holder} only before this point"),
            ),
        };
        let d = Diag::error(module, info.origin.span, msg.clone()).local_label(info.origin.span, what);
        let d = d.note(why).hint(hint);
        let d = self.with_link_sites(d, body, &r, named);
        self.diags.push(d);
        self.verdicts.insert(r.check, Verdict::Refuted(msg));
    }

    /// `d` with labels where the link of the refutation `r` was created, used after the check, and ended; the
    /// declaration of the holder stands in for the creation if that is not found. `named`: the holder is a variable.
    fn with_link_sites(&self, d: Diag, body: &Body, r: &Refutation, named: bool) -> Diag {
        let desc = |l| self.rel.tcx.place_desc(&body.locals, &Place::local(l));
        let h = if named { format!("`{}`", desc(r.holder)) } else { "a temporary link".to_string() };
        let into = match r.check.kind {
            RtKind::RelocationCheck => format!("the elements of `{}`", desc(r.target)),
            _ => format!("`{}`", desc(moved_from_variable(body, r.target).unwrap_or(r.target))),
        };
        let sites = explain::link_sites(body, r.check, r.holder);
        let mut d = d;
        for s in &sites.created {
            d = d.local_label(*s, format!("{h} links into {into} here"));
        }
        if sites.created.is_empty() && named {
            d = d.local_label(body.local(r.holder).span, format!("{h} is declared here"));
        }
        for s in &sites.used {
            d = d.local_label(*s, format!("the link in {h} is still used here"));
        }
        match sites.ends {
            Some(s) if named => d.local_label(s, format!("the link in {h} lives until here")),
            _ => d,
        }
    }

    /// `l`: retains of uncounted holders are erased; the others by Observation 2 (see [`erase_link_counts`]).
    pub(in crate::passes::hbc) fn link_counts(&mut self, mir: &MirOutput, retains: &Retains) {
        let rel = self.rel;
        let mut inspected: Vec<(InstrId, TySet)> = Vec::new();
        for d in sorted_defs(&mir.bodies) {
            let body = &mir.bodies[&d];
            for (id, site) in check_sites(body) {
                let roots = match site {
                    CheckSite::Lifetime(places) => group_inspected(rel, body, places),
                    CheckSite::Relocation(buf) => buffer_roots(rel, body, buf),
                };
                inspected.push((id, roots));
            }
        }
        for id in &retains.uncounted {
            self.verdicts.insert(*id, Verdict::Proven);
        }
        let mut all = TySet::default();
        for (_, s) in &inspected {
            all.extend(s);
        }
        let erasable: HashSet<InstrId> = erase_link_counts(&all, &retains.counted).into_iter().collect();
        for (id, s) in &retains.counted {
            if erasable.contains(id) {
                self.verdicts.insert(*id, Verdict::Proven);
            } else {
                let observer = inspected.iter().find(|(_, i)| i.intersects(s)).or(inspected.first()).map(|(c, _)| *c);
                match observer {
                    Some(c) => self.observed_by(*id, c),
                    None => {
                        self.verdicts.insert(*id, Verdict::Residual(Vec::new()));
                    }
                }
            }
        }
    }
}

/// The user variable whose value local `l` holds: `l` itself if it is named, or, for a temporary assigned exactly
/// once by moving a whole local out (`discard x`, an overwrite of `x`), the variable that local's value came from.
fn moved_from_variable(body: &Body, l: Local) -> Option<Local> {
    let mut cur = l;
    // every step goes to a different local, so the chain is at most as long as the number of locals
    for _ in 0..body.locals.len() {
        if body.local(cur).name.is_some() {
            return Some(cur);
        }
        let mut sources = body.blocks.iter().flat_map(|bb| &bb.statements).filter_map(|st| match &st.kind {
            StatementKind::Assign(dest, rv) if dest.whole_local() == Some(cur) => Some(rv),
            _ => None,
        });
        match (sources.next(), sources.next()) {
            (Some(Rvalue::Use(Operand::Move(q))), None) => cur = q.whole_local()?,
            _ => return None,
        }
    }
    None
}
