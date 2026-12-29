//! Instrumentation sites: registration with provisional ordinals during lowering and elaboration, and their final
//! numbering.
//!
//! The final ordinal of a site is its index among the sites of the same kind in the item, ordered by origin node
//! and emission order. Ids therefore depend only on the source and on full instrumentation, not on which sites
//! hybrid borrow checking later erases (reports and runtime failures name the same ids in every mode).

use std::collections::HashMap;

use crate::datastructures::span::Span;

use crate::datastructures::instrumentation::{InstrInfo, SiteRole, category};
use crate::datastructures::ir::mir::{self, InstrId, Origin, RtKind};
use crate::datastructures::types::def::DefId;

/// A site with a provisional ordinal (its index in `Sites::recs`).
#[derive(Debug, Clone)]
pub(crate) struct SiteRec {
    pub kind: RtKind,
    pub origin: Origin,
    pub description: String,
    pub category: &'static str,
    pub role: SiteRole,
    /// see [`InstrInfo::related`]
    pub related: Vec<(Span, String)>,
    /// see [`InstrInfo::subjects`]
    pub subjects: Vec<String>,
}

/// The sites registered for one body.
#[derive(Debug, Default)]
pub(crate) struct Sites {
    pub recs: Vec<SiteRec>,
}

impl Sites {
    /// Registers a site; its id carries a provisional ordinal until [`renumber`].
    pub fn add(&mut self, item: DefId, kind: RtKind, origin: Origin, description: String) -> InstrId {
        let ordinal = self.recs.len() as u32;
        let role = SiteRole::Operation;
        let (related, subjects) = (Vec::new(), Vec::new());
        self.recs.push(SiteRec { kind, origin, description, category: category(kind), role, related, subjects });
        InstrId { item, kind, ordinal }
    }

    /// Adds a location related to the site `id` (in the module of its item).
    pub fn add_related(&mut self, id: InstrId, span: Span, msg: String) {
        self.recs[id.ordinal as usize].related.push((span, msg));
    }

    /// Adds a variable the site `id` is about (see [`InstrInfo::subjects`]).
    pub fn add_subject(&mut self, id: InstrId, name: String) {
        self.recs[id.ordinal as usize].subjects.push(name);
    }

    /// Replaces the description of the site `id`.
    pub fn set_description(&mut self, id: InstrId, description: String) {
        self.recs[id.ordinal as usize].description = description;
    }

    /// The site `id` (registered with [`Sites::add`]) has the role `role`.
    pub fn set_role(&mut self, id: InstrId, role: SiteRole) {
        self.recs[id.ordinal as usize].role = role;
    }

    /// The report category of the site `id` (registered with [`Sites::add`]) is `category`.
    pub fn set_category(&mut self, id: InstrId, category: &'static str) {
        self.recs[id.ordinal as usize].category = category;
    }
}

/// Gives the sites still present in `body` their final ordinals and appends their descriptions to `instrs`
/// (sorted by id).
pub(super) fn renumber(body: &mut mir::Body, sites: &Sites, instrs: &mut Vec<InstrInfo>) {
    // provisional ordinals present in the body
    let mut present: Vec<u32> = Vec::new();
    visit_ids(body, &mut |id| present.push(id.ordinal));
    present.sort();
    present.dedup();
    let mut by_kind: HashMap<RtKind, Vec<u32>> = HashMap::new();
    for p in present {
        by_kind.entry(sites.recs[p as usize].kind).or_default().push(p);
    }
    let mut map: HashMap<u32, u32> = HashMap::new();
    for (_, mut list) in by_kind {
        list.sort_by_key(|p| (sites.recs[*p as usize].origin.node, *p));
        for (i, p) in list.into_iter().enumerate() {
            map.insert(p, i as u32);
        }
    }
    let item = body.owner;
    visit_ids(body, &mut |id| id.ordinal = map[&id.ordinal]);
    // the checks that obligations name: those of an `assume`, that of a precondition (without those of unreachable
    // code, which are gone)
    let renumbered = |id: &mut InstrId| map.get(&id.ordinal).map(|new| id.ordinal = *new).is_some();
    for st in body.blocks.iter_mut().flat_map(|b| &mut b.statements) {
        let mir::StatementKind::CondObligation(o) = &mut st.kind else { continue };
        match &mut o.reason {
            mir::ObligationReason::Assumed { sites } => sites.retain_mut(&renumbered),
            mir::ObligationReason::Call { check, .. } => {
                if check.as_mut().is_some_and(|id| !renumbered(id)) {
                    *check = None;
                }
            }
            _ => {}
        }
    }
    // the registrations an access check leaves out (none of a held view is removed)
    for st in body.blocks.iter_mut().flat_map(|b| &mut b.statements) {
        if let mir::StatementKind::Rt(mir::RtOp { kind: mir::RtOpKind::CheckAccess { beside, .. }, .. }) = &mut st.kind {
            beside.iter_mut().for_each(|id| id.ordinal = map[&id.ordinal]);
        }
    }
    // the frame locks that inner locks lie in (an inner lock is only reached through the acquisition of its frame)
    for st in body.blocks.iter_mut().flat_map(|b| &mut b.statements) {
        if let Some(frame) = frame_of(&mut st.kind) {
            frame.ordinal = map[&frame.ordinal];
        }
    }
    // the registrations of the lenders' views (each is that of the binding's arm or block: it is gone only if they
    // are unreachable, and the binding with them)
    body.lenders.retain(|_, id| renumbered(id));
    // the checks of the measures' evaluations (a check of unreachable code is gone, and no longer keeps them)
    for m in &mut body.measures {
        m.checks.retain_mut(|id| map.get(&id.ordinal).map(|o| id.ordinal = *o).is_some());
    }
    let mut entries: Vec<InstrInfo> = map
        .iter()
        .map(|(prov, new)| {
            let r = &sites.recs[*prov as usize];
            InstrInfo {
                id: InstrId { item, kind: r.kind, ordinal: *new },
                origin: r.origin,
                description: r.description.clone(),
                category: r.category,
                role: match r.role {
                    // the assumption is a site of the same body
                    SiteRole::AssumedTest(s) => {
                        SiteRole::AssumedTest(InstrId { item, kind: s.kind, ordinal: map[&s.ordinal] })
                    }
                    role => role,
                },
                related: r.related.clone(),
                subjects: r.subjects.clone(),
            }
        })
        .collect();
    entries.sort_by_key(|i| i.id);
    instrs.extend(entries);
}

/// The acquisition of the frame lock that the operation on inner locks `st` belongs to.
fn frame_of(st: &mut mir::StatementKind) -> Option<&mut InstrId> {
    match st {
        mir::StatementKind::ReleaseInner { frame, .. } => Some(frame),
        mir::StatementKind::Rt(op) => match &mut op.kind {
            mir::RtOpKind::InnerMark { frame, .. } | mir::RtOpKind::InnerLock { frame, .. } => Some(frame),
            _ => None,
        },
        _ => None,
    }
}

/// Calls `f` on every instrumentation id in the body: runtime operations, lifetime checks of destruction groups
/// and the sites of calls (checks performed by intrinsics, the operations of context starts).
fn visit_ids(body: &mut mir::Body, f: &mut dyn FnMut(&mut InstrId)) {
    for b in &mut body.blocks {
        for s in &mut b.statements {
            match &mut s.kind {
                mir::StatementKind::Rt(op) => f(&mut op.id),
                mir::StatementKind::DestroyGroup { check: Some(id), .. } => f(id),
                _ => {}
            }
        }
        if let mir::TerminatorKind::Call { callee, .. } = &mut b.terminator.kind {
            callee.sites_mut().into_iter().flatten().for_each(&mut *f);
        }
    }
}
