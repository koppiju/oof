//! Header-free locals (book: `hbc/lifetime.md`, "When no counting is needed"): locals that are the target of
//! some link but need no link count, see the module documentation of `lifetime`.

use std::collections::{BTreeSet, HashMap};

use super::link_flow::{Escape, Event, LinkFlow, Tgt};
use super::verdicts::{Linking, held_links, into_destroyed};
use crate::datastructures::instrumentation::{Reason, ReasonKind};
use crate::datastructures::ir::mir::{InstrId, Local, Place, StatementKind};
use crate::datastructures::types::def::DefId;
use crate::passes::hbc::dataflow::in_cycle;
use crate::passes::hbc::types::Crossing;

/// Result of the local-link analysis of one body.
#[derive(Debug, Default)]
pub(crate) struct LocalLinks {
    /// locals that are the target of some link
    pub linked: BTreeSet<Local>,
    /// linked locals that need no link count
    pub header_free: BTreeSet<Local>,
    /// why a linked local keeps its count
    pub reasons: HashMap<Local, Vec<Reason>>,
    /// why links into a linked local may exist that no holder of the body accounts for (escapes), each with the
    /// block the link escapes in: the part of `reasons` that the lifetime checks on the local's frame storage
    /// inherit that an escape may come before ([`LocalLinks::unseen_at`]), while the holders that may still link
    /// into it are known per check (`held`)
    pub unseen: HashMap<Local, Vec<(usize, Reason)>>,
    /// targets of whole-holder retains
    pub retains: HashMap<InstrId, Option<BTreeSet<Tgt>>>,
    /// the holders that may link into a linked local at a lifetime check that inspects it
    pub held: HashMap<(InstrId, Local), BTreeSet<Local>>,
}

impl LocalLinks {
    /// Why links into the local `l` may exist at a check that no holder of the body accounts for: the escapes of
    /// links into it in the blocks that `before` says may run before the check (in the same activation).
    ///
    /// *Soundness.* A local belongs to one activation of its function, and a link into it exists outside the
    /// holders of that activation only after one of the statements that let such a link escape has run in it. If
    /// none of them lies on a path to the check, every link into the local is in a holder when the check runs, as
    /// for a local of which no link escapes at all.
    pub(crate) fn unseen_at(&self, l: Local, before: &dyn Fn(usize) -> bool) -> Vec<Reason> {
        let escapes = self.unseen.get(&l).into_iter().flatten();
        escapes.filter(|(b, _)| before(*b)).map(|(_, r)| r.clone()).collect()
    }
}

/// Runs the local-link analysis on one body (`flow`: an analysis that reports the lifetime checks reading headers,
/// [`LinkFlow::inspecting`]; `names`: item paths of functions, for reasons).
pub(crate) fn local_links(flow: &LinkFlow, names: &dyn Fn(DefId) -> String) -> LocalLinks {
    let body = flow.body;
    let mut out = LocalLinks::default();
    for bb in &body.blocks {
        for st in &bb.statements {
            if let StatementKind::Assign(_, rv) = &st.kind
                && let Some(place) = rv.linked_place()
                && place.global.is_none()
                && flow.rel.first_crossing(&body.locals, place).1 == Crossing::None
            {
                out.linked.insert(place.local);
            }
        }
    }
    let cyclic = in_cycle(body);
    let mut reasons: HashMap<Local, BTreeSet<Reason>> = HashMap::new();
    let mut unseen: HashMap<Local, BTreeSet<(usize, Reason)>> = HashMap::new();
    let name = |l: Local| flow.desc(&Place::local(l));
    flow.run(&mut |b, e| match e {
        Event::Escape(t, kind) => {
            for x in t {
                if let Tgt::Local(l) = x {
                    let r = match &kind {
                        Escape::Stored(sink) => Reason::new(
                            ReasonKind::StoredLink,
                            format!("a link to `{}` is stored in {}", name(l), flow.sink_desc(sink)),
                        ),
                        Escape::IntoParam => Reason::new(
                            ReasonKind::StoredLink,
                            format!("a link to `{}` is stored in storage that a parameter gives access to", name(l)),
                        ),
                        Escape::Context { .. } => Reason::new(
                            ReasonKind::StoredLink,
                            format!("a link to `{}` is stored in a task", name(l)),
                        ),
                        Escape::Returned => {
                            Reason::new(ReasonKind::StoredLink, format!("a link to `{}` is returned", name(l)))
                        }
                        Escape::Callee(Some(f)) => Reason::new(
                            ReasonKind::StoredLink,
                            format!("a link to `{}` is passed to `{}`, which may store it", name(l), names(*f)),
                        ),
                        Escape::Callee(None) => Reason::new(
                            ReasonKind::UnknownCallee,
                            format!("a link to `{}` is passed to a function whose effects are not known", name(l)),
                        ),
                    };
                    reasons.entry(l).or_default().insert(r.clone());
                    unseen.entry(l).or_default().insert((b, r));
                }
            }
        }
        Event::Uses(t) => {
            for x in t {
                if let Tgt::Local(l) = x {
                    reasons.entry(l).or_default().insert(Reason::new(
                        ReasonKind::MetadataUse,
                        format!("other runtime checks read what is recorded about `{}` at run time", name(l)),
                    ));
                }
            }
        }
        Event::Inspect { check, root, holders } => {
            let linking = Linking { check, holders: &holders, in_loop: cyclic[b] };
            let into = into_destroyed(&name(root));
            let held = held_links(flow.rel, body, &linking, &into);
            if !held.is_empty() {
                reasons.entry(root).or_default().extend(held);
            }
            out.held.entry((check, root)).or_default().extend(holders);
        }
        Event::Retain(id, t) => {
            let e = out.retains.entry(id).or_insert_with(|| t.clone());
            // several states for one retain (cannot happen: each statement is visited once per block)
            if *e != t {
                *e = None;
            }
        }
        // for the summaries, and the events of the region analysis (`regions`)
        Event::StoresInto(_)
        | Event::Mixes { .. }
        | Event::Departs { .. }
        | Event::Result(_)
        | Event::Arrives { .. }
        | Event::ExposesDeparted
        | Event::Strays { .. }
        | Event::Shuffles(_)
        | Event::HeapLink(_)
        | Event::Owners { .. }
        | Event::Opens(_)
        | Event::RegionCheck(_)
        | Event::Install(_)
        | Event::CallSite(_)
        | Event::DestructorSite(_)
        | Event::Fresh(_)
        | Event::LockEnd { .. }
        | Event::LockTarget(_)
        | Event::StoredIn { .. }
        | Event::StoredBehind { .. }
        | Event::OwnersOut(_)
        | Event::OwnerStored(_)
        | Event::Leaves { .. }
        | Event::ViewPlace { .. } => {}
    });
    // Shared-mutable variables carry their lock in the header, so they are never header-free. Their lifetime
    // checks need no reason of their own: another thread reaches the variable only through a link it was given,
    // and such a link is either lent to the future of a quiet context (it ends at the join, like the links the
    // context derives from it) or an escape, which is `unseen` already.
    for l in out.linked.iter().filter(|l| body.local(**l).sync) {
        let r = Reason::new(ReasonKind::Threads, format!("`{}` is `sync` storage", name(*l)));
        reasons.entry(*l).or_default().insert(r);
    }
    out.unseen = unseen.into_iter().map(|(l, r)| (l, r.into_iter().collect())).collect();
    for l in &out.linked {
        match reasons.remove(l) {
            Some(r) => {
                out.reasons.insert(*l, r.into_iter().collect());
            }
            None => {
                out.header_free.insert(*l);
            }
        }
    }
    out
}
