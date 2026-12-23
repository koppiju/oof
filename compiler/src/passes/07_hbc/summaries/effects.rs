//! What one run of the link-flow analysis over a body says about every summary that depends on it ([`Effects`]).
//! All of them are read from the events of the same run, so the fixpoint analyses a body once per round instead
//! of once per summary.

use std::collections::BTreeSet;

use super::{Lodge, LodgeAt, Mix, Mixed, Returned, Summaries};
use crate::datastructures::ir::mir::{Body, Local};
use crate::passes::hbc::lifetime::{Escape, Event, LinkFlow, Tgt};
use crate::passes::hbc::types::TypeRel;

/// The receiver `self` of a destructor: its first parameter.
const RECEIVER: Local = Local(1);

/// Where owned storage may leave the regions of the locals of a body.
#[derive(Default)]
pub(super) struct Departures {
    /// into storage the callers do not know (the `departs` summary)
    pub anywhere: bool,
    /// into storage these parameters give access to (`departs_into`)
    pub into: Vec<usize>,
    /// into storage reached through links the callers stored (`departs_found`)
    pub found: bool,
}

/// The effects of a body, with the current summaries of its callees (see the module documentation of
/// `summaries` for the meaning of each summary).
pub(super) struct Effects {
    /// the link parameters that may be retained (`retains`)
    pub retained: Vec<usize>,
    /// the parameters a link the callers stored behind may be kept of (`leaks`)
    pub leaked: Vec<usize>,
    /// the parameters into whose storage links may be stored (`stores_into`)
    pub written: Vec<usize>,
    /// where owned storage may leave the regions of the locals (`departs`, `departs_into`, `departs_found`)
    pub departures: Departures,
    /// where lodged links may be left (`lodges`; nowhere unless the function settles)
    pub lodged: BTreeSet<Lodge>,
    /// whether a returned link may be neither derived from a parameter nor lodged (`returns_foreign`)
    pub returns_foreign: bool,
    /// per parameter, how a returned link may be derived from it (`returns`)
    pub returned: Vec<Returned>,
    /// per parameter, behind which parameters the links given through it may be stored (`mixes`)
    pub mixed: Vec<Mixed>,
}

impl Effects {
    /// The effects of `body` by one run of its link flow with the summaries `sums`.
    pub(super) fn of(rel: &TypeRel, body: &Body, sums: &Summaries) -> Effects {
        let flow = LinkFlow::new(rel, body, sums);
        let mut out = Effects {
            retained: Vec::new(),
            leaked: Vec::new(),
            written: Vec::new(),
            departures: Departures::default(),
            lodged: BTreeSet::new(),
            returns_foreign: false,
            returned: vec![Returned::default(); body.arg_count],
            mixed: vec![Mixed::default(); body.arg_count],
        };
        let destructor = rel.tcx.destructor_owners().implicit_destructor_owner(body.owner).is_some();
        flow.run(&mut |_, e| out.record(&flow, destructor, e));
        out
    }

    /// Adds what the event `e` of the run of `flow` (over an `@implicit` destructor if `destructor`) contributes to
    /// the effects.
    fn record(&mut self, flow: &LinkFlow, destructor: bool, e: Event) {
        match e {
            // a destructor leaves its receiver to the destructors after it: a link into heap storage of its own
            // that it stores there is theirs to find (and the destruction's to check), whether it settles or not
            Event::StoredIn { carrier: RECEIVER, links, .. }
                if destructor && links.iter().any(|t| matches!(t, Tgt::Owned(_))) =>
            {
                self.lodged.insert(Lodge { at: LodgeAt::Receiver, reached: false });
            }
            Event::Escape(targets, Escape::Returned) => self.returned_links(flow, &targets),
            // a link stored behind a parameter is the business of `mixes` and `lodges`
            Event::Escape(_, Escape::IntoParam) => {}
            Event::Escape(targets, _) => {
                self.retained.extend(targets.iter().filter_map(|t| link_param(*t)));
                self.leaked.extend(targets.iter().filter_map(|t| carried_by(*t)));
            }
            Event::StoresInto(targets) => self.written.extend(targets.iter().filter_map(|t| param_index(*t))),
            Event::Departs { into, found } => {
                self.departures.found |= found;
                match into {
                    None => self.departures.anywhere = true,
                    Some(params) => self.departures.into.extend(params.into_iter().map(|i| i as usize)),
                }
            }
            Event::Mixes { from, into } => self.mixes(flow, &from, &into),
            Event::Result(targets) => {
                for t in targets.iter().filter(|t| matches!(t, Tgt::Carried(_))) {
                    if let Some(r) = param_index(*t).and_then(|i| self.returned.get_mut(i)) {
                        r.read = true;
                    }
                }
            }
            _ => {}
        }
    }

    /// Links with the `targets` are returned.
    fn returned_links(&mut self, flow: &LinkFlow, targets: &BTreeSet<Tgt>) {
        if targets.iter().any(|t| flow.lodges(*t)) {
            self.lodged.insert(Lodge { at: LodgeAt::Result, reached: false });
        }
        self.returns_foreign |= targets.iter().any(|t| t.param().is_none() && !flow.lodges(*t));
        for t in targets {
            let Some(r) = param_index(*t).and_then(|i| self.returned.get_mut(i)) else { continue };
            match t {
                Tgt::Param(_) => r.direct = true,
                Tgt::ParamOwned(_) => r.owned = true,
                _ => r.found = true,
            }
        }
    }

    /// Links with the targets `from` are stored behind the parameters that the targets `into` name.
    fn mixes(&mut self, flow: &LinkFlow, from: &BTreeSet<Tgt>, into: &BTreeSet<Tgt>) {
        let reached = |d: &Tgt| matches!(d, Tgt::Carried(_));
        if from.iter().any(|t| flow.lodges(*t)) {
            let lodge = |d: &Tgt| Some(Lodge { at: LodgeAt::Behind(param_index(*d)?), reached: reached(d) });
            self.lodged.extend(into.iter().filter_map(lodge));
        }
        for t in from {
            let Some(mixed) = param_index(*t).and_then(|j| self.mixed.get_mut(j)) else { continue };
            let (found, below) = (matches!(t, Tgt::Carried(_)), matches!(t, Tgt::ParamOwned(_)));
            let behind = |d: &Tgt| Some(Mix { found, below, behind: param_index(*d)?, reached: reached(d) });
            mixed.extend(into.iter().filter_map(behind));
        }
    }
}

/// The parameter a target names, if any.
fn param_index(t: Tgt) -> Option<usize> {
    t.param().map(|i| i as usize)
}

/// The link parameter a target in its storage root stands for. (Heap storage owned by a parameter's target is the
/// business of the region summaries.)
fn link_param(t: Tgt) -> Option<usize> {
    match t {
        Tgt::Param(i) => Some(i as usize),
        _ => None,
    }
}

/// The parameter whose callers stored the link.
fn carried_by(t: Tgt) -> Option<usize> {
    match t {
        Tgt::Carried(i) => Some(i as usize),
        _ => None,
    }
}
