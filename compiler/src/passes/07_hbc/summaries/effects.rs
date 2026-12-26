//! What one run of the link-flow analysis over a body says about every summary that depends on it ([`Effects`]).
//! All of them are read from the events of the same run, so the fixpoint analyses a body once per round instead
//! of once per summary.

use std::collections::BTreeSet;

use super::{Arrivals, Lodge, LodgeAt, Mix, Mixed, Returned, Summaries};
use crate::datastructures::ir::mir::{Body, Local};
use crate::passes::hbc::lifetime::{Escape, Event, LinkFlow, Marks, Tgt};
use crate::passes::hbc::types::TypeRel;

/// The receiver `self` of a destructor: its first parameter.
const RECEIVER: Local = Local(1);

/// Where owned storage may leave the regions of the locals of a body.
#[derive(Default)]
pub(super) struct Departures {
    /// into storage the callers do not know (the `departs` summary)
    pub elsewhere: bool,
    /// into storage these parameters give access to (`departs_into`)
    pub into: Vec<usize>,
    /// into storage reached through links the callers stored (`departs_found`)
    pub found: bool,
}

/// What arrives in heap storage of the function's own regions after that storage may have left them, for the result or
/// for the storage of a parameter. No target tells where it is by then, so it counts for every place where owned
/// storage has gone ([`Effects::spread`]).
#[derive(Default)]
struct Strayed {
    /// the marks of the heap storage that arrives there, or that a link which got out of sight leads into
    marks: BTreeSet<Tgt>,
    /// whether links that the callers do not follow are stored there
    links: bool,
}

/// The effects of a body, with the current summaries of its callees (see the module documentation of
/// `summaries` for the meaning of each summary).
pub(super) struct Effects {
    /// the targets of the links that may be kept, as far as they name parameters (`keeps`)
    pub kept: Vec<Tgt>,
    /// the marks of the heap storage that may arrive in the result and behind the parameters (`arrivals`)
    pub arrivals: Arrivals,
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
            kept: Vec::new(),
            arrivals: Arrivals::none(body.arg_count),
            written: Vec::new(),
            departures: Departures::default(),
            lodged: BTreeSet::new(),
            returns_foreign: false,
            returned: vec![Returned::default(); body.arg_count],
            mixed: vec![Mixed::default(); body.arg_count],
        };
        let destructor = rel.tcx.destructor_owners().implicit_destructor_owner(body.owner).is_some();
        let mut strayed = Strayed::default();
        flow.run(&mut |_, e| out.record(&flow, destructor, e, &mut strayed));
        out.spread(strayed);
        out.join_storage();
        out
    }

    /// Adds what `strayed` to the effects on the result and on every parameter behind which owned storage may be left.
    /// (Storage that went elsewhere is out of sight for the callers.)
    fn spread(&mut self, strayed: Strayed) {
        self.arrivals.result.extend(&strayed.marks);
        for i in &self.departures.into {
            if let Some(behind) = self.arrivals.behind.get_mut(*i) {
                behind.extend(&strayed.marks);
            }
        }
        if strayed.links {
            self.returns_foreign = true;
            self.written.extend(&self.departures.into);
        }
    }

    /// Where heap storage moves from what parameter `j` gives access to behind parameter `i`, the links behind `j` go on
    /// pointing into it: what is stored there behind `i` is read back behind `j`. So the links found behind `i` count
    /// as stored behind `j`. (The other direction is a store like any other: the storage carries its links along.)
    fn join_storage(&mut self) {
        for (i, marks) in self.arrivals.behind.iter().enumerate() {
            for mark in marks {
                let (j, reached) = match mark {
                    Tgt::TakenFrom(j) => (*j as usize, false),
                    Tgt::TakenBehind(j) => (*j as usize, true),
                    _ => continue,
                };
                if i != j {
                    self.mixed[i].insert(Mix { found: true, below: false, behind: j, reached });
                }
            }
        }
    }

    /// Adds what the event `e` of the run of `flow` (over an `@implicit` destructor if `destructor`) contributes to
    /// the effects, and to what `strayed`.
    fn record(&mut self, flow: &LinkFlow, destructor: bool, e: Event, strayed: &mut Strayed) {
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
            // every other escape keeps the link where the callers do not follow it (a link into storage of this
            // function concerns them only if the storage has left it: `ExposesDeparted`; one of unknown origin has
            // been out of sight before)
            Event::Escape(targets, _) => self.kept.extend(targets.iter().filter(|t| t.param().is_some())),
            Event::StoresInto(targets) => {
                self.written.extend(targets.iter().filter_map(|t| param_index(*t)));
                // (a link of unknown origin leads to storage that has got out of sight, for the callers as well if it
                // is theirs: they expect unknown links there)
                strayed.links |= targets.iter().any(|t| matches!(t, Tgt::Owned(_)));
            }
            Event::Departs { into, elsewhere, found } => {
                self.departures.elsewhere |= elsewhere;
                self.departures.found |= found;
                self.departures.into.extend(into.into_iter().map(|i| i as usize));
            }
            Event::ExposesDeparted => strayed.marks.extend(Marks::unknown().iter()),
            Event::Mixes { from, into } => self.mixes(flow, &from, &into),
            Event::Arrives { into, marks } => self.arrive(into.as_ref(), &marks, strayed),
            Event::Result(targets) => {
                // (what else the result may contain is said by `Escape::Returned`)
                for t in targets.iter().filter(|t| matches!(t, Tgt::Carried(_))) {
                    if let Some(r) = param_index(*t).and_then(|i| self.returned.get_mut(i)) {
                        r.read = true;
                    }
                }
            }
            // storage of the function's own locals
            Event::StoredIn { .. } | Event::HeapLink(_) => {}
            // where a link is stored is reported by `Escape`, `Mixes` and `StoresInto` as well
            Event::StoredBehind { .. } => {}
            // checks and headers, which have summaries of their own
            Event::Inspect { .. } | Event::Uses(_) | Event::Retain(..) | Event::ViewPlace { .. } => {}
            // the region analysis, which this run does not report
            Event::Owners { .. }
            | Event::Strays { .. }
            | Event::Shuffles(_)
            | Event::Opens(_)
            | Event::RegionCheck(_)
            | Event::Install(_)
            | Event::CallSite(_)
            | Event::DestructorSite(_)
            | Event::Fresh(_)
            | Event::LockTarget(_)
            | Event::LockEnd { .. }
            | Event::OwnersOut(_)
            | Event::OwnerStored(_)
            | Event::Leaves { .. } => {}
        }
    }

    /// Heap storage with the `marks` arrives in the storage links with the targets `into` point into, or in the result
    /// (`None`).
    fn arrive(&mut self, into: Option<&BTreeSet<Tgt>>, marks: &Marks, strayed: &mut Strayed) {
        let Some(into) = into else { return self.arrivals.result.extend(marks.iter()) };
        for t in into {
            match param_index(*t) {
                Some(i) => self.arrivals.behind[i].extend(marks.iter()),
                None => strayed.marks.extend(marks.iter()),
            }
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
