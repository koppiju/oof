//! Effect summaries of functions (analysis notes §3), computed bottom-up as whole-program fixpoints.
//!
//! - `retains(i)`: the function may store (a copy of, or a link derived from) its link parameter `i` somewhere that
//!   outlives the call (a heap object, a field, a global, an aggregate, or a parameter of a callee that retains
//!   it). Returning the link is *not* a retain; callers treat the result of a call that returns links as derived
//!   from all link arguments.
//! - `uses_metadata(i)`: a runtime operation of the function, or of a callee it passes the link to, may read or
//!   write the metadata (header) of the storage root that link parameter `i` points into: a held view, an access
//!   or availability check or update, an ownership operation, or a checked destruction of a place reached through
//!   the link. Computed by [`compute_metadata_uses`] on the operations that remain after the other checks and the
//!   bookkeeping observed only by them have been erased (phase 2 of `hbc`); until then the map is empty, which
//!   makes every callee unknown (conservative). A caller's local whose links are passed to such a parameter needs
//!   its header (`lifetime`, header-free locals, condition 2).
//!
//! Calls through function pointers and to functions without a body (`extern`) use the unknown-callee summary:
//! every parameter retained and its metadata used.
//!
//! *Soundness.* All summaries are least fixpoints over the call graph starting from "no effect": an effect is
//! recorded as soon as one statement of the function or one callee's summary has it, and the iteration stops when
//! no summary changes, so every finite chain of calls that has an effect is accounted for.

use std::collections::{BTreeSet, HashMap};

use super::lifetime::{Escape, Event, LinkFlow, Tgt};
use super::sorted_defs;
use super::types::TypeRel;
use crate::datastructures::ir::mir::Body;
use crate::datastructures::types::def::DefId;

#[derive(Debug, Default, Clone)]
pub(crate) struct Summaries {
    /// per function with a body: whether parameter `i` may be retained
    pub retains: HashMap<DefId, Vec<bool>>,
    /// per function with a body: whether the metadata of the root parameter `i` points into may be used (empty
    /// until [`compute_metadata_uses`] has run)
    pub uses_metadata: HashMap<DefId, Vec<bool>>,
}

impl Summaries {
    /// `None` for unknown callees.
    pub fn retains(&self, f: DefId, i: usize) -> Option<bool> {
        self.retains.get(&f).map(|v| v.get(i).copied().unwrap_or(true))
    }

    /// Whether `f` may use the metadata of the root its link parameter `i` points into; `None` for unknown callees.
    pub fn uses_metadata(&self, f: DefId, i: usize) -> Option<bool> {
        self.uses_metadata.get(&f).map(|v| v.get(i).copied().unwrap_or(true))
    }
}

/// The summaries of all functions with a body (least fixpoint, see the module documentation), except
/// `uses_metadata` ([`compute_metadata_uses`]).
pub(crate) fn compute(rel: &TypeRel, bodies: &HashMap<DefId, Body>) -> Summaries {
    let defs = sorted_defs(bodies);
    let mut sums = Summaries {
        retains: no_params(bodies),
        uses_metadata: HashMap::new(),
    };
    loop {
        let mut changed = false;
        for d in &defs {
            let retained = marked_params(rel, &bodies[d], &sums, &|e| match e {
                Event::Escape(t, kind) if *kind != Escape::Returned => Some(t),
                _ => None,
            });
            changed |= mark(sums.retains.get_mut(d).expect("summary"), retained);
        }
        if !changed {
            return sums;
        }
    }
}

/// Computes the `uses_metadata` summaries (least fixpoint) from the runtime operations remaining in `bodies`.
pub(crate) fn compute_metadata_uses(rel: &TypeRel, bodies: &HashMap<DefId, Body>, sums: &mut Summaries) {
    let defs = sorted_defs(bodies);
    sums.uses_metadata = no_params(bodies);
    loop {
        let mut changed = false;
        for d in &defs {
            let used = marked_params(rel, &bodies[d], sums, &|e| match e {
                Event::Uses(t) => Some(t),
                _ => None,
            });
            changed |= mark(sums.uses_metadata.get_mut(d).expect("summary"), used);
        }
        if !changed {
            return;
        }
    }
}

/// "No effect on any parameter" for every function with a body.
fn no_params(bodies: &HashMap<DefId, Body>) -> HashMap<DefId, Vec<bool>> {
    bodies.iter().map(|(d, b)| (*d, vec![false; b.arg_count])).collect()
}

/// The parameters of `body` among the targets that `pick` selects from the link-flow events (with the current
/// summaries of the callees).
fn marked_params(
    rel: &TypeRel,
    body: &Body,
    sums: &Summaries,
    pick: &dyn Fn(&Event) -> Option<&BTreeSet<Tgt>>,
) -> Vec<usize> {
    let flow = LinkFlow { rel, body, summaries: sums };
    let mut out = Vec::new();
    flow.run(&mut |_, e| {
        let params = pick(&e).into_iter().flatten().filter_map(|x| match x {
            Tgt::Param(i) => Some(*i as usize),
            _ => None,
        });
        out.extend(params);
    });
    out
}

/// Sets the flags of the parameters `marks`; returns whether one changed.
fn mark(flags: &mut [bool], marks: Vec<usize>) -> bool {
    let mut changed = false;
    for i in marks {
        if i < flags.len() && !flags[i] {
            flags[i] = true;
            changed = true;
        }
    }
    changed
}
