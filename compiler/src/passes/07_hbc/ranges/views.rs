//! What the calls of a function pass for its parameters that are views (slices, and shared links to them): the range of
//! their lengths and the range of their elements, for functions whose calls are all known.
//!
//! `[1, 2, 3].sum()` calls `sum` with a slice of a constant array: inside of `sum`, `this` has at most 3 elements, and
//! they are at most 3. A parameter gets the hull of what all calls of the program pass ([`joined`]); where one call
//! passes something nothing is known about, nothing is known about the parameter. The function stays one function: its
//! checks are removed for all callers or for none.
//!
//! *Soundness.* What a local view of a caller has is an invariant ([`Elements`], [`ViewLengths`]): it holds at all
//! times, not only at the call, so also for a link to the view while the function runs. A function is *closed* if every
//! call that may start it is a call by name in a body of the program ([`closed_functions`]). Which arguments count is
//! decided by the types of its parameters alone: every call gives an answer for each of them, whatever operand it
//! passes, and one that is not understood is the answer "unknown" ([`Ranges::passed_views`]). The summaries of a round
//! rest on those of the round before, so they hold as [`super::summaries_with_results`] explains.
//!
//! [`Elements`]: crate::passes::hbc::elements::Elements
//! [`ViewLengths`]: crate::passes::hbc::view_lengths::ViewLengths

use std::collections::HashMap;

use super::Ranges;
use super::interval::Interval;
use crate::datastructures::ir::mir::{Body, Callee, Const, Local, Operand, TerminatorKind};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyKind;
use crate::passes::hbc::access::foreign::unknown_callers;
use crate::passes::hbc::entry_points::is_main;
use crate::passes::hbc::types::TypeRel;
use crate::utils::fx_hash::FxHashMap;

/// What is known about a view.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(super) enum ViewPart {
    Length,
    Elements,
}

/// A part of the view that a parameter of a function is.
pub(super) type ViewParam = (DefId, Local, ViewPart);

/// What the calls of a body pass for the parameters that are views; `None`: an argument nothing is known about.
pub(super) type PassedViews = Vec<(ViewParam, Option<Interval>)>;

/// The parameters that are views, of the functions that have some and run only where a body of the program calls them
/// by name.
pub(super) type ClosedFunctions = FxHashMap<DefId, Vec<Local>>;

/// The [`ClosedFunctions`] of the program. None in a library, which others may call.
pub(super) fn closed_functions(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> ClosedFunctions {
    if !bodies.keys().any(|d| is_main(rel, *d)) {
        return ClosedFunctions::default();
    }
    let unknown = unknown_callers(rel, bodies);
    let typed = rel.tcx.typed;
    let called_otherwise = |d: DefId| {
        is_main(rel, d)
            || unknown.contains(&d)
            || typed.contexts.contains_key(&d)
            || typed.tests.contains(&d)
            || typed.fns.get(&d).is_none_or(|sig| sig.entry_hook)
    };
    let views = |body: &Body| body.args().filter(|l| is_view(rel, rel.kind(body.local(*l).ty))).collect::<Vec<Local>>();
    let with_views = bodies.iter().map(|(d, body)| (*d, views(body))).filter(|(_, views)| !views.is_empty());
    with_views.filter(|(d, _)| !called_otherwise(*d)).collect()
}

/// Whether a value of the type is a slice or a shared link to a slice or an array.
fn is_view(rel: &TypeRel, kind: &TyKind) -> bool {
    match kind {
        TyKind::Slice { .. } => true,
        TyKind::Link { mutable: false, target, .. } => {
            matches!(rel.kind(*target), TyKind::Slice { .. } | TyKind::Array { .. })
        }
        _ => false,
    }
}

/// The hulls of what is passed for the parameters, for those where every call passes a view something is known about.
pub(super) fn joined<'p>(passed: impl Iterator<Item = &'p PassedViews>) -> HashMap<ViewParam, Interval> {
    let mut views: HashMap<ViewParam, Option<Interval>> = HashMap::new();
    for (param, range) in passed.flatten() {
        views.entry(*param).and_modify(|all| *all = all.zip(*range).map(|(a, b)| a.hull(b))).or_insert(*range);
    }
    views.into_iter().filter_map(|(param, range)| Some((param, range?))).collect()
}

impl Ranges<'_> {
    /// What the calls of the body pass for the parameters of [`ClosedFunctions`]: an entry for every part of each of
    /// them, at every call.
    pub(super) fn passed_views(&self) -> PassedViews {
        let mut passed = PassedViews::new();
        for bb in &self.body.blocks {
            let TerminatorKind::Call { callee, args, .. } = &bb.terminator.kind else { continue };
            let (f, known) = match callee {
                Callee::Fn(f) => (*f, true),
                Callee::Spawn(spawn) => (spawn.func, false),
                // (a function that is called through a pointer is not closed, and intrinsics are no functions)
                Callee::Indirect(_) | Callee::Intrinsic { .. } => continue,
            };
            for param in self.summaries.view_params(f) {
                let argument = args.get(param.0 as usize - 1).filter(|_| known);
                let (length, elements) = argument.map_or((None, None), |a| self.view_passed(a));
                passed.push(((f, *param, ViewPart::Length), length));
                passed.push(((f, *param, ViewPart::Elements), elements));
            }
        }
        passed
    }

    /// The lengths and the elements that the view passed by the operand can have, where they are known.
    fn view_passed(&self, a: &Operand) -> (Option<Interval>, Option<Interval>) {
        let up_to = |n: u64| Interval { lo: 0, hi: n.into() };
        match a {
            Operand::Copy(p) | Operand::Move(p) => {
                let elements = self.elements.of_argument(a).and_then(|(lo, hi)| Interval::new(lo, hi));
                (self.view_lengths.of_place(p).map(up_to), elements)
            }
            Operand::Const(Const::Str { bytes, .. }) => {
                let characters = bytes.iter().map(|b| Interval::point(i128::from(*b)));
                (Some(up_to(bytes.len() as u64)), characters.reduce(Interval::hull))
            }
            Operand::Const(Const::EmptySequence { .. }) => (Some(up_to(0)), None),
            Operand::Const(_) => (None, None),
        }
    }
}
