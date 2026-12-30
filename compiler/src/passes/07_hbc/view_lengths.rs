//! The most elements a slice can have, where it is taken of an array: the length of an array is part of its type, so
//! every slice of `[u32; 6] a` has at most 6 elements, whatever the elements are and however they change.
//!
//! A *length bound* is a flow-insensitive invariant of a local: at every point of every execution at which the local
//! holds a slice, or a link to one, that slice has at most so many elements. A local gets one if
//!
//! - its type is a slice (`[]T`, `[]mut T`) or a shared link to one (`&[]T`, the receiver of the methods of slices),
//!   it is not shared-mutable and does not change through links ([`TypeRel::writable_through_links`]);
//! - every assignment to it assigns a slice of an array (`a[..]`, `&a` as a slice), a string literal, a slice with a
//!   constant upper bound (`s[..8]`), a slice, copy or link of a local with a bound, or what such a link leads to;
//! - no call stores a result in it, and it is no parameter, unless the bound of the parameter is known from all calls
//!   of the function ([`super::ranges`]).
//!
//! *Soundness.* Safe code makes a slice only from a sequence, and taking a part of one makes it no longer. The slice in
//! a local with a bound was put there by one of the assignments, since nothing else can change the local. A link to a
//! slice local leads to that local, whose bound holds at all times, so also whenever the link is read.
//! (A slice handle that unsafe code writes to memory reaches a local only by an assignment without a bound.)

use super::types::TypeRel;
use crate::datastructures::ir::mir::{
    Body, Const, Local, Operand, Place, Projection, RtOp, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::types::ty::TyKind;
use crate::utils::fx_hash::FxHashMap;

/// The length bounds of the locals of one body (see the module documentation).
#[derive(Debug, Default)]
pub(crate) struct ViewLengths {
    bounds: FxHashMap<Local, u64>,
}

/// Where a slice that is assigned to a local comes from.
#[derive(Debug, Clone, Copy)]
struct Source {
    /// the most elements it has for what it is: a slice of an array, or one with a constant upper bound
    at_most: Option<u64>,
    /// the local it is (a part of) the slice of
    local: Option<Local>,
}

impl ViewLengths {
    /// The length bounds of the locals of `body`; `param`: those of its parameters.
    pub(crate) fn of(rel: &TypeRel, body: &Body, param: &dyn Fn(Local) -> Option<u64>) -> ViewLengths {
        let mut sources: FxHashMap<Local, Option<Vec<Source>>> = FxHashMap::default();
        for (i, _) in body.locals.iter().enumerate().filter(|(_, d)| !d.sync && holds_slice(rel, rel.kind(d.ty))) {
            let l = Local(i as u32);
            let given = |bound| vec![Source { at_most: Some(bound), local: None }];
            let is_param = (1..=body.arg_count).contains(&i);
            sources.insert(l, if is_param { param(l).map(given) } else { Some(Vec::new()) });
        }
        if sources.is_empty() {
            return ViewLengths::default();
        }
        for l in rel.writable_through_links(body) {
            sources.remove(&l);
        }
        // `None`: the local holds something else than a slice with a known source
        let mut assign = |dest: &Place, source: Option<Source>| {
            if let Some(known) = sources.get_mut(&dest.local).filter(|_| dest.global.is_none()) {
                match (known.as_mut(), source.filter(|_| dest.whole_local().is_some())) {
                    (Some(known), Some(source)) => known.push(source),
                    _ => *known = None,
                }
            }
        };
        for bb in &body.blocks {
            for st in &bb.statements {
                match &st.kind {
                    StatementKind::Assign(dest, rv) => assign(dest, source(rel, body, rv)),
                    StatementKind::SetNone(p) | StatementKind::Rt(RtOp { test: Some(p), .. }) => assign(p, None),
                    _ => {}
                }
            }
            if let TerminatorKind::Call { destination, .. } = &bb.terminator.kind {
                assign(destination, None);
            }
        }
        let known = sources.into_iter().filter_map(|(l, s)| Some((l, s.filter(|s| !s.is_empty())?))).collect();
        ViewLengths { bounds: solve(known) }
    }

    /// The most elements the slice at `p` can have: a local with a bound, or what such a link leads to.
    pub(crate) fn of_place(&self, p: &Place) -> Option<u64> {
        let whole = p.global.is_none() && matches!(p.projection.as_slice(), [] | [Projection::Deref]);
        self.bounds.get(&p.local).copied().filter(|_| whole)
    }
}

/// The bounds that follow from the `sources`: a local whose sources all have one has the largest of them. (Locals that
/// only get their slices from each other have none.)
fn solve(mut sources: FxHashMap<Local, Vec<Source>>) -> FxHashMap<Local, u64> {
    let mut bounds: FxHashMap<Local, u64> = FxHashMap::default();
    loop {
        let bound = |s: &Source| {
            let local = s.local.and_then(|l| bounds.get(&l).copied());
            [s.at_most, local].into_iter().flatten().min()
        };
        let largest = |of: &Vec<Source>| of.iter().map(bound).try_fold(0, |most, b| Some(b?.max(most)));
        let found: Vec<(Local, u64)> = sources.iter().filter_map(|(l, of)| Some((*l, largest(of)?))).collect();
        if found.is_empty() {
            return bounds;
        }
        for (l, bound) in found {
            sources.remove(&l);
            bounds.insert(l, bound);
        }
    }
}

/// Whether a local of this type holds a slice, or a shared link to one.
fn holds_slice(rel: &TypeRel, kind: &TyKind) -> bool {
    match kind {
        TyKind::Slice { .. } => true,
        TyKind::Link { mutable: false, target, .. } => matches!(rel.kind(*target), TyKind::Slice { .. }),
        _ => false,
    }
}

/// The source of the slice (or of the slice behind the link) that `rv` is, if it is one of the forms that have one.
fn source(rel: &TypeRel, body: &Body, rv: &Rvalue) -> Option<Source> {
    let (place, end) = match rv {
        Rvalue::SliceOf { place, hi, .. } => (rel.sliced_sequence(&body.locals, place), hi.as_ref()),
        Rvalue::Link { place, .. } | Rvalue::Use(Operand::Copy(place) | Operand::Move(place)) => (place.clone(), None),
        Rvalue::Use(Operand::Const(Const::Str { bytes, .. })) => {
            return Some(Source { at_most: Some(bytes.len() as u64), local: None });
        }
        _ => return None,
    };
    let array = match rel.kind(rel.place_ty(&body.locals, &place)?) {
        TyKind::Array { len, .. } => Some(len.value()),
        _ => None,
    };
    let end = match end {
        Some(Operand::Const(Const::Int { value, .. })) => u64::try_from(*value).ok(),
        _ => None,
    };
    let whole = place.global.is_none() && matches!(place.projection.as_slice(), [] | [Projection::Deref]);
    let at_most = [array, end].into_iter().flatten().min();
    Some(Source { at_most, local: whole.then_some(place.local) })
}
