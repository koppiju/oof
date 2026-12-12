//! Which link parameters of a function point to a growable array that the function may relocate (D236 through
//! calls).
//!
//! A caller that passes `&mut xs` for such a parameter while a link variable definitely links into the elements of
//! `xs` and is used after the call on every path has the same defect as one that pushes onto `xs` itself: the link
//! dangles whenever the array grows in the call. Two per-parameter facts decide it, both about the array the
//! parameter `p` points to (`*p`), for every function with a body:
//!
//! - *replaces*: the function may give `*p` another buffer or hand its buffer elsewhere: it writes or destroys the
//!   whole `*p`, passes it to `replace` or `swap`, moves out of it, reassigns `p`, lets the link escape (stores,
//!   returns or converts it), or passes it to a callee that may do so (or to an unknown one). A function that does
//!   none of this changes the array only by checked operations (`push`, `pop`) and writes to its elements, so the
//!   element buffer a caller's link points into stays the one of the caller's variable: the must analysis keeps
//!   its facts across such a call (`refutation`, "Lent arrays").
//! - *relocates*: the function may `push` onto or `pop` from `*p` with a relocation check that stays (the
//!   [`Relocator`]), directly or in a callee it passes the link to. The parameter is relocating only if it is not
//!   replaced as well: after a `replace`, the `push` may grow a buffer that the caller's link does not point into.
//!
//! Copies and reborrows of the parameter (`q = p`, `t = &mut *p`, every assignment of the local being one) are
//! followed as the parameter itself. Both facts are fixpoints over the call graph from "no effect"; a callee
//! without a body replaces every parameter and relocates none.

use std::collections::{BTreeSet, HashMap};

use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Body, Callee, InstrId, Local, Operand, Place, Projection, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyKind;
use crate::passes::hbc::sorted_defs;
use crate::passes::hbc::types::TypeRel;
use crate::utils::fx_hash::FxHashMap;

/// A `push` or `pop` that may relocate the array a parameter points to.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Relocator {
    /// its relocation check
    pub check: InstrId,
    pub op: Intrinsic,
    /// the function it is in and its source span
    pub owner: DefId,
    pub span: Span,
}

/// What a function does with one parameter that links to a growable array, before the effects of its callees are
/// known.
#[derive(Debug, Default, Clone)]
struct ParamUse {
    /// the function itself may replace the array (see the module documentation)
    replaces: bool,
    /// its own `push`es and `pop`s onto the array
    pushes: Vec<Relocator>,
    /// the callees it passes the link to, with the parameter that receives it
    passes: Vec<(DefId, usize)>,
}

/// The array parameters of the functions of a program (see the module documentation).
#[derive(Debug, Default)]
pub(crate) struct ArrayParams {
    /// per function with a body and parameter: its use (`None`: no link to a growable array)
    uses: HashMap<DefId, Vec<Option<ParamUse>>>,
    /// per function with a body and parameter: whether it may replace the array (the fixpoint)
    replaces: HashMap<DefId, Vec<bool>>,
}

impl ArrayParams {
    pub fn compute(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> ArrayParams {
        let uses: HashMap<DefId, Vec<Option<ParamUse>>> =
            bodies.iter().map(|(d, body)| (*d, param_uses(rel, body))).collect();
        let defs = sorted_defs(bodies);
        let mut replaces: HashMap<DefId, Vec<bool>> =
            uses.iter().map(|(d, u)| (*d, u.iter().map(|u| u.as_ref().is_none_or(|u| u.replaces)).collect())).collect();
        let mut changed = true;
        while changed {
            changed = false;
            for d in &defs {
                for (i, u) in uses[d].iter().enumerate() {
                    let Some(u) = u else { continue };
                    let via = u.passes.iter().any(|(g, j)| replaces.get(g).is_none_or(|v| v.get(*j).is_none_or(|r| *r)));
                    if via && !replaces[d][i] {
                        replaces.get_mut(d).expect("summary")[i] = true;
                        changed = true;
                    }
                }
            }
        }
        ArrayParams { uses, replaces }
    }

    /// Whether `f` may replace the array its parameter `i` points to (true for unknown callees and parameters that
    /// are no links to growable arrays).
    pub fn replaces(&self, f: DefId, i: usize) -> bool {
        self.replaces.get(&f).is_none_or(|v| v.get(i).is_none_or(|r| *r))
    }

    /// Per function with a body and parameter: a `push` or `pop` whose relocation check `stays` and that may
    /// relocate the array the parameter points to, if the parameter is relocating (see the module documentation).
    pub fn relocators(&self, stays: impl Fn(InstrId) -> bool) -> HashMap<DefId, Vec<Option<Relocator>>> {
        let mut out: HashMap<DefId, Vec<Option<Relocator>>> =
            self.uses.iter().map(|(d, u)| (*d, vec![None; u.len()])).collect();
        let mut defs: Vec<DefId> = self.uses.keys().copied().collect();
        defs.sort();
        let mut changed = true;
        while changed {
            changed = false;
            for d in &defs {
                for (i, u) in self.uses[d].iter().enumerate() {
                    let Some(u) = u.as_ref().filter(|_| !self.replaces(*d, i)) else { continue };
                    if out[d][i].is_some() {
                        continue;
                    }
                    let own = u.pushes.iter().find(|r| stays(r.check)).copied();
                    let via = || u.passes.iter().find_map(|(g, j)| out.get(g).and_then(|v| v.get(*j).copied().flatten()));
                    if let Some(r) = own.or_else(via) {
                        out.get_mut(d).expect("summary")[i] = Some(r);
                        changed = true;
                    }
                }
            }
        }
        out
    }
}

/// The uses of the parameters of `body` that link to growable arrays.
fn param_uses(rel: &TypeRel, body: &Body) -> Vec<Option<ParamUse>> {
    body.args()
        .map(|p| {
            let TyKind::Link { target, .. } = rel.kind(body.local(p).ty) else { return None };
            matches!(rel.kind(*target), TyKind::Buffer(_)).then(|| param_use(body, p))
        })
        .collect()
}

/// Whether the place is the whole target of a link in one of the locals `a` (`*q`).
fn whole_target(p: &Place, a: &BTreeSet<Local>) -> bool {
    p.global.is_none() && a.contains(&p.local) && p.projection == [Projection::Deref]
}

/// Whether the place is one of the locals `a`.
fn alias(p: &Place, a: &BTreeSet<Local>) -> bool {
    p.whole_local().is_some_and(|l| a.contains(&l))
}

/// Whether `rv` copies or reborrows a link in one of the locals `a` (`q`, `&mut *q`).
fn alias_source(rv: &Rvalue, a: &BTreeSet<Local>) -> bool {
    match rv {
        Rvalue::Use(Operand::Copy(q) | Operand::Move(q)) => alias(q, a),
        Rvalue::Link { place, .. } => whole_target(place, a),
        _ => false,
    }
}

/// The parameter `p` and the locals that hold only copies or reborrows of it.
fn aliases(body: &Body, p: Local) -> BTreeSet<Local> {
    let mut a = BTreeSet::from([p]);
    let mut sources: HashMap<Local, Vec<&Rvalue>> = HashMap::new();
    for st in body.blocks.iter().flat_map(|bb| &bb.statements) {
        if let StatementKind::Assign(dest, rv) = &st.kind
            && let Some(l) = dest.whole_local()
        {
            sources.entry(l).or_default().push(rv);
        }
    }
    let assigned_by_calls: BTreeSet<Local> = body
        .blocks
        .iter()
        .filter_map(|bb| match &bb.terminator.kind {
            TerminatorKind::Call { destination, .. } => destination.whole_local(),
            _ => None,
        })
        .collect();
    let params: BTreeSet<Local> = body.args().collect();
    let mut changed = true;
    while changed {
        changed = false;
        for (l, rvs) in &sources {
            let copies = !params.contains(l) && !assigned_by_calls.contains(l) && rvs.iter().all(|rv| alias_source(rv, &a));
            if copies && a.insert(*l) {
                changed = true;
            }
        }
    }
    a
}

/// What `body` does with its parameter `p` (a link to a growable array).
fn param_use(body: &Body, p: Local) -> ParamUse {
    let a = aliases(body, p);
    let mut u = ParamUse::default();
    let mentions = |q: &Place| q.global.is_none() && a.contains(&q.local);
    // a use that lets the link or the array go where the analysis does not follow it
    let escapes = |q: &Place, moved: bool| alias(q, &a) || (whole_target(q, &a) && moved);
    for bb in &body.blocks {
        for st in &bb.statements {
            match &st.kind {
                StatementKind::Assign(dest, rv) => {
                    let defines_alias = alias(dest, &a) && dest.local != p && alias_source(rv, &a);
                    let read = rv.operands().into_iter().filter_map(|o| o.place().map(|q| (q, matches!(o, Operand::Move(_)))));
                    let escaping = read.into_iter().any(|(q, moved)| escapes(q, moved))
                        || rv.place().is_some_and(|q| alias(q, &a))
                        || rv.linked_place().is_some_and(|q| whole_target(q, &a));
                    let overwritten = (mentions(dest) && dest.projection.is_empty()) || whole_target(dest, &a);
                    u.replaces |= !defines_alias && (escaping || overwritten);
                }
                StatementKind::Drop(q) | StatementKind::SetNone(q) => u.replaces |= whole_target(q, &a),
                StatementKind::DestroyGroup { places, .. } => u.replaces |= places.iter().any(|q| whole_target(q, &a)),
                _ => {}
            }
        }
        let TerminatorKind::Call { callee, args, destination, .. } = &bb.terminator.kind else { continue };
        u.replaces |= mentions(destination) && destination.is_whole_root();
        let arg_places = || args.iter().filter_map(|o| o.place().map(|q| (q, matches!(o, Operand::Move(_)))));
        match callee {
            Callee::Fn(g) => {
                for (j, o) in args.iter().enumerate() {
                    match o.place() {
                        Some(q) if alias(q, &a) => u.passes.push((*g, j)),
                        // the array passed by value
                        Some(q) => u.replaces |= whole_target(q, &a),
                        None => {}
                    }
                }
            }
            Callee::Intrinsic { kind, site } => {
                let in_place = matches!(
                    kind,
                    Intrinsic::Println
                        | Intrinsic::Print
                        | Intrinsic::Len
                        | Intrinsic::Push
                        | Intrinsic::Pop
                        | Intrinsic::Reserve
                        | Intrinsic::Unlinked
                        | Intrinsic::Owns
                        | Intrinsic::Unviewed
                );
                // an in-place operation may read the link and work on the array, but not keep the link (a link
                // pushed as an element) or take the array by value
                let kept = |k: usize, q: &Place| *kind == Intrinsic::Push && k > 0 && alias(q, &a);
                let touched = args.iter().enumerate().filter_map(|(k, o)| Some((k, o.place()?, matches!(o, Operand::Move(_)))));
                u.replaces |= touched
                    .filter(|(_, q, _)| mentions(q))
                    .any(|(k, q, moved)| !in_place || kept(k, q) || (moved && whole_target(q, &a)));
                if let (Intrinsic::Push | Intrinsic::Pop | Intrinsic::Reserve, Some(check)) = (kind, site)
                    && args.first().and_then(Operand::place).is_some_and(|q| whole_target(q, &a))
                {
                    let span = bb.terminator.origin.span;
                    u.pushes.push(Relocator { check: *check, op: *kind, owner: body.owner, span });
                }
            }
            Callee::Indirect(_) | Callee::Spawn(_) => u.replaces |= arg_places().any(|(q, _)| mentions(q)),
        }
    }
    u
}
