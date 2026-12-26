//! Calls whose target the call graph does not show: a call through a function pointer of a `@halts` type, and the
//! wait for a task that another function started.
//!
//! - A pointer of a `@halts` type holds a function that is checked where it is declared, so the call is no site by
//!   itself. But it closes a cycle that no rule sees if the function behind it calls back into the caller. The
//!   targets are the functions whose address the program takes; a pointer call is a [`Kind::PointerCycle`] site
//!   if one of them reaches the function of the call by calls by name. (A cycle through several pointer calls
//!   ends with such a path too: its last pointer call enters a function whose address is taken.) The verdict does
//!   not depend on which pointer calls the devirtualization resolved.
//! - A foreign function may call back the functions that foreign code was given ([`foreign_calls`]). Such a call is
//!   a [`Kind::ForeignCallback`] site if one of them reaches the caller by calls by name.
//! - A task counts for the function that starts it ([`super::callees`]). Whoever joins a future that comes from
//!   its own calls waits for a task of its own call tree. A future that comes in from outside (a parameter, a
//!   global) belongs to no callee: joining it is a [`Kind::ForeignJoin`] site.
//!
//! [`foreign_calls`]: crate::passes::hbc::foreign_calls
//! [`Kind::PointerCycle`]: super::Kind::PointerCycle
//! [`Kind::ForeignJoin`]: super::Kind::ForeignJoin
//! [`Kind::ForeignCallback`]: super::Kind::ForeignCallback

use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{Body, Callee, Const, Operand, StatementKind, TerminatorKind};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::hbc::shared_writes::used_globals;
use crate::passes::hbc::types::TypeRel;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};

/// The functions that a function whose address is taken reaches by calls by name (such a function itself
/// included): `defs` are the functions, `succ` the calls between them by index.
pub(super) fn reached_from_pointers(
    defs: &[DefId],
    bodies: &FxHashMap<DefId, Body>,
    succ: &[Vec<usize>],
) -> FxHashSet<DefId> {
    let taken: FxHashSet<DefId> = defs.iter().flat_map(|f| addresses_taken(&bodies[f])).collect();
    reached_from(defs, succ, &taken)
}

/// The functions that a function which foreign code may call back reaches by calls by name (such a function itself
/// included).
pub(super) fn reached_from_foreign_code(
    rel: &TypeRel,
    defs: &[DefId],
    bodies: &FxHashMap<DefId, Body>,
    succ: &[Vec<usize>],
) -> FxHashSet<DefId> {
    reached_from(defs, succ, &rel.called_back(bodies).into_iter().collect())
}

/// The functions that the functions `from` reach by calls by name (they included).
fn reached_from(defs: &[DefId], succ: &[Vec<usize>], from: &FxHashSet<DefId>) -> FxHashSet<DefId> {
    let mut reached = vec![false; defs.len()];
    let mut work: Vec<usize> = (0..defs.len()).filter(|k| from.contains(&defs[*k])).collect();
    while let Some(k) = work.pop() {
        if !std::mem::replace(&mut reached[k], true) {
            work.extend(succ[k].iter().copied());
        }
    }
    defs.iter().zip(reached).filter_map(|(f, r)| r.then_some(*f)).collect()
}

/// The functions that the body uses as values.
fn addresses_taken(body: &Body) -> Vec<DefId> {
    let mut out = Vec::new();
    let mut note = |op: &Operand| {
        if let Operand::Const(Const::Fn(f)) = op {
            out.push(*f);
        }
    };
    for bb in &body.blocks {
        for st in &bb.statements {
            if let StatementKind::Assign(_, rv) = &st.kind {
                rv.operands().into_iter().for_each(&mut note);
            }
        }
        if let TerminatorKind::Call { args, callee, .. } = &bb.terminator.kind {
            args.iter().for_each(&mut note);
            if let Callee::Indirect(op) = callee {
                note(op);
            }
        }
    }
    out
}

/// Whether the body may wait for a task that its own call tree did not start: it joins or cancels a future, and a
/// parameter or a global it uses may hold one.
pub(super) fn joins_foreign_future(rel: &TypeRel, body: &Body) -> bool {
    let mut seen = FxHashSet::default();
    let parameters = body.locals[1..=body.arg_count].iter().map(|d| d.ty);
    let globals = used_globals(body).into_iter().map(|g| rel.tcx.static_ty(g));
    let from_outside = parameters.chain(globals).collect::<Vec<_>>();
    from_outside.into_iter().any(|t| reaches_future(rel, t, &mut seen))
}

/// Whether the call waits for the end of a task.
pub(super) fn is_join(callee: &Callee) -> bool {
    matches!(callee, Callee::Intrinsic { kind: Intrinsic::Join | Intrinsic::Cancel, .. })
}

/// Whether a value of the type is or stores a future, or reaches one through the links, slices and owners it
/// holds; a raw pointer and a value of a type parameter may (`seen`: the types visited, which reach none).
fn reaches_future(rel: &TypeRel, ty: TyId, seen: &mut FxHashSet<TyId>) -> bool {
    if !seen.insert(ty) {
        return false;
    }
    let mut next = rel.tcx.children(ty, true);
    match rel.kind(ty) {
        TyKind::Future(_) | TyKind::Raw { .. } | TyKind::Param { .. } => return true,
        TyKind::Link { target, .. } | TyKind::Slice { elem: target, .. } => next.push(*target),
        _ => {}
    }
    next.into_iter().any(|t| reaches_future(rel, t, seen))
}
