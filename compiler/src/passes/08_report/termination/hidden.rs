//! Calls whose target the call graph does not show: a call through a function pointer of a `@halts` type, and the
//! wait for a task that another function started.
//!
//! - A pointer of a `@halts` type holds a function that is checked where it is declared, so the call is no site by
//!   itself. But it closes a cycle that no rule sees if the function behind it calls back into the caller. The
//!   targets are the functions whose address the program takes; a pointer call is a [`Kind::PointerCycle`] site
//!   if one of them reaches the function of the call by calls by name. (A cycle through several pointer calls
//!   ends with such a path too: its last pointer call enters a function whose address is taken.) The verdict does
//!   not depend on which pointer calls the devirtualization resolved.
//! - Foreign code may call back what it is handed. Where a function value goes is not tracked: if the program's
//!   own code (or a dependency's; the library hands no function to foreign code) converts anything to a raw pointer
//!   or passes a function or a raw pointer to a foreign function, every function whose address is taken anywhere
//!   may be called from inside any call of a foreign function. Such a call is then a [`Kind::ForeignCallback`] site
//!   if a function whose address is taken reaches the caller by calls by name. Programs without such code (they
//!   need `unsafe`) lose nothing.
//! - A task counts for the function that starts it ([`super::callees`]). Whoever joins a future that comes from
//!   its own calls waits for a task of its own call tree. A future that comes in from outside (a parameter, a
//!   global) belongs to no callee: joining it is a [`Kind::ForeignJoin`] site.
//!
//! [`Kind::PointerCycle`]: super::Kind::PointerCycle
//! [`Kind::ForeignJoin`]: super::Kind::ForeignJoin
//! [`Kind::ForeignCallback`]: super::Kind::ForeignCallback

use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{Body, Callee, Const, Operand, Rvalue, StatementKind, TerminatorKind};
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

/// The functions that a function whose address may escape to foreign code reaches by calls by name (see the
/// module); `own` says whether a function belongs to the program or a dependency (not to the library).
pub(super) fn reached_from_foreign_code(
    rel: &TypeRel,
    defs: &[DefId],
    bodies: &FxHashMap<DefId, Body>,
    succ: &[Vec<usize>],
    own: impl Fn(DefId) -> bool,
) -> FxHashSet<DefId> {
    if !defs.iter().any(|f| own(*f) && hands_to_foreign_code(rel, &bodies[f])) {
        return FxHashSet::default();
    }
    reached_from_pointers(defs, bodies, succ)
}

/// Whether a call of `g` is a call of a foreign function.
pub(super) fn is_foreign(rel: &TypeRel, g: DefId) -> bool {
    rel.tcx.typed.fns.get(&g).is_some_and(|s| s.is_extern)
}

/// Whether the body may hand something to foreign code that leads to a function: it passes a function or a raw
/// pointer to a foreign function, or it converts something to a raw pointer (which may be passed on).
fn hands_to_foreign_code(rel: &TypeRel, body: &Body) -> bool {
    let raw = |t| matches!(rel.kind(t), TyKind::Raw { .. });
    let pointer = |op: &Operand| match op {
        Operand::Const(Const::Fn(_)) => true,
        _ => op.place().and_then(|p| rel.place_ty(&body.locals, p)).is_some_and(|t| raw(t) || matches!(rel.kind(t), TyKind::Fn(_))),
    };
    body.blocks.iter().any(|bb| {
        let converts = bb.statements.iter().any(|st| match &st.kind {
            StatementKind::Assign(_, Rvalue::RawAddr { .. }) => true,
            StatementKind::Assign(_, Rvalue::Cast(_, t)) => raw(*t),
            _ => false,
        });
        let passes = matches!(&bb.terminator.kind,
            TerminatorKind::Call { callee: Callee::Fn(g), args, .. } if is_foreign(rel, *g) && args.iter().any(pointer));
        converts || passes
    })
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
