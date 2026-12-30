//! The error for a link to the variable of a guard that may be kept after the guard.
//!
//! While a guard runs, a variable of a move type names the matched part in place (`mir_build::lower::guards`), so `&i`
//! leads into the optional or the enum. The guard's view keeps the variant only as long as the guard runs.

use std::collections::BTreeSet;

use super::local_name;
use crate::datastructures::ir::mir::{Body, Callee, Const, Local, Operand, TerminatorKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::hbc::types::TypeRel;
use crate::passes::mir_build::is_lifted;
use crate::utils::diag::Diag;

/// The error for a link to the variable `source`, a part of a value of one of the types `enums`, that is kept in the
/// block `block`. `links`: the expressions in the guard that link to the variable; `why`: how the link is kept.
pub(super) fn kept_link_error(
    rel: &TypeRel,
    module: ModuleId,
    (body, block): (&Body, usize),
    (source, enums, links): (Local, &BTreeSet<TyId>, &[Span]),
    why: &str,
) -> Diag {
    let name = local_name(body, source);
    let end = &body.blocks[block].terminator;
    let around = end.origin.span;
    let link = links.iter().find(|s| around.lo <= s.lo && s.hi <= around.hi).unwrap_or(&links[0]);
    let whole = match enums.iter().all(|e| matches!(rel.kind(*e), TyKind::Optional(_))) {
        true => "optional",
        false => "enum",
    };
    let owner = match rel.kind(body.local(source).ty) {
        TyKind::Link { target, .. } if matches!(rel.kind(*target), TyKind::Owner { .. }) => Some(*target),
        _ => None,
    };
    let part = if owner.is_some() { "owner" } else { "content" };
    let end_of_part = match whole {
        "optional" => "The optional can be emptied after the guard",
        _ => "The enum can get another variant after the guard",
    };
    let written = link.hi - link.lo == name.len() + 1;
    let object = match (&end.kind, owner) {
        (TerminatorKind::Call { callee: Callee::Fn(f), args, .. }, Some(owner)) if written => {
            takes_object(rel, *f, args, owner)
        }
        _ => false,
    };
    let hint = match object {
        true => format!("write `&*{name}`: this links to the object itself, which does not lie in the {whole}"),
        false => format!("link to `{name}` in the body of the arm: there `{name}` is a variable of its own"),
    };
    Diag::error(module, *link, format!("the link to `{name}` may be kept after the guard: {why}"))
        .note(format!(
            "in a guard, `{name}` is still the {part} inside of the {whole}: the arm takes it out only after the \
             guard. {end_of_part}, and a link that was kept would then lead to a value that is gone."
        ))
        .hint(hint)
}

/// Whether the call `f(args)` with a link to an owner of the type `owner` also accepts a link to the owned object: the
/// function is generic and says nothing else about the type of the link's target. (A trait that an owner implements is
/// implemented by the object, too.)
fn takes_object(rel: &TypeRel, f: DefId, args: &[Operand], owner: TyId) -> bool {
    let typed = rel.tcx.typed;
    let Some(generic) = typed.generic_of.get(&f).and_then(|g| typed.generic_fns.get(g)) else { return false };
    let links_to = |link: TyId| match rel.kind(link) {
        TyKind::Link { target, mutable: false } => Some(*target),
        _ => None,
    };
    let here = typed.fns[&f].params.iter().map(|p| links_to(p.ty) == Some(owner));
    let here: Vec<usize> = here.enumerate().filter(|(_, is)| *is).map(|(k, _)| k).collect();
    let &[k] = here.as_slice() else { return false };
    let Some(TyKind::Param { index, .. }) = links_to(generic.params[k].ty).map(|t| rel.kind(t)) else { return false };
    let names = |ty: TyId| {
        let mut found = false;
        typed.types.visit_ty(ty, &mut |t| found |= matches!(t, TyKind::Param { index: i, .. } if i == index));
        found
    };
    // (the parameters of a lambda take the types that the call gives them)
    let lambda = |k: usize| match &args[k] {
        Operand::Const(Const::Fn(f)) => is_lifted(rel.tcx.program, *f),
        _ => false,
    };
    !names(generic.ret)
        && generic.params.iter().enumerate().all(|(i, p)| {
            i == k || !names(p.ty) || (matches!(rel.kind(p.ty), TyKind::Fn(_)) && lambda(i))
        })
}
