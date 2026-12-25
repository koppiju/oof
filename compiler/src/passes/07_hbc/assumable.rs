//! The `assume` that would replace a remaining check (D104): for the hints and the fixes of the errors of strict mode
//! (`passes::report::static_mode`) and the editor's code actions.
//!
//! A check whose kind has a memory predicate can be stated by the program: `unlinked(p)` for the lifetime check of
//! destroying or moving `p` and for the relocation check of the growable array `p`, `unviewed(p)` for an access
//! check of `p`, `unlocked` for a deadlock check. The predicate is known where the checked places have names in the
//! source (no temporaries, except one holding the value moved out of a variable, which is named by the variable). It
//! can be inserted as a statement of its own right before the operation where the operation starts a source line and
//! is not the end of a scope.

use std::collections::HashMap;

use super::lifetime::moved_from_variable;
use super::types::TypeRel;
use crate::datastructures::instrumentation::{AssumePlace, Assumable};
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Body, Callee, InstrId, Lent, Operand, Place, RtOpKind, Statement, StatementKind, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::utils::fx_hash::FxHashMap;

/// The assumable predicate of every remaining check of `bodies` that has one.
pub(crate) fn predicates(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> HashMap<InstrId, Assumable> {
    let mut out = HashMap::new();
    for body in bodies.values() {
        for bb in &body.blocks {
            out.extend(bb.statements.iter().filter_map(|st| statement_predicate(rel, body, st)));
            if let TerminatorKind::Call {
                callee: Callee::Intrinsic { kind: Intrinsic::Push | Intrinsic::Pop | Intrinsic::Reserve, site: Some(id) },
                args,
                ..
            } = &bb.terminator.kind
                && let Some(n) = args.first().and_then(Operand::place).and_then(|p| name(rel, body, p))
            {
                let place = AssumePlace::Before(bb.terminator.origin.span);
                out.insert(*id, Assumable { condition: format!("unlinked({n})"), place });
            }
        }
    }
    out
}

/// The assumable predicate of the check `id` of `body`, if it is a statement and has one.
pub(crate) fn of_check(rel: &TypeRel, body: &Body, id: InstrId) -> Option<Assumable> {
    let statements = body.blocks.iter().flat_map(|bb| &bb.statements);
    statements.filter_map(|st| statement_predicate(rel, body, st)).find(|(i, _)| *i == id).map(|(_, a)| a)
}

/// The check of the statement `st` with its assumable predicate, if it has one.
fn statement_predicate(rel: &TypeRel, body: &Body, st: &Statement) -> Option<(InstrId, Assumable)> {
    let (id, condition, scope_end) = match &st.kind {
        StatementKind::DestroyGroup { places, check: Some(id), .. } => {
            let names: Option<Vec<String>> = places.iter().map(|p| name(rel, body, p)).collect();
            let condition =
                names.map(|ns| ns.iter().map(|n| format!("unlinked({n})")).collect::<Vec<_>>().join(" && "));
            // the group of a scope end has the span of the block that declares its places
            let scope_end = places.iter().any(|p| st.origin.span.contains(body.local(p.local).span));
            (*id, condition, scope_end)
        }
        StatementKind::Rt(op) if op.test.is_none() => {
            let condition = match &op.kind {
                RtOpKind::CheckBufferUnlinked { buffer } => name(rel, body, buffer).map(|n| format!("unlinked({n})")),
                // a lent access is made while its lender's view is held: `unviewed` would be false there
                RtOpKind::CheckAccess { place, lent: Lent::No, beside, .. } if beside.is_empty() => {
                    name(rel, body, place).map(|n| format!("unviewed({n})"))
                }
                RtOpKind::CheckNoLocksHeld | RtOpKind::CheckLockOrder { .. } => Some("unlocked".to_string()),
                _ => None,
            };
            (op.id, condition, false)
        }
        _ => return None,
    };
    let place = if scope_end { AssumePlace::ScopeEnd } else { AssumePlace::Before(st.origin.span) };
    Some((id, Assumable { condition: condition?, place }))
}

/// The source form of the place `p` of `body`, if it has one; a temporary holding the value moved out of a variable
/// (the old value of an overwritten variable, `discard x`) is named by that variable.
fn name(rel: &TypeRel, body: &Body, p: &Place) -> Option<String> {
    let p = match p.whole_local().and_then(|l| moved_from_variable(body, l)) {
        Some(x) => Place::local(x),
        None => p.clone(),
    };
    source_place(&rel.tcx.place_desc(&body.locals, &p))
}

/// The description of a place if it is a place written in the source: a variable with fields (`a.next.v`), possibly
/// dereferenced (`*a`).
fn source_place(desc: &str) -> Option<String> {
    let path = desc.trim_start_matches('*');
    let ident = |s: &str| {
        s.chars().next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
            && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
    };
    path.split('.').all(ident).then(|| desc.to_string())
}
