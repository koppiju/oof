//! The `assume` that would replace a remaining check (D104): for the hints and the fixes of the errors of strict mode
//! (`passes::report::static_mode`) and the editor's code actions.
//!
//! A check whose kind has a memory predicate can be stated by the program: `unlinked(p)` for the lifetime check of
//! destroying or moving `p` and for the relocation check of the growable array `p`, `unviewed(p)` for an access
//! check of `p`, `unlocked` for a deadlock check. The predicate is known where the checked places have names in the
//! source (no temporaries). It can be inserted as a statement of its own right before the operation where the
//! operation starts a source line and is not the end of a scope.

use std::collections::HashMap;

use super::types::TypeRel;
use crate::datastructures::instrumentation::Assumable;
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{Body, Callee, InstrId, Operand, Place, RtOpKind, StatementKind, TerminatorKind};
use crate::datastructures::types::def::DefId;

/// The assumable predicate of every remaining check of `bodies` that has one.
pub(crate) fn predicates(rel: &TypeRel, bodies: &HashMap<DefId, Body>) -> HashMap<InstrId, Assumable> {
    let mut out = HashMap::new();
    for body in bodies.values() {
        let name = |p: &Place| source_place(&rel.tcx.place_desc(&body.locals, p));
        for bb in &body.blocks {
            for st in &bb.statements {
                let (id, condition, scope_end) = match &st.kind {
                    StatementKind::DestroyGroup { places, check: Some(id), .. } => {
                        let names: Option<Vec<String>> = places.iter().map(name).collect();
                        let condition = names.map(|ns| {
                            ns.iter().map(|n| format!("unlinked({n})")).collect::<Vec<_>>().join(" && ")
                        });
                        // the group of a scope end has the span of the block that declares its places
                        let scope_end = places.iter().any(|p| st.origin.span.contains(body.local(p.local).span));
                        (*id, condition, scope_end)
                    }
                    StatementKind::Rt(op) if op.test.is_none() => {
                        let condition = match &op.kind {
                            RtOpKind::CheckBufferUnlinked { buffer } => name(buffer).map(|n| format!("unlinked({n})")),
                            RtOpKind::CheckAccess { place, .. } => name(place).map(|n| format!("unviewed({n})")),
                            RtOpKind::CheckNoLocksHeld { .. } => Some("unlocked".to_string()),
                            _ => None,
                        };
                        (op.id, condition, false)
                    }
                    _ => continue,
                };
                if let Some(condition) = condition {
                    out.insert(id, Assumable { condition, before: (!scope_end).then_some(st.origin.span) });
                }
            }
            if let TerminatorKind::Call {
                callee: Callee::Intrinsic { kind: Intrinsic::Push | Intrinsic::Pop, site: Some(id) },
                args,
                ..
            } = &bb.terminator.kind
                && let Some(n) = args.first().and_then(Operand::place).and_then(name)
            {
                let before = Some(bb.terminator.origin.span);
                out.insert(*id, Assumable { condition: format!("unlinked({n})"), before });
            }
        }
    }
    out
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
