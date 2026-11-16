//! Removal of erased runtime operations from MIR bodies.

use std::collections::HashSet;

use crate::datastructures::ir::mir::{Body, InstrId, StatementKind, TerminatorKind};

/// Removes the runtime operations with the given ids: `Rt` statements are deleted, lifetime checks of destruction
/// groups and the sites of calls (relocation checks of `push`, operations of context starts) are detached (the group
/// / the call itself stays).
pub(crate) fn remove(body: &mut Body, ids: &HashSet<InstrId>) {
    if ids.is_empty() {
        return;
    }
    for bb in &mut body.blocks {
        bb.statements.retain(|st| !matches!(&st.kind, StatementKind::Rt(op) if ids.contains(&op.id)));
        for st in &mut bb.statements {
            if let StatementKind::DestroyGroup { check, .. } = &mut st.kind
                && check.is_some_and(|id| ids.contains(&id))
            {
                *check = None;
            }
        }
        if let TerminatorKind::Call { callee, .. } = &mut bb.terminator.kind {
            for site in callee.sites_mut() {
                if site.is_some_and(|id| ids.contains(&id)) {
                    *site = None;
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::datastructures::ir::mir::*;
    use crate::datastructures::span::Span;
    use crate::datastructures::types::def::DefId;
    use crate::datastructures::types::ty::TyId;

    #[test]
    fn removes_statements_and_detaches_checks() {
        let origin = Origin { span: Span::default(), node: crate::datastructures::ir::ast::NodeId(0) };
        let id = |kind, ordinal| InstrId { item: DefId(0), kind, ordinal };
        let st = |kind| Statement { kind, origin };
        let mut body = Body {
            owner: DefId(0),
            locals: vec![LocalDecl { ty: TyId(0), mutable: true, smu: false, name: None, span: Span::default() }],
            arg_count: 0,
            blocks: vec![BasicBlock {
                statements: vec![
                    st(StatementKind::Rt(RtOp {
                        id: id(RtKind::LinkCount, 0),
                        kind: RtOpKind::Retain { link: Place::local(Local(0)) },
                    })),
                    st(StatementKind::Rt(RtOp {
                        id: id(RtKind::LinkCount, 1),
                        kind: RtOpKind::Retain { link: Place::local(Local(0)) },
                    })),
                    st(StatementKind::DestroyGroup {
                        places: vec![Place::local(Local(0))],
                        partial: vec![],
                        check: Some(id(RtKind::LifetimeCheck, 0)),
                    }),
                ],
                terminator: Terminator { kind: TerminatorKind::Return, origin },
            }],
            span: Span::default(),
            uncounted_roots: Default::default(),
            uncounted_links: Default::default(),
        };
        let ids: HashSet<InstrId> = [id(RtKind::LinkCount, 0), id(RtKind::LifetimeCheck, 0)].into();
        remove(&mut body, &ids);
        let stmts = &body.blocks[0].statements;
        assert_eq!(stmts.len(), 2);
        assert!(matches!(&stmts[0].kind, StatementKind::Rt(op) if op.id.ordinal == 1));
        assert!(matches!(&stmts[1].kind, StatementKind::DestroyGroup { check: None, .. }));
    }
}
