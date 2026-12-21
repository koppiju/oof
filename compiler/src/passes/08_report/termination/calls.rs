//! The call graph of the termination inference: what a function runs and waits for.
//!
//! Besides its calls by name, a function runs the destructors of the values it destroys and waits for the tasks it
//! starts (it, or the scope it runs in, joins them). When a thread ends, the destructors of the globals run: those of
//! the `@tls` globals at the end of every thread — of a task, which its starter waits for, and of `main` — and those
//! of the shared globals after `main` returns. They are callees of the task start and of `main`.

use std::collections::BTreeSet;

use crate::datastructures::ir::mir::{Body, Callee, TerminatorKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::passes::hbc::call_summaries::calls_and_destructions;
use crate::passes::hbc::sorted_defs;
use crate::passes::hbc::types::TypeRel;
use crate::utils::fx_hash::FxHashMap;

/// A callee of a function: where, which function, and whether it is called by name.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Call {
    pub span: Span,
    pub callee: DefId,
    /// a call by name (not a destructor run by a destruction or at a thread's end, nor a task)
    pub by_name: bool,
}

/// The call graph of the bodies of a program.
pub(crate) struct CallGraph {
    /// the functions with bodies, in definition order
    pub defs: Vec<DefId>,
    /// the position of each function in `defs`
    pub index: FxHashMap<DefId, usize>,
    /// the callees of each function of `defs`
    pub calls: Vec<Vec<Call>>,
    /// the callees with bodies of each function, by position
    pub succ: Vec<Vec<usize>>,
}

impl CallGraph {
    pub fn new(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> CallGraph {
        let defs = sorted_defs(bodies);
        let index: FxHashMap<DefId, usize> = defs.iter().enumerate().map(|(k, f)| (*f, k)).collect();
        let exits = ExitDestructors::new(rel);
        let calls: Vec<Vec<Call>> = defs.iter().map(|f| callees(rel, &bodies[f], &exits)).collect();
        let succ = calls.iter().map(|cs| cs.iter().filter_map(|c| index.get(&c.callee).copied()).collect()).collect();
        CallGraph { defs, index, calls, succ }
    }

    /// The callees of `f`.
    pub fn of(&self, f: DefId) -> &[Call] {
        self.index.get(&f).map_or(&[], |k| self.calls[*k].as_slice())
    }
}

/// The destructors of the globals, which run when a thread ends.
struct ExitDestructors {
    /// those of the `@tls` globals, at the end of every thread
    tls: BTreeSet<DefId>,
    /// those of the shared globals, after `main` returns
    shared: BTreeSet<DefId>,
    main: Option<DefId>,
}

impl ExitDestructors {
    fn new(rel: &TypeRel) -> ExitDestructors {
        let typed = rel.tcx.typed;
        let (mut tls, mut shared) = (BTreeSet::new(), BTreeSet::new());
        for g in typed.statics.keys() {
            let destructors = rel.destructors(rel.tcx.static_ty(*g));
            if typed.tls_statics.contains(g) { tls.extend(destructors) } else { shared.extend(destructors) }
        }
        ExitDestructors { tls, shared, main: typed.main }
    }
}

/// The callees of `body`: its calls by name, the destructors of its destructions, the tasks it starts with the
/// destructors of the `@tls` globals that run when they end, and for `main` the destructors of all globals.
fn callees(rel: &TypeRel, body: &Body, exits: &ExitDestructors) -> Vec<Call> {
    let mut out: Vec<Call> = calls_and_destructions(rel, body)
        .into_iter()
        .map(|(span, callee, destructor)| Call { span, callee, by_name: !destructor })
        .collect();
    let at_exit = |span: Span, destructors: &BTreeSet<DefId>| {
        destructors.iter().map(move |d| Call { span, callee: *d, by_name: false }).collect::<Vec<_>>()
    };
    for bb in &body.blocks {
        if let TerminatorKind::Call { callee: Callee::Spawn(s), .. } = &bb.terminator.kind {
            let span = bb.terminator.origin.span;
            out.push(Call { span, callee: s.func, by_name: false });
            out.extend(at_exit(span, &exits.tls));
        }
    }
    if exits.main == Some(body.owner) {
        out.extend(at_exit(body.span, &exits.tls));
        out.extend(at_exit(body.span, &exits.shared));
    }
    out
}
