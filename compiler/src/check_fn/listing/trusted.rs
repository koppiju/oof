//! The entries of what a body takes on trust besides its foreign calls and calls through pointers
//! ([`super::sites`]): its `unsafe` contexts, where memory safety is the programmer's promise, and the proofs that
//! only the solver gave (D216), which trust z3 and the translation of their queries.

use super::{Context, Entry, Group};
use crate::datastructures::instrumentation::SolverProofKind;
use crate::datastructures::types::def::DefId;
use crate::passes::report::{SourceEntry, unsafe_contexts as all_unsafe_contexts};

/// The `unsafe` contexts of the program (the outermost ones).
pub(super) fn unsafe_contexts(cx: &Context) -> Vec<SourceEntry> {
    all_unsafe_contexts(cx.program, cx.typed)
}

/// The entries of `f`: its `unsafe` contexts (of `contexts`) and its proofs by the solver.
pub(super) fn of_function(cx: &Context, f: DefId, contexts: &[SourceEntry]) -> Vec<Entry> {
    let mut out = Vec::new();
    for c in contexts.iter().filter(|c| c.item == f) {
        let what = format!("{}: memory safety is the programmer's promise here, not checked", c.operation);
        let hint = "keep the unsafe part small and state what it relies on in a comment next to it";
        out.push(Entry::new(Group::Trusted, "unsafe", f, c.span, what).with_hint(hint));
    }
    for p in cx.hbc.solver_proofs.iter().filter(|p| p.item == f) {
        let what =
            format!("{} is proven only by the solver: the proof trusts z3 and the translation of the query", p.subject);
        let hint = match p.kind {
            SolverProofKind::Condition => {
                "a precondition, `ensure` or invariant that states the relation lets the compiler prove it alone"
            }
            SolverProofKind::Check => {
                "a precondition or `ensure` that bounds the operands lets the compiler prove it alone"
            }
        };
        out.push(Entry::new(Group::Trusted, "solver proof", f, p.span, what).with_hint(hint));
    }
    out
}
