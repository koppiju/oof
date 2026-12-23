//! Everything that can go wrong in the call tree of the checked function, as a list of entries in groups
//! (D-2026-12-21k): what may panic, what is assumed, what is trusted, what may not halt, what waits for input and what
//! waits for other threads. Every entry is at a place in a function of the tree; the output adds the chain of calls
//! that reaches it ([`super::tree::CallTree::path`]).
//!
//! The entries come from what the compiler already knows after its normal run: the sites of the capabilities
//! ([`sites`]: the checks that remain, allocations, locks, foreign calls), the conditions ([`contracts`]: the
//! preconditions of callees, postconditions, loop invariants), what the proofs rely on ([`trusted`]: `unsafe` code
//! and the proofs by the solver), the termination inference ([`halting`]), and what the callees outside of the tree
//! may do ([`callees`]).

mod callees;
mod contracts;
mod halting;
mod sites;
mod trusted;

use serde::Serialize;

use super::search::Verdict;
use super::tree::CallTree;
use crate::datastructures::capabilities::Capability;
use crate::datastructures::ir::mir::Body;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::Typed;
use crate::passes::hbc::HbcOutput;
use crate::passes::hbc::call_summaries::{self, Summary};
use crate::passes::hbc::types::TypeRel;
use crate::passes::report::capabilities::sites::{At, Sites};
use crate::passes::report::termination::{self, Termination};
use crate::passes::resolver::Program;
use crate::utils::fx_hash::FxHashMap;

/// A group of entries: what goes wrong in the same way.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Group {
    /// checks that panic when they fail, allocations (which panic when memory is exhausted), the stack
    Panics,
    /// `assume` statements, postconditions and loop invariants
    Assumptions,
    /// what the compiler takes on trust: `unsafe` code, foreign functions, calls through pointers, proofs by the
    /// solver
    Trusted,
    /// loops and recursions not proven to end
    Halting,
    /// waits for input
    Input,
    /// locks, joins and task starts: waits for other threads
    Waits,
}

impl Group {
    pub const ALL: [Group; 6] =
        [Group::Panics, Group::Assumptions, Group::Trusted, Group::Halting, Group::Input, Group::Waits];

    /// The heading of the group in the text output.
    pub fn title(self) -> &'static str {
        match self {
            Group::Panics => "may panic",
            Group::Assumptions => "is assumed",
            Group::Trusted => "is trusted",
            Group::Halting => "may not halt",
            Group::Input => "waits for input",
            Group::Waits => "waits for other threads",
        }
    }
}

/// One thing that can go wrong.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Entry {
    pub group: Group,
    /// what kind of thing it is, in a word or two: `overflow`, `bounds`, `memory check`, `assume`, `unsafe`
    pub kind: &'static str,
    /// the function of the call tree it is in
    pub function: DefId,
    pub span: Span,
    /// what happens, as a phrase: "an integer overflow is not excluded"
    pub what: String,
    /// why the compiler does not exclude it, if it knows more than `what` says
    pub why: Option<String>,
    /// how to remove it or make it safe
    pub hint: Option<String>,
    /// for an entry that may panic: the statement or terminator of the function's body that panics, by which the
    /// runs of the search find it
    pub(crate) at: Option<At>,
    /// whether it fails, for which input, or cannot ([`super::search`]); `None` for an entry that does not panic
    pub verdict: Option<Verdict>,
    /// for an entry that cannot fail but whose check remains: what to write so that the normal build proves it
    pub suggestion: Option<String>,
}

impl Entry {
    pub(super) fn new(group: Group, kind: &'static str, f: DefId, span: Span, what: impl Into<String>) -> Entry {
        let what = what.into();
        Entry { group, kind, function: f, span, what, why: None, hint: None, at: None, verdict: None, suggestion: None }
    }

    fn with_hint(self, hint: impl Into<String>) -> Entry {
        Entry { hint: Some(hint.into()), ..self }
    }
}

/// What the listing reads: the program after the normal run of the compiler and the analyses it derives from it.
pub(crate) struct Context<'a> {
    pub program: &'a Program,
    pub typed: &'a Typed,
    /// the bodies after hybrid borrow checking (what it proved is erased)
    pub bodies: &'a FxHashMap<DefId, Body>,
    pub hbc: &'a HbcOutput,
    pub sites: &'a Sites<'a>,
    termination: Termination,
    /// the functions that may panic or wait, themselves or through a call
    may_panic: Summary<()>,
    may_wait: Summary<()>,
}

impl<'a> Context<'a> {
    pub fn new(
        program: &'a Program,
        typed: &'a Typed,
        (bodies, hbc): (&'a FxHashMap<DefId, Body>, &'a HbcOutput),
        rel: &'a TypeRel<'a>,
        sites: &'a Sites<'a>,
        assumptions: termination::Assumptions,
    ) -> Context<'a> {
        let termination = termination::analyse(program, rel, bodies, &hbc.stack, assumptions);
        let summary = |cap: Capability| {
            let own = |b: &Body| sites.of(b).into_iter().filter(|s| s.cap == cap).map(|s| ((), s.span)).collect();
            let declares = |g: DefId| typed.fns.get(&g).is_some_and(|s| s.caps.caps.contains(cap));
            call_summaries::summarize(rel, bodies, &own, &declares)
        };
        let (may_panic, may_wait) = (summary(Capability::NoPanic), summary(Capability::NoWait));
        Context { program, typed, bodies, hbc, sites, termination, may_panic, may_wait }
    }
}

/// The entries of the call tree `tree`, by function in the order of the tree, each function's in source order.
pub(crate) fn entries(cx: &Context, tree: &CallTree) -> Vec<Entry> {
    let unsafe_contexts = trusted::unsafe_contexts(cx);
    let mut out = Vec::new();
    for &f in &tree.functions {
        let mut own = sites::of_function(cx, f);
        own.extend(contracts::of_function(cx, tree, f));
        own.extend(trusted::of_function(cx, f, &unsafe_contexts));
        own.extend(halting::of_function(cx, tree, f));
        own.extend(callees::of_function(cx, tree, f));
        own.sort_by_key(|e| (e.span.lo, e.group));
        out.extend(own);
    }
    out
}
