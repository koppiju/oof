//! What the language server shows of the termination inference: the advice (as notes in the editor) and, on hover
//! over a function and in its inlay hint, what is proven of it, with the first reason where it is not proven to halt
//! (or only once its inputs arrive: the wait for input it makes, or the call that leads to one).

use std::collections::BTreeMap;

use super::{Inferred, Kind, Site, Strictness};
use crate::datastructures::capabilities::Halting;
use crate::datastructures::ir::mir::Body;
use crate::datastructures::span::Span;
use crate::datastructures::stack::StackPlan;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::sigs::Typed;
use crate::passes::hbc::call_summaries::Cause;
use crate::passes::report::capabilities::inferred::reason;
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;
use crate::utils::fx_hash::FxHashMap;
use crate::utils::items::def_module;

/// The termination inference as the editor shows it.
pub struct EditorView {
    /// the advice on the functions of the program ([`super::advice`])
    pub advice: Vec<Diag>,
    /// the waits for locks among the advice
    pub lock_waits: Vec<LockWait>,
    /// what is proven of each function that is not proven to halt (the others halt)
    pub halting: FxHashMap<DefId, Halting>,
    /// the number of loops of each function that has some
    pub loops: BTreeMap<DefId, usize>,
}

/// Advice on a wait for a lock.
#[derive(Debug, Clone, Copy)]
pub struct LockWait {
    /// where the function waits
    pub site: (ModuleId, Span),
    /// the function that may hold the lock and is not proven to halt
    pub holder: DefId,
}

/// Runs the inference once for the editor.
pub fn editor(
    program: &Program,
    typed: &Typed,
    code: (&FxHashMap<DefId, Body>, &StackPlan),
    assumptions: super::Assumptions,
) -> EditorView {
    Inferred::with(program, typed, code, assumptions, |inferred| EditorView {
        advice: inferred.advice(),
        lock_waits: inferred.lock_waits(),
        halting: inferred.halting(),
        loops: inferred.result.loops.clone(),
    })
}

impl Inferred<'_> {
    /// Every wait for a lock that is not proven to end.
    fn lock_waits(&self) -> Vec<LockWait> {
        let of = |(f, sites): (&DefId, &Vec<Site>)| {
            let module = def_module(self.program, *f);
            let waits = sites.iter().filter(|s| s.kind == Kind::LockWait);
            waits.filter_map(|s| Some(LockWait { site: (module, s.span), holder: s.callee? })).collect::<Vec<_>>()
        };
        self.result.sites.iter().flat_map(of).collect()
    }

    /// What is proven of each function that is not proven to halt: that it halts once its inputs arrive, with why
    /// it waits for input (its own call of a function declared `@halts(input)`, or the first call of a function
    /// that waits for input), or nothing, with the first site or call that keeps it from being proven.
    fn halting(&self) -> FxHashMap<DefId, Halting> {
        let given_input = |f: DefId| self.result.proven_at(f, Strictness::GivenInput);
        let halting = |(f, why): (&DefId, &BTreeMap<(), Cause>)| {
            let cause = *why.get(&())?;
            Some(match given_input(*f) {
                true => (*f, Halting::GivenInput(self.reason(*f, cause, "waits for input"))),
                false => (*f, Halting::Unproven(self.reason(*f, cause, "is not proven to halt"))),
            })
        };
        self.result.unproven.iter().filter_map(halting).collect()
    }

    /// The reason `cause` of `f`, in one line: the site (what it is, or that it calls a function declared
    /// `@halts(input)`), or the call of a function that `which`.
    fn reason(&self, f: DefId, cause: Cause, which: &str) -> String {
        let here = |span: Span| match self.result.own(f).iter().find(|s| s.span == span) {
            Some(site) if site.kind == Kind::InputWait => "a call of a function declared `@halts(input)`".into(),
            Some(site) if site.kind == Kind::InputLoop => "a loop that ends by what it reads".into(),
            Some(site) => self.words(site).0,
            None => "this is not proven to end".into(),
        };
        reason(self.program, f, cause, &here, which)
    }
}
