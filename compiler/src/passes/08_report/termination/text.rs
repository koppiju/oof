//! The text of `--report=termination`: every site with its explanation, the functions that are not proven only
//! because of a function they call, and the counts.

use std::collections::BTreeMap;

use super::declared::Group;
use super::{Assumptions, Inferred, Strictness};
use crate::datastructures::ir::mir::Body;
use crate::datastructures::span::Span;
use crate::datastructures::stack::StackPlan;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::Typed;
use crate::passes::hbc::call_summaries::Cause;
use crate::passes::hbc::sorted_defs;
use crate::passes::resolver::Program;
use crate::utils::fx_hash::FxHashMap;
use crate::utils::items::{def_module, short_location};

/// The report as text: with `listing`, one entry per site of the whole program (the library included) and one line
/// per function that is not proven because of a call; then the counts.
pub fn text(
    program: &Program,
    typed: &Typed,
    code: (&FxHashMap<DefId, Body>, &StackPlan),
    assumptions: Assumptions,
    listing: bool,
) -> String {
    Inferred::with(program, typed, code, assumptions, |inferred| {
        let listing = if listing { inferred.listing() } else { String::new() };
        listing + &inferred.counts()
    })
}

impl Inferred<'_> {
    /// `file:line:col` of `span` in the module of `f`.
    pub(super) fn place(&self, f: DefId, span: Span) -> String {
        let (file, line, col) = short_location(self.program, def_module(self.program, f), span.lo);
        format!("{file}:{line}:{col}")
    }

    /// One entry per site, and one line per function that only calls a function that is not proven.
    fn listing(&self) -> String {
        let mut out = String::new();
        for (f, sites) in &self.result.sites {
            let name = self.name(*f);
            for s in sites {
                let callee = s.callee.map(|g| self.name(g));
                let (what, why, hint) = super::wording::of(s.kind, callee.as_deref());
                let place = self.place(*f, s.span);
                out += &format!("{place}: in `{name}`: {what}\n  Why: {why}.\n  How to prove it: {hint}.\n");
            }
        }
        for f in sorted_defs(self.bodies) {
            if let Some(Cause::Calls(span, g)) = self.result.unproven.get(&f).and_then(|why| why.get(&())) {
                let (name, callee) = (self.name(f), self.name(*g));
                let which = if self.endless(*g) { "never returns" } else { "is not proven to halt" };
                out += &format!("{}: in `{name}`: calls `{callee}`, which {which}\n", self.place(f, *span));
            }
        }
        out
    }

    /// The counts: the functions by group and by what is known of them, the loops and recursions by proof, the
    /// sites by kind.
    fn counts(&self) -> String {
        let mut groups: BTreeMap<Group, [usize; 6]> = BTreeMap::new();
        for f in sorted_defs(self.bodies) {
            let row = groups.entry(Group::of(self.program, f)).or_default();
            row[0] += 1;
            let column = match () {
                _ if self.declared.diverges(f).is_some() => 4,
                _ if self.result.proven(f) => 1,
                _ if self.declared.never(f) => 3,
                _ => 2,
            };
            row[column] += 1;
            row[5] += usize::from(column == 2 && self.result.proven_at(f, Strictness::GivenInput));
        }
        let total: usize = groups.values().map(|row| row[0]).sum();
        let proven: usize = groups.values().map(|row| row[1]).sum();
        let assumed = " (foreign functions are taken to return unless declared `@diverges`)";
        let mut out = format!("termination: {proven} of {total} functions proven to halt{assumed}\n");
        for (group, [n, proven, open, endless, diverging, given_input]) in &groups {
            let input = match given_input {
                0 => String::new(),
                k => format!(" ({k} of them halt once their inputs arrive)"),
            };
            out += &format!(
                "  {}: {proven} of {n} proven, {open} not proven{input}, {endless} of type `never`, {diverging} \
                 declared `@diverges`\n",
                group.name()
            );
        }
        let s = &self.result.stats;
        let proven_loops: usize = s.loops_proven.values().sum();
        let by: Vec<String> = s.loops_proven.iter().map(|(m, n)| format!("{n} {m}")).collect();
        let by = if by.is_empty() { String::new() } else { format!(" ({})", by.join(", ")) };
        out += &format!("  loops: {proven_loops} of {} proven{by}\n", s.loops);
        let proven_recursions = s.recursions_bounded
            + s.recursions_measured
            + s.recursions_decreasing
            + s.recursions_structural
            + s.recursions_declared;
        let declared = match s.recursions_declared {
            0 => String::new(),
            k => format!(", {k} by a declared measure"),
        };
        out += &format!(
            "  recursions: {proven_recursions} of {} proven ({} by a bounded measure, {} by a cursor measure, {} by a \
             decreasing parameter, {} by descent along owners{declared}); {} of them through several functions\n",
            s.recursions,
            s.recursions_bounded,
            s.recursions_measured,
            s.recursions_decreasing,
            s.recursions_structural,
            s.mutual,
        );
        for (kind, n) in &s.sites {
            out += &format!("  not proven: {n} x {kind}\n");
        }
        out
    }
}
