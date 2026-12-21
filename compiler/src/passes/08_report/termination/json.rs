//! The JSON form of `--report=termination` (`--report=termination-json`), like the instrumentation report's
//! (`--report=json`): item paths, `file:line:col` locations, and snake-case names for what a value is (`kind`,
//! `status`, `declared`), so that two versions of a program can be compared and tools can read why a function is
//! not proven.

use std::collections::BTreeMap;

use serde::Serialize;

use super::declared::Group;
use super::{Inferred, Site, Strictness, wording};
use crate::datastructures::types::def::DefId;
use crate::passes::hbc::call_summaries::Cause;
use crate::passes::hbc::sorted_defs;

/// The termination report.
#[derive(Debug, Serialize)]
pub(super) struct TerminationReport {
    /// every function with a body, in definition order
    functions: Vec<FunctionEntry>,
    /// every place where a proof fails, of the whole program (the library included)
    sites: Vec<SiteEntry>,
    /// the functions that are not proven only because they call one that is not (the first such call)
    calls: Vec<CallEntry>,
    summary: TerminationSummary,
}

/// What is known of a function.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
enum Status {
    Proven,
    NotProven,
    /// not proven, and of type `never`: meant to run forever
    Never,
    /// declared `@diverges`
    Diverges,
}

/// What a function declares about halting.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
enum Declaration {
    Halts,
    HaltsInput,
    Diverges,
}

#[derive(Debug, Serialize)]
struct FunctionEntry {
    /// item path, e.g. `List::push_back`
    item: String,
    location: String,
    /// `program`, `dependencies` or `std`
    group: &'static str,
    status: Status,
    /// whether it is proven to halt once its inputs arrive (it may wait for input)
    halts_given_input: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    declared: Option<Declaration>,
    /// the `@halts` trait member it implements, which declares `@halts` for it
    #[serde(skip_serializing_if = "Option::is_none")]
    trait_member: Option<String>,
}

#[derive(Debug, Serialize)]
struct SiteEntry {
    /// the function the site is in
    item: String,
    location: String,
    /// e.g. `loop_no_counter`, `mutual_recursion`, `pointer_call`
    kind: &'static str,
    /// the function a call site calls
    #[serde(skip_serializing_if = "Option::is_none")]
    callee: Option<String>,
    /// what the site is, why it is not proven and how to prove it, as in the text report
    what: String,
    why: &'static str,
    how: &'static str,
    /// the other places that make it a site (the comparison that does not count, the write that may grow a
    /// structure)
    #[serde(skip_serializing_if = "Vec::is_empty")]
    related: Vec<Related>,
}

#[derive(Debug, Serialize)]
struct Related {
    location: String,
    what: String,
}

#[derive(Debug, Serialize)]
struct CallEntry {
    item: String,
    location: String,
    callee: String,
    callee_status: Status,
}

/// The counts of the text report.
#[derive(Debug, Default, Serialize)]
struct TerminationSummary {
    functions: usize,
    proven: usize,
    groups: BTreeMap<&'static str, GroupCounts>,
    loops: usize,
    /// the proven loops by measure (`counting`, `draining`, `descending`)
    loops_proven: BTreeMap<String, usize>,
    recursions: RecursionCounts,
    /// the sites by kind
    sites: BTreeMap<&'static str, usize>,
}

#[derive(Debug, Default, Serialize)]
struct GroupCounts {
    functions: usize,
    proven: usize,
    not_proven: usize,
    never: usize,
    diverges: usize,
    /// of `not_proven`, those that halt once their inputs arrive
    halts_given_input: usize,
}

#[derive(Debug, Default, Serialize)]
struct RecursionCounts {
    total: usize,
    /// cycles of several functions
    mutual: usize,
    bounded: usize,
    measured: usize,
    decreasing: usize,
    structural: usize,
}

impl Inferred<'_> {
    /// The report of the inference.
    pub(super) fn json_report(&self) -> TerminationReport {
        let defs = sorted_defs(self.bodies);
        let functions: Vec<FunctionEntry> = defs.iter().map(|f| self.function_entry(*f)).collect();
        let sites = self.result.sites.iter().flat_map(|(f, s)| s.iter().map(|s| self.site_entry(*f, s))).collect();
        let calls = defs.iter().filter_map(|f| self.call_entry(*f)).collect();
        let summary = self.summary(&functions);
        TerminationReport { functions, sites, calls, summary }
    }

    fn status(&self, f: DefId) -> Status {
        match () {
            _ if self.declared.diverges(f).is_some() => Status::Diverges,
            _ if self.result.proven(f) => Status::Proven,
            _ if self.declared.never(f) => Status::Never,
            _ => Status::NotProven,
        }
    }

    fn function_entry(&self, f: DefId) -> FunctionEntry {
        let declared = match () {
            _ if self.declared.halts(f) => Some(Declaration::Halts),
            _ if self.declared.halts_input(f).is_some() => Some(Declaration::HaltsInput),
            _ if self.declared.diverges(f).is_some() => Some(Declaration::Diverges),
            _ => None,
        };
        FunctionEntry {
            item: self.name(f),
            location: self.place(f, self.program.def(f).span),
            group: Group::of(self.program, f).name(),
            status: self.status(f),
            halts_given_input: self.result.proven_at(f, Strictness::GivenInput),
            declared,
            trait_member: self.declared.halts_member(f).map(|(m, _)| self.name(m)),
        }
    }

    fn site_entry(&self, f: DefId, site: &Site) -> SiteEntry {
        let callee = site.callee.map(|g| self.name(g));
        let (what, why, how) = wording::of(site.kind, callee.as_deref());
        let related = site.related.iter().map(|(span, what)| Related { location: self.place(f, *span), what: what.clone() });
        SiteEntry {
            item: self.name(f),
            location: self.place(f, site.span),
            kind: wording::kind_id(site.kind),
            callee,
            what,
            why,
            how,
            related: related.collect(),
        }
    }

    /// The call that keeps `f` from being proven, if that is why it is not.
    fn call_entry(&self, f: DefId) -> Option<CallEntry> {
        let Some(Cause::Calls(span, g)) = self.result.unproven.get(&f).and_then(|why| why.get(&())) else { return None };
        Some(CallEntry {
            item: self.name(f),
            location: self.place(f, *span),
            callee: self.name(*g),
            callee_status: if self.endless(*g) { Status::Never } else { Status::NotProven },
        })
    }

    fn summary(&self, functions: &[FunctionEntry]) -> TerminationSummary {
        let mut out = TerminationSummary { functions: functions.len(), ..TerminationSummary::default() };
        for f in functions {
            let group = out.groups.entry(f.group).or_default();
            group.functions += 1;
            match f.status {
                Status::Proven => group.proven += 1,
                Status::NotProven => {
                    group.not_proven += 1;
                    group.halts_given_input += usize::from(f.halts_given_input);
                }
                Status::Never => group.never += 1,
                Status::Diverges => group.diverges += 1,
            }
        }
        out.proven = out.groups.values().map(|g| g.proven).sum();
        let s = &self.result.stats;
        out.loops = s.loops;
        out.loops_proven = s.loops_proven.clone();
        out.recursions = RecursionCounts {
            total: s.recursions,
            mutual: s.mutual,
            bounded: s.recursions_bounded,
            measured: s.recursions_measured,
            decreasing: s.recursions_decreasing,
            structural: s.recursions_structural,
        };
        for site in self.result.sites.values().flatten() {
            *out.sites.entry(wording::kind_id(site.kind)).or_default() += 1;
        }
        out
    }
}
