//! What a failing lifetime or relocation check says about its cause at run time: where the program called the library
//! function that contains the check, and where the links that may lead to the checked storage are created.
//!
//! Both are known when the program is compiled: the calls from the call graph, the links from the reasons why the check
//! was not proven. So a failure names them without any work at run time.

use std::collections::HashMap;

use super::attribution::CallGraph;
use super::residual_reasons;
use crate::datastructures::instrumentation::{InstrTable, SourceSite};
use crate::datastructures::ir::mir::{Body, InstrId, RtKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::sigs::Typed;
use crate::passes::resolver::Program;
use crate::utils::fx_hash::FxHashMap;
use crate::utils::items::location;

/// The most places that a failure names; it counts the others.
const MAX_PLACES: usize = 4;

/// What the failure of a check says besides the check itself.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct Failure {
    /// for a check in a library function that the program calls at one place only: that place
    pub called_at: Option<(ModuleId, Span)>,
    /// further lines of the message, each with the line break
    pub note: String,
}

/// What the failures of the checks of a program say, by check.
#[derive(Debug, Clone, Default)]
pub struct Failures(HashMap<InstrId, Failure>);

impl Failures {
    /// The failures of the checks that `table` leaves in `bodies`.
    pub fn of_program(program: &Program, typed: &Typed, bodies: &FxHashMap<DefId, Body>, table: &InstrTable) -> Failures {
        let kinds = [RtKind::LifetimeCheck, RtKind::RelocationCheck];
        let checks: Vec<_> = table.entries.iter().filter(|e| kinds.contains(&e.info.id.kind) && !e.erased()).collect();
        if checks.is_empty() {
            return Failures::default();
        }
        let graph = CallGraph::new(program, typed, bodies);
        let failures = checks.into_iter().map(|e| {
            let origins: Vec<_> = residual_reasons(&e.verdict).into_iter().flat_map(|r| r.origins).collect();
            let links = graph.link_sources(&origins, "");
            (e.info.id, Failure::new(program, &graph, e.info.id.item, &links))
        });
        Failures(failures.filter(|(_, failure)| *failure != Failure::default()).collect())
    }

    /// What the failure of the check `id` says, if it says more than the check itself.
    pub fn get(&self, id: InstrId) -> Option<&Failure> {
        self.0.get(&id)
    }
}

impl Failure {
    /// The failure of a check in the function `item`, to whose storage the links created at `links` may lead.
    fn new(program: &Program, graph: &CallGraph, item: DefId, links: &[SourceSite]) -> Failure {
        let calls = if graph.is_library(item) { graph.reaching(item) } else { Vec::new() };
        let calls: Vec<_> = calls.iter().map(|c| graph.site(c.caller, c.span, String::new()).site).collect();
        let links: Vec<_> = links.iter().map(|s| s.site).collect();
        let (called_at, called) = match &calls[..] {
            [call] => (Some(*call), None),
            calls => (None, places(program, calls).map(|at| format!("  called at {at}\n"))),
        };
        let linked = places(program, &links).map(|at| format!("  such a link is created at {at}\n"));
        Failure { called_at, note: called.into_iter().chain(linked).collect() }
    }
}

/// The places `sites` in words, the first [`MAX_PLACES`] of them; `None` without any.
fn places(program: &Program, sites: &[(ModuleId, Span)]) -> Option<String> {
    let named = |(module, span): &(ModuleId, Span)| {
        let (file, line, column) = location(program, *module, span.lo);
        format!("{file}:{line}:{column}")
    };
    let mut places: Vec<_> = sites.iter().take(MAX_PLACES).map(named).collect();
    if sites.len() > MAX_PLACES {
        places.push(format!("at {} more", sites.len() - MAX_PLACES));
    }
    (!places.is_empty()).then(|| places.join(" or "))
}
