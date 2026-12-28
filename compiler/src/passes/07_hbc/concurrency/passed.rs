//! Calls that pass a link to a variable a running task definitely holds a view on (D243): a compile error where the
//! callee accesses the variable through the link in a way that conflicts with the view.
//!
//! Taking the link while the task runs is an access of the variable and already refuted (`view_conflicts`); this
//! covers a link taken before the task started and passed on while it runs. The link must definitely point to the
//! variable (a single assignment, [`Definitions`]); a link that may point elsewhere keeps the access checks
//! of the callee, which see the task's view at run time.

use std::collections::{BTreeMap, HashMap};

use super::sites::context_start_sites;
use crate::datastructures::instrumentation::InstrInfo;
use crate::datastructures::ir::mir::{Body, Callee, Local, Operand, TerminatorKind};
use crate::datastructures::types::def::DefId;
use crate::passes::hbc::access::foreign::{Definitions, LinkSource, Param, ParamAccess};
use crate::passes::hbc::types::TypeRel;
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;
use crate::utils::fx_hash::FxHashMap;
use crate::utils::items::def_module;

/// The context of the search in one body.
pub(super) struct PassedLinks<'a> {
    pub rel: &'a TypeRel<'a>,
    pub program: &'a Program,
    pub bodies: &'a FxHashMap<DefId, Body>,
    pub body: &'a Body,
    pub instrs: &'a [InstrInfo],
    /// the access checks the target of every parameter reaches (`access::foreign::param_accesses`)
    pub accesses: &'a HashMap<Param, Vec<ParamAccess>>,
    /// the local each link temporary passed to a task start links to
    pub linked: &'a HashMap<Local, Local>,
    pub defs: Definitions<'a>,
}

impl PassedLinks<'_> {
    /// The error of the call terminating block `b`, if it passes a link to a variable that a running task
    /// definitely holds a view on (`held`: local -> the view excludes reads) and the callee conflicts with it.
    /// `refuted`: variables whose access in the block is refuted already (a link taken there for the call).
    pub(super) fn error(&self, b: usize, held: &BTreeMap<Local, bool>, refuted: &[Local]) -> Option<Diag> {
        let bb = &self.body.blocks[b];
        let TerminatorKind::Call { callee: Callee::Fn(f), args, .. } = &bb.terminator.kind else { return None };
        let target = self.bodies.get(f)?;
        for (op, param) in args.iter().zip(target.args()) {
            let LinkSource::Frame(into) = self.defs.source(self.rel, op) else { continue };
            let x = into.local;
            let Some(exclusive) = held.get(&x).copied() else { continue };
            if refuted.contains(&x) {
                continue;
            }
            let accesses = self.accesses.get(&(*f, param)).map_or(&[][..], Vec::as_slice);
            // a write is the conflict to show if there is one
            let conflicting = accesses.iter().find(|(_, w)| *w).or_else(|| accesses.iter().find(|_| exclusive));
            let Some((access, write)) = conflicting else { continue };
            return Some(self.diag(b, op, (x, exclusive), *f, (*access, *write)));
        }
        None
    }

    /// The error of the call terminating block `b` that passes `op`, a link to `x` (held by a task, exclusively
    /// or not), to `f`, which makes the `access` through it.
    fn diag(&self, b: usize, op: &Operand, (x, exclusive): (Local, bool), f: DefId, (access, write): ParamAccess) -> Diag {
        let call = self.body.blocks[b].terminator.origin.span;
        let name = |l: Local| self.body.local(l).name.clone();
        let var = name(x).unwrap_or_else(|| "a temporary".into());
        let callee = &self.program.defs.get(f).name;
        let named = self.defs.copies(op).into_iter().find_map(name);
        let link = named.as_ref().map_or_else(|| "a link".to_string(), |l| format!("the link `{l}`"));
        let use_ = if exclusive { "uses" } else { "reads" };
        let msg = format!(
            "{link} to `{var}` cannot be passed to `{callee}` here: a running task {use_} `{var}` until its future is \
             joined"
        );
        let module = def_module(self.program, self.body.owner);
        let given = |temps: &[Local]| temps.iter().any(|t| self.linked.get(t) == Some(&x));
        let mut d = context_start_sites(self.body, b, given).into_iter().fold(Diag::error(module, call, msg), |d, s| {
            d.local_label(s, format!("the task spawned here {use_} `{var}` by link"))
        });
        if let Some(span) = self.defs.taken_at(op) {
            let what = named.as_ref().map_or_else(|| "the link".to_string(), |l| format!("`{l}`"));
            d = d.local_label(span, format!("{what} is a link to `{var}` from here"));
        }
        if let Some(info) = self.instrs.iter().find(|i| i.id == access) {
            let what = if write { "writes" } else { "reads" };
            let by = &self.program.defs.get(access.item).name;
            let via = if access.item == f { String::new() } else { format!(" (called from `{callee}`)") };
            let label = format!("`{by}` {what} `{var}` through the link here{via}");
            d = d.label(def_module(self.program, access.item), info.origin.span, label);
        }
        d.note(format!(
            "a task holds a view on the variables it uses by link until its future is joined; `{callee}` would \
             {} `{var}` through the link while the task runs",
            if write { "change" } else { "read" }
        ))
        .hint("join (or cancel) the future before the call, or pass a copy of the value")
    }
}
