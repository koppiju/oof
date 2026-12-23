//! The entries of the capability sites of a body (`report::capabilities::sites`): the checks that remain after the
//! normal run of the compiler, the allocations and the stack checks (which may panic), the locks, joins and task
//! starts (which wait for other threads), and the calls of foreign functions and through pointers (which are
//! trusted).

use super::{Context, Entry, Group};
use crate::datastructures::capabilities::Capability::{NoAlloc, NoPanic, NoWait};
use crate::datastructures::ir::mir::RtKind;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::passes::report::capabilities::remedies;
use crate::passes::report::capabilities::sites::{OperationCheck, Site, SiteKind};
use crate::utils::fx_hash::FxHashSet;
use crate::utils::items::def_module;

/// The entries of the sites of `f`, in the order of its blocks.
pub(super) fn of_function(cx: &Context, f: DefId) -> Vec<Entry> {
    let body = &cx.bodies[&f];
    // (a foreign call or a call through a pointer is a site of each capability it may break: one entry)
    let mut trusted_calls: FxHashSet<Span> = FxHashSet::default();
    let mut out = Vec::new();
    for site in cx.sites.of(body) {
        let Some((group, kind)) = classify(&site) else { continue };
        if group == Group::Trusted && !trusted_calls.insert(site.span) {
            continue;
        }
        let mut entry = Entry { at: site.at, ..Entry::new(group, kind, f, site.span, what(&site)) };
        match cx.sites.advice(body, &site) {
            Some(advice) => {
                entry.why = Some(advice.why);
                entry.hint = Some(advice.remedy.hint);
            }
            None => entry.hint = Some(remedy(cx, f, &site)),
        }
        out.push(entry);
    }
    // (an `assume` is a check and the panic it branches to: one entry)
    let assumed: FxHashSet<Span> = out.iter().filter(|e| e.kind == "assume").map(|e| e.span).collect();
    out.retain(|e| e.kind != "panic" || !assumed.contains(&e.span));
    out
}

/// The group and the kind of the entry of `site`; `None` for a site that is listed otherwise or is harmless here:
/// an allocation's site of `@noalloc` (its site of `@nopanic` is listed), output to the console.
fn classify(site: &Site) -> Option<(Group, &'static str)> {
    Some(match (&site.kind, site.cap) {
        (SiteKind::Foreign(_), _) => (Group::Trusted, "foreign call"),
        (SiteKind::Indirect, _) => (Group::Trusted, "pointer call"),
        (_, NoAlloc) | (SiteKind::Print, _) => return None,
        (SiteKind::Lock, _) => (Group::Waits, "lock"),
        (SiteKind::Join, _) => (Group::Waits, "join"),
        (SiteKind::Spawn, NoWait) => (Group::Waits, "task start"),
        (_, NoWait) => return None,
        (SiteKind::StackCheck, _) => (Group::Panics, "stack"),
        (SiteKind::Operation(check), _) => (Group::Panics, operation_kind(*check)),
        (SiteKind::RuntimeCheck { id, .. }, _) => match id.kind {
            RtKind::Assumption => (Group::Assumptions, "assume"),
            RtKind::BoundsCheck => (Group::Panics, "bounds"),
            RtKind::MeasureCheck => (Group::Panics, "measure"),
            RtKind::PreconditionCheck => (Group::Panics, "precondition"),
            _ => (Group::Panics, "memory check"),
        },
        (SiteKind::Unwrap, _) => (Group::Panics, "unwrap"),
        (SiteKind::Panic, _) => (Group::Panics, "panic"),
        (SiteKind::UnhandledError | SiteKind::PanicWithError, _) => (Group::Panics, "unhandled error"),
        (_, NoPanic) => (Group::Panics, "allocation"),
        _ => return None,
    })
}

/// The kind of the entry of an integer operation or a slice whose check remains.
fn operation_kind(check: OperationCheck) -> &'static str {
    match check {
        OperationCheck::Overflow(_) | OperationCheck::Negation => "overflow",
        OperationCheck::Division(_) => "division",
        OperationCheck::ShiftAmount(_) => "shift",
        OperationCheck::SliceBounds => "bounds",
    }
}

/// What the site does, as the entry says it.
fn what(site: &Site) -> String {
    match &site.kind {
        SiteKind::Foreign(name) => {
            format!("calls `{name}`, a foreign function: what it does is trusted, the compiler cannot look into it")
        }
        SiteKind::Indirect => "calls through a function pointer: which function runs is not known here".into(),
        _ => site.what.clone(),
    }
}

/// How to remove the site, as the errors of the capabilities say it.
fn remedy(cx: &Context, f: DefId, site: &Site) -> String {
    let module = cx.program.module(def_module(cx.program, f));
    let code = module.source.get(site.span.lo..site.span.hi).unwrap_or_default();
    remedies::of_site(site.cap, &site.kind, code)
}
