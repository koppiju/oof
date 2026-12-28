//! Links into the function's own frame that outlive it (D151): a link into the frame storage of a local (or a
//! temporary) of the running function that reaches its return value — directly, inside an aggregate or an
//! optional — would dangle as soon as the function returns, on every path that gets there. Such a program is
//! rejected; it is never a runtime check. Checked in every mode with the link-flow analysis
//! (`lifetime::link_flow`); not in the instrumentation table.
//!
//! A link stored through an out-parameter (`h.r = some(&s.a)`) is not rejected: the analysis does not follow the
//! storage behind parameters, so it cannot tell whether the link is still there when the function returns (it is
//! often cleared before); the lifetime check of the local stays and fails at run time if it is.

use std::collections::BTreeMap;

use crate::datastructures::ir::mir::{Body, Local, RETURN_PLACE, StatementKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::passes::hbc::lifetime::{Escape, Event, LinkFlow, Location, Tgt};
use crate::passes::hbc::summaries;
use crate::passes::hbc::types::TypeRel;
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;
use crate::utils::fx_hash::FxHashMap;
use crate::utils::items::{def_module, item_path};

/// The errors of links into the frames of `bodies` that reach their return values.
pub(crate) fn check(rel: &TypeRel, program: &Program, bodies: &FxHashMap<DefId, Body>, sums: &summaries::Shared) -> Vec<Diag> {
    let candidates: Vec<DefId> = {
        let mut defs: Vec<DefId> = bodies.keys().copied().filter(|d| may_leak_frame(rel, &bodies[d])).collect();
        defs.sort();
        defs
    };
    if candidates.is_empty() {
        return Vec::new();
    }
    let sums = sums.get();
    let mut out = Vec::new();
    for d in candidates {
        let body = &bodies[&d];
        let flow = LinkFlow::new(rel, body, sums);
        // per local: the first location where a link into it is returned
        let mut found: BTreeMap<Local, Location> = BTreeMap::new();
        flow.run_with_regions(&mut |at, e| {
            if let Event::Escape(targets, Escape::Returned) = e {
                for t in targets {
                    if let Tgt::Local(x) = t
                        && x != RETURN_PLACE
                    {
                        found.entry(x).or_insert(at);
                    }
                }
            }
        });
        out.extend(found.into_iter().map(|(x, at)| frame_link_error(program, d, body, x, at)));
    }
    out
}

/// Whether a link into the frame of the body may leave it: its result may hold links.
fn may_leak_frame(rel: &TypeRel, body: &Body) -> bool {
    rel.carries_links(body.local(RETURN_PLACE).ty)
}

/// The error for a link into the frame storage of `x` that is returned at `at`.
fn frame_link_error(program: &Program, def: DefId, body: &Body, x: Local, at: Location) -> Diag {
    let module = def_module(program, def);
    let f = item_path(program, def);
    let decl = body.local(x);
    let name = decl.name.as_ref().map_or("a temporary".to_string(), |n| format!("the local variable `{n}`"));
    let msg = format!("`{f}` returns a link to {name}, which is destroyed when `{f}` returns");
    let leave = location_span(body, at);
    let mut d = Diag::error(module, leave, msg).local_label(decl.span, "declared here, in the frame of the function");
    let returned = "the link is returned here";
    match link_creation(body, x) {
        Some(span) if span == leave => d = d.local_label(span, format!("{returned}, right where it is created")),
        Some(span) => d = d.local_label(span, "the link to it is created here").local_label(leave, returned),
        None => d = d.local_label(leave, returned),
    }
    d.note(
        "the storage of a local variable ends when its function returns, so the link would dangle on every path \
         that gets there",
    )
    .hint("return the value itself, take the storage as a parameter (`&mut T`), or allocate it with `new`")
}

/// The source span of a program point.
fn location_span(body: &Body, (b, k): Location) -> Span {
    let bb = &body.blocks[b];
    bb.statements.get(k).map_or(bb.terminator.origin.span, |st| st.origin.span)
}

/// Where a link into the frame storage of `x` is created first.
fn link_creation(body: &Body, x: Local) -> Option<Span> {
    body.blocks.iter().flat_map(|bb| &bb.statements).find_map(|st| match &st.kind {
        StatementKind::Assign(_, rv) => {
            rv.linked_place().filter(|p| p.global.is_none() && p.local == x).map(|_| st.origin.span)
        }
        _ => None,
    })
}
