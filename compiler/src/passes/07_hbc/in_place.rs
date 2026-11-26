//! The static obligation of in-place payload bindings (D121, book: `expr/match.md`, "Bindings"): a part of a move
//! type matched through a link is bound in place, and the arm holds a view of the matched value's storage root, so
//! the part keeps its variant while the arm runs. Links into the part must not outlive the arm, since afterwards the
//! enum may change its variant (the part would then be destroyed and replaced by a value of another type). The
//! link-flow analysis tracks the links derived from each in-place binding (as links into the binding itself); this
//! check rejects every escape of such a link (stored outside a holder local, returned, passed to a function that
//! may keep it) and every holder that still contains one when the binding's arm ends. Checked in every mode; not in
//! the instrumentation table.

use std::collections::HashMap;

use crate::datastructures::ir::mir::{Body, Local, Place, StatementKind};
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::passes::hbc::lifetime::{Escape, Event, LinkFlow, Tgt};
use crate::passes::hbc::summaries;
use crate::passes::hbc::types::TypeRel;
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;
use crate::utils::items::{def_module, item_path};

/// The errors of links into in-place bindings that may outlive their arms, in all `bodies`.
pub(crate) fn check(rel: &TypeRel, program: &Program, bodies: &HashMap<DefId, Body>) -> Vec<Diag> {
    if bodies.values().all(|b| b.in_place.is_empty()) {
        return Vec::new();
    }
    let sums = summaries::compute(rel, bodies);
    let mut defs: Vec<&DefId> = bodies.keys().collect();
    defs.sort();
    let mut out = Vec::new();
    for d in defs {
        let body = &bodies[d];
        if body.in_place.is_empty() {
            continue;
        }
        let flow = LinkFlow { rel, body, summaries: &sums, pin_in_place: true };
        let mut found: Vec<(Local, String)> = Vec::new();
        flow.run(&mut |_, e| {
            if let Event::Escape(targets, how) = e {
                for b in pinned(body, &targets) {
                    found.push((b, escape_desc(program, &how)));
                }
            }
        });
        flow.before_statements(&mut |s, st| {
            if let StatementKind::StorageDead(b) = st
                && body.in_place.contains(b)
            {
                let outer = s.iter().filter(|(h, t)| *h != b && t.contains(&Tgt::Local(*b)));
                for (h, _) in outer {
                    found.push((*b, format!("it is kept in `{}`, which outlives the arm", flow.desc(&Place::local(*h)))));
                }
            }
        });
        found.sort_by_key(|(b, _)| *b);
        found.dedup();
        let module = def_module(program, *d);
        out.extend(found.into_iter().map(|(b, why)| escape_error(module, body, b, &why)));
    }
    out
}

/// The in-place bindings among `targets`.
fn pinned(body: &Body, targets: &std::collections::BTreeSet<Tgt>) -> Vec<Local> {
    targets
        .iter()
        .filter_map(|t| match t {
            Tgt::Local(l) if body.in_place.contains(l) => Some(*l),
            _ => None,
        })
        .collect()
}

/// How a link escapes, for the message.
fn escape_desc(program: &Program, how: &Escape) -> String {
    match how {
        Escape::Stored(place) => format!("it is stored into {place}"),
        Escape::IntoParam => "it is stored into storage a parameter gives access to".to_string(),
        Escape::Returned => "it is returned".to_string(),
        Escape::Callee(Some(f)) => format!("it is passed to `{}`, which may keep it", item_path(program, *f)),
        Escape::Callee(None) => "it is passed to a function that may keep it".to_string(),
        Escape::Context { .. } => "it is given to a context".to_string(),
    }
}

fn escape_error(module: ModuleId, body: &Body, binding: Local, why: &str) -> Diag {
    let decl = body.local(binding);
    let name = decl.name.clone().unwrap_or_default();
    Diag::error(module, decl.span, format!("a link into the payload bound in place by `{name}` outlives its arm: {why}"))
        .note(format!(
            "`{name}` denotes the payload inside the matched value; after the arm, the value may change its variant, \
             which destroys the payload"
        ))
        .hint(format!("use the link only inside the arm, or match the value itself (not a link) to move `{name}` out"))
}
