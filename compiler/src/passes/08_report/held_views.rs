//! The views an access check conflicts with, as the report shows them: a label at every registration of the running
//! function that the reasons of the check name (the `lock` block, the matched expression and the bindings of a match
//! arm, the context start), and the in-place bindings of the arms, which the hints name.

use crate::datastructures::instrumentation::{Classified, InstrTable, Reason};
use crate::datastructures::ir::mir::InstrId;
use crate::datastructures::span::Span;
use crate::utils::fx_hash::FxHashMap;

use super::operation_text;

/// The registrations of the views of a program, by id.
pub(super) struct Registrations<'t> {
    by_id: FxHashMap<InstrId, &'t Classified>,
}

/// What the views named by the reasons of an access check add to its entry.
#[derive(Debug, Default)]
pub(super) struct HeldViews {
    /// the locations that hold the views, in the module of the check
    pub labels: Vec<(Span, String)>,
    /// the in-place bindings of the match arms that hold them
    pub bindings: Vec<String>,
}

impl<'t> Registrations<'t> {
    pub(super) fn new(table: &'t InstrTable) -> Registrations<'t> {
        Registrations { by_id: table.entries.iter().map(|e| (e.info.id, e)).collect() }
    }

    /// The views the `reasons` name (registrations of the running function, so in the module of the check).
    /// `in_report`: for an entry of the report, which labels the remaining bookkeeping the check needs already.
    pub(super) fn of(&self, reasons: &[Reason], in_report: bool) -> HeldViews {
        let mut out = HeldViews::default();
        let sites = reasons.iter().flat_map(|r| &r.views).filter_map(|(_, site)| site.as_ref());
        for e in sites.filter_map(|s| self.by_id.get(s)) {
            let info = &e.info;
            let labels = match info.related.as_slice() {
                // a remaining context view is labelled as the bookkeeping of the check
                [] if in_report && !e.erased() => Vec::new(),
                // a context start explains its view by its description
                [] => {
                    let holds = format!("the task spawned here holds {}", operation_text(&info.description));
                    vec![(info.origin.span, holds)]
                }
                related => related.to_vec(),
            };
            for label in labels {
                if !out.labels.contains(&label) {
                    out.labels.push(label);
                }
            }
            for b in &info.subjects {
                if !out.bindings.contains(b) {
                    out.bindings.push(b.clone());
                }
            }
        }
        out
    }
}
