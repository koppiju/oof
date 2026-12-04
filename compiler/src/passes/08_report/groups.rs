//! The report grouped by check (D133): every remaining check (or check of an `assume`, or test of a memory predicate)
//! with the bookkeeping operations that exist only so that it can see what they maintain (their `observed_by`, which
//! the report resolves to reported operations: a test in an `assume` to the assumption). A bookkeeping operation
//! needed by several checks belongs to each of them; one whose checks are not in the report (full instrumentation
//! keeps everything without analysing who reads it) stands on its own, like unsafe contexts and blocking operations.

use std::collections::{HashMap, HashSet};

use crate::datastructures::instrumentation::{CheckRef, EntryKind, Report, ReportEntry};

/// A check with its bookkeeping, or an entry on its own (`bookkeeping` empty).
pub struct Group<'r> {
    /// the item of `head`
    pub item: &'r str,
    pub head: &'r ReportEntry,
    /// the bookkeeping operations the check needs, with their items, in report order
    pub bookkeeping: Vec<(&'r str, &'r ReportEntry)>,
}

/// Whether the entry `e` heads a group: a check or the test of a memory predicate.
fn is_head(e: &ReportEntry) -> bool {
    matches!(e.kind, EntryKind::Check | EntryKind::AssumedCheck | EntryKind::InvariantCheck | EntryKind::Test)
}

/// The groups of `report`, in report order (items, then entries by position).
pub fn groups(report: &Report) -> Vec<Group<'_>> {
    let mut out: Vec<Group> = Vec::new();
    let all_heads: HashSet<(&str, &str)> = report
        .items
        .iter()
        .flat_map(|item| item.entries.iter().filter(|e| is_head(e)).map(|e| e.key(&item.item)))
        .collect();
    let present = |c: &CheckRef| all_heads.contains(&(c.item.as_str(), c.check.as_str()));
    // the index of each head's group in `out`
    let mut heads: HashMap<(&str, &str), usize> = HashMap::new();
    let mut needed: Vec<(&str, &ReportEntry)> = Vec::new();
    for item in &report.items {
        for e in &item.entries {
            if e.kind == EntryKind::Bookkeeping && e.observed_by.iter().any(present) {
                needed.push((&item.item, e));
                continue;
            }
            if is_head(e) {
                heads.insert(e.key(&item.item), out.len());
            }
            out.push(Group { item: &item.item, head: e, bookkeeping: Vec::new() });
        }
    }
    for (item, b) in needed {
        for c in &b.observed_by {
            if let Some(&g) = heads.get(&(c.item.as_str(), c.check.as_str())) {
                out[g].bookkeeping.push((item, b));
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::datastructures::instrumentation::ItemReport;
    use crate::datastructures::span::Span;
    use crate::datastructures::types::def::ModuleId;

    fn entry(id: &str, kind: EntryKind, observed_by: &[(&str, &str)]) -> ReportEntry {
        ReportEntry {
            id: id.into(),
            kind,
            category: "lifetime".into(),
            location: "a.oof:1:1".into(),
            operation: String::new(),
            message: String::new(),
            explanation: vec![],
            checks: None,
            reasons: vec![],
            unproven: vec![],
            hints: vec![],
            observed_by: observed_by.iter().map(|(i, c)| CheckRef { item: i.to_string(), check: c.to_string() }).collect(),
            rt: None,
            site: (ModuleId(0), Span::default()),
            related: vec![],
            fixes: Vec::new(),
            inside: None,
            called_at: Vec::new(),
            links_from: Vec::new(),
        }
    }

    #[test]
    fn bookkeeping_joins_every_check_that_needs_it() {
        let f = ItemReport {
            item: "f".into(),
            location: "a.oof:1".into(),
            entries: vec![
                entry("l0001", EntryKind::Bookkeeping, &[("f", "L0001"), ("g", "L0001")]),
                entry("L0001", EntryKind::Check, &[]),
                // its check is not in the report: on its own
                entry("l0002", EntryKind::Bookkeeping, &[("f", "L0009")]),
            ],
        };
        let g = ItemReport { item: "g".into(), location: "a.oof:5".into(), entries: vec![entry("L0001", EntryKind::Check, &[])] };
        let report = Report { items: vec![f, g], ..Report::default() };
        let groups = groups(&report);
        let shape: Vec<(&str, &str, Vec<&str>)> =
            groups.iter().map(|g| (g.item, g.head.id.as_str(), g.bookkeeping.iter().map(|(_, b)| b.id.as_str()).collect())).collect();
        assert_eq!(shape, vec![("f", "L0001", vec!["l0001"]), ("f", "l0002", vec![]), ("g", "L0001", vec!["l0001"])]);
    }
}
