//! What `poof build` and `poof run` print about the program's runtime checks (D-2026-12-22m): a summary line with
//! the count of checks per category and the change since the last build, the checks that are new since then, and a
//! pointer to `poof check`, which lists them all. The report of each build is kept in `target/<mode>/report.json`
//! (the JSON form of `oofc --report=json`) for the comparison with the next one.
//!
//! # Matching the checks of two builds
//!
//! A check of the new build is the same as one of the previous build if both have the same *signature*: the
//! function listing them, the kind (`check`, `check (assumed)`, ...), the category, the operation and the message,
//! which says why the check is needed. Line numbers are not part of the signature, so that editing other code does
//! not make every check "new". Among the checks of one signature, those at the same line relative to the first line
//! of their function are paired first (an edit above the function moves both lines alike); the rest are paired in
//! source order. A check of the new build left unpaired is new, one of the previous build left unpaired was removed.

use std::collections::HashMap;
use std::path::Path;

use oof::datastructures::instrumentation::{Report, ReportSummary};
use oof::passes::report;
use serde_json::Value;

use crate::settings::ReportSetting;

/// The file in `target/<mode>/` holding the report of the last build.
pub const FILE_NAME: &str = "report.json";

/// The most new checks listed after a build; further ones are counted.
const MAX_LISTED: usize = 10;

/// The kinds of report entries that are runtime checks (those counted by category in the report's summary).
const CHECK_KINDS: [&str; 3] = ["check", "check (assumed)", "check (invariant)"];

/// A runtime check of a report, with what matching and listing it needs.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Check {
    /// the function listing the check
    item: String,
    kind: String,
    category: String,
    operation: String,
    /// the headline: what happens and why it needs the check
    message: String,
    /// `file:line:col`
    location: String,
    /// the line of the check relative to the first line of its function, if both are known
    offset: Option<i64>,
}

impl Check {
    /// The fields that identify a check across builds (see the module documentation).
    fn signature(&self) -> (&str, &str, &str, &str, &str) {
        (&self.item, &self.kind, &self.category, &self.operation, &self.message)
    }
}

/// The checks of the JSON form of a report, in the order of the report (by function, then source position).
fn checks(json: &Value) -> Vec<Check> {
    let text = |v: &Value, key: &str| v.get(key).and_then(Value::as_str).unwrap_or_default().to_string();
    let items = json.get("items").and_then(Value::as_array).map(Vec::as_slice).unwrap_or_default();
    let mut checks = Vec::new();
    for item in items {
        let item_line = line(&text(item, "location"), 0);
        let entries = item.get("entries").and_then(Value::as_array).map(Vec::as_slice).unwrap_or_default();
        for e in entries.iter().filter(|e| CHECK_KINDS.contains(&text(e, "kind").as_str())) {
            let location = text(e, "location");
            checks.push(Check {
                item: text(item, "item"),
                kind: text(e, "kind"),
                category: text(e, "category"),
                operation: text(e, "operation"),
                message: text(e, "message"),
                offset: line(&location, 1).zip(item_line).map(|(l, first)| l - first),
                location,
            });
        }
    }
    checks
}

/// The line of a location `file:line` (`after` = 0) or `file:line:col` (`after` = 1); the file may contain colons.
fn line(location: &str, after: usize) -> Option<i64> {
    location.rsplit(':').nth(after)?.parse().ok()
}

/// The difference between the checks of the previous build and those of the current one.
#[derive(Debug)]
struct Diff<'c> {
    /// the current checks that the previous build did not have, in report order
    new: Vec<&'c Check>,
    /// how many checks of the previous build the current one no longer has
    removed: usize,
}

/// Pairs the checks of `previous` and `current` (see the module documentation).
fn diff<'c>(previous: &[Check], current: &'c [Check]) -> Diff<'c> {
    let mut groups: HashMap<_, (Vec<&Check>, Vec<usize>)> = HashMap::new();
    for p in previous {
        groups.entry(p.signature()).or_default().0.push(p);
    }
    for (i, c) in current.iter().enumerate() {
        groups.entry(c.signature()).or_default().1.push(i);
    }
    let mut is_new = vec![false; current.len()];
    let mut removed = 0;
    for (prev, cur) in groups.values() {
        let mut prev_paired = vec![false; prev.len()];
        let mut cur_paired = vec![false; cur.len()];
        // the same relative line first
        for (ci, &c) in cur.iter().enumerate() {
            let same_line = (0..prev.len()).find(|&pi| !prev_paired[pi] && prev[pi].offset == current[c].offset);
            if let Some(pi) = same_line {
                (prev_paired[pi], cur_paired[ci]) = (true, true);
            }
        }
        // then the rest in source order
        let mut prev_left = (0..prev.len()).filter(|&pi| !prev_paired[pi]);
        for (&c, _) in cur.iter().zip(&cur_paired).filter(|(_, paired)| !**paired) {
            if prev_left.next().is_none() {
                is_new[c] = true;
            }
        }
        removed += prev_left.count();
    }
    let new = current.iter().zip(is_new).filter_map(|(c, n)| n.then_some(c)).collect();
    Diff { new, removed }
}

/// ANSI styles for the summary, if colours are on.
struct Paint(bool);

impl Paint {
    /// `text` in the style of the SGR parameters `sgr` (e.g. `1` bold, `33` yellow).
    fn paint(&self, sgr: &str, text: &str) -> String {
        if self.0 { format!("\x1b[{sgr}m{text}\x1b[0m") } else { text.to_string() }
    }
}

/// The text printed after a build with `setting` (`Summary` or `New`): the summary line, with the change since the
/// previous build if there was one (`diff`), the new checks with `New`, and the pointer to `poof check`.
fn summary(
    sum: &ReportSummary,
    diff: Option<&Diff<'_>>,
    setting: ReportSetting,
    paint: &Paint,
) -> String {
    let count = match sum.checks {
        0 => "none".to_string(),
        n => {
            let categories: Vec<String> = sum.by_category.iter().map(|(c, k)| format!("{k} {c}")).collect();
            format!("{n} ({})", categories.join(", "))
        }
    };
    let mut out = format!("{} {count}", paint.paint("1", "runtime checks:"));
    if let Some(d) = diff {
        let (added, removed) = (format!("+{}", d.new.len()), format!("-{}", d.removed));
        let added = if d.new.is_empty() { added } else { paint.paint("33", &added) };
        let removed = if d.removed == 0 { removed } else { paint.paint("32", &removed) };
        out += &format!("; {added} / {removed} since the last build");
    }
    out.push('\n');
    if setting == ReportSetting::New
        && let Some(d) = diff
    {
        for c in d.new.iter().take(MAX_LISTED) {
            let what = format!("{} {}", c.category, c.kind);
            let head = paint.paint("1;33", "new");
            out += &format!("  {head} {what} at {} in `{}`: {}\n", paint.paint("1", &c.location), c.item, c.message);
        }
        if let Some(more) = d.new.len().checked_sub(MAX_LISTED).filter(|&n| n > 0) {
            out += &format!("  ... and {more} more new check{}\n", if more == 1 { "" } else { "s" });
        }
    }
    if sum.checks > 0 {
        out += &format!("  {}\n", paint.paint("2", "`poof check` lists every check with its reason and how to remove it"));
    }
    out
}

/// After a successful build whose output is in `dir` (`target/<mode>/`): prints to stderr what `setting` asks for
/// about the checks of `report` compared with those of the previous build (with colours if `color`), and keeps
/// `report` for the next build.
pub fn after_build(dir: &Path, report: &Report, setting: ReportSetting, color: bool) {
    let path = dir.join(FILE_NAME);
    if matches!(setting, ReportSetting::Summary | ReportSetting::New) {
        let current = checks(&serde_json::to_value(report).unwrap_or_default());
        let previous = std::fs::read_to_string(&path).ok().and_then(|t| serde_json::from_str::<Value>(&t).ok());
        let previous = previous.as_ref().map(checks);
        let diff = previous.as_deref().map(|p| diff(p, &current));
        eprint!("{}", summary(&report.summary, diff.as_ref(), setting, &Paint(color)));
    }
    if let Err(e) = std::fs::write(&path, report::json::render(report)) {
        eprintln!("warning: cannot write `{}`: {e}", path.display());
        eprintln!("  note: the next build compares its checks with this report");
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A check `offset` lines below the first line of the function `item`, which starts at line `start`.
    fn check(item: &str, start: i64, offset: i64, message: &str) -> Check {
        Check {
            item: item.to_string(),
            kind: "check".to_string(),
            category: "bounds".to_string(),
            operation: "index into `xs`".to_string(),
            message: message.to_string(),
            location: format!("main.oof:{}:5", start + offset),
            offset: Some(offset),
        }
    }

    #[test]
    fn checks_are_read_from_the_json_report() {
        let json: Value = serde_json::from_str(
            r#"{"items": [{"item": "pick", "location": "a:b.oof:3", "entries": [
                {"kind": "check", "category": "bounds", "location": "a:b.oof:5:9", "operation": "op", "message": "m"},
                {"kind": "bookkeeping", "category": "lifetime", "location": "a:b.oof:6:1", "operation": "o", "message": "m"}
            ]}]}"#,
        )
        .unwrap();
        let checks = checks(&json);
        assert_eq!(checks.len(), 1, "bookkeeping is no check");
        assert_eq!((checks[0].item.as_str(), checks[0].offset), ("pick", Some(2)));
        assert!(super::checks(&Value::Null).is_empty());
    }

    #[test]
    fn shifted_checks_are_not_new() {
        let previous = [check("f", 1, 3, "a"), check("g", 7, 2, "b")];
        // lines inserted above both functions
        let shifted = [check("f", 3, 3, "a"), check("g", 9, 2, "b")];
        let d = diff(&previous, &shifted);
        assert!(d.new.is_empty() && d.removed == 0, "{d:?}");
        // a line inserted in `f` above its check
        let inserted = [check("f", 1, 4, "a"), check("g", 8, 2, "b")];
        let d = diff(&previous, &inserted);
        assert!(d.new.is_empty() && d.removed == 0, "{d:?}");
    }

    #[test]
    fn added_and_removed_checks_are_counted() {
        let previous = [check("f", 1, 3, "a"), check("f", 1, 7, "a")];
        // a third check of the same signature between the two: the one at the new relative line is new
        let current = [check("f", 1, 3, "a"), check("f", 1, 5, "a"), check("f", 1, 7, "a")];
        let d = diff(&previous, &current);
        assert_eq!((d.new, d.removed), (vec![&current[1]], 0));
        // one removed, one with another message added
        let current = [check("f", 1, 7, "a"), check("f", 1, 3, "c")];
        let d = diff(&previous, &current);
        assert_eq!((d.new, d.removed), (vec![&current[1]], 1));
    }

    #[test]
    fn the_summary_lists_the_new_checks_only_with_new() {
        let mut sum = ReportSummary { checks: 2, ..Default::default() };
        sum.by_category.insert("bounds".into(), 2);
        let current = [check("f", 1, 3, "the index may be too large")];
        let d = Diff { new: vec![&current[0]], removed: 3 };
        let text = summary(&sum, Some(&d), ReportSetting::New, &Paint(false));
        assert_eq!(text.lines().next(), Some("runtime checks: 2 (2 bounds); +1 / -3 since the last build"));
        assert!(text.contains("  new bounds check at main.oof:4:5 in `f`: the index may be too large\n"), "{text}");
        assert!(text.contains("`poof check` lists every check"), "{text}");
        let text = summary(&sum, Some(&d), ReportSetting::Summary, &Paint(false));
        assert!(!text.contains("new bounds check"), "{text}");
        let first = summary(&sum, None, ReportSetting::New, &Paint(false));
        assert_eq!(first.lines().next(), Some("runtime checks: 2 (2 bounds)"));
        let none = summary(&Default::default(), None, ReportSetting::New, &Paint(true));
        assert_eq!(none, "\x1b[1mruntime checks:\x1b[0m none\n");
    }
}
