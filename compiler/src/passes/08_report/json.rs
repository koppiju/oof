//! JSON form of the report (`--report=json`), suitable for comparing the reports of two versions of a program.

use crate::datastructures::instrumentation::Report;

/// The report as pretty-printed JSON.
pub fn render(report: &Report) -> String {
    serde_json::to_string_pretty(report).unwrap_or_else(|e| format!("{{\"error\": \"{e}\"}}"))
}
