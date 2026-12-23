//! The result of `oofc check-fn` as text and as JSON (`--json`).

use serde::Serialize;

use super::FnReport;
use super::listing::{Entry, Group};
use super::tree::Call;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::passes::resolver::Program;
use crate::utils::items::{def_module, item_path, short_location};

/// The text form: per checked function a heading, then every group with its entries, then the counts.
pub fn text(program: &Program, reports: &[FnReport]) -> String {
    let mut out = String::new();
    for (i, r) in reports.iter().enumerate() {
        if i > 0 {
            out.push('\n');
        }
        out += &function_text(program, r);
    }
    out
}

fn function_text(program: &Program, r: &FnReport) -> String {
    let root = r.tree.root();
    let others = r.tree.functions.len() - 1;
    let reached = match others {
        0 => "no other function of the program".to_string(),
        1 => "1 other function of the program".to_string(),
        n => format!("{n} other functions of the program"),
    };
    let (name, place) = (item_path(program, root), def_location(program, root));
    let mut out = format!("check-fn `{name}` ({place}): it reaches {reached}\n");
    for group in Group::ALL {
        let entries: Vec<&Entry> = r.entries.iter().filter(|e| e.group == group).collect();
        if entries.is_empty() {
            out += &format!("\n{}: nothing\n", group.title());
            continue;
        }
        out += &format!("\n{} ({})\n", group.title(), entries.len());
        for e in entries {
            out += &entry_text(program, r, e);
        }
    }
    out
}

/// One entry: its place, kind and what happens, then where it is in the call tree, why and how to remove it.
fn entry_text(program: &Program, r: &FnReport, e: &Entry) -> String {
    let mut out = format!("  {}: {}: {}\n", location(program, e.function, e.span), e.kind, e.what);
    if e.function != r.tree.root() {
        out += &format!("    call path: {}\n", path_text(program, r, e.function));
    }
    if let Some(why) = &e.why {
        out += &format!("    why: {why}\n");
    }
    if let Some(hint) = &e.hint {
        out += &format!("    hint: {hint}\n");
    }
    out
}

/// The chain of calls from the checked function to `f`: "`main` at a.oof:4:5 → `step` at a.oof:9:3 → `f`".
fn path_text(program: &Program, r: &FnReport, f: DefId) -> String {
    let calls = r.tree.path(f);
    let step = |c: &Call| format!("`{}` at {}", item_path(program, c.caller), location(program, c.caller, c.span));
    let steps = calls.iter().map(step);
    steps.chain([format!("`{}`", item_path(program, f))]).collect::<Vec<_>>().join(" → ")
}

/// The JSON form ([`JsonFunction`] per checked function).
pub fn json(program: &Program, reports: &[FnReport]) -> String {
    let functions: Vec<JsonFunction> = reports.iter().map(|r| JsonFunction::new(program, r)).collect();
    serde_json::to_string_pretty(&JsonResult { functions }).unwrap_or_else(|e| format!("{{\"error\": \"{e}\"}}"))
}

#[derive(Serialize)]
struct JsonResult {
    functions: Vec<JsonFunction>,
}

/// A checked function in the JSON form.
#[derive(Serialize)]
struct JsonFunction {
    /// its path, e.g. `stats::mean`
    function: String,
    /// `file:line` of its definition
    location: String,
    /// the functions of the call tree, the checked one first
    call_tree: Vec<String>,
    entries: Vec<JsonEntry>,
}

impl JsonFunction {
    fn new(program: &Program, r: &FnReport) -> JsonFunction {
        let entries = r.entries.iter().map(|e| JsonEntry::new(program, r, e)).collect();
        JsonFunction {
            function: item_path(program, r.tree.root()),
            location: def_location(program, r.tree.root()),
            call_tree: r.tree.functions.iter().map(|f| item_path(program, *f)).collect(),
            entries,
        }
    }
}

/// An entry in the JSON form.
#[derive(Serialize)]
struct JsonEntry {
    group: Group,
    kind: &'static str,
    /// the function it is in
    function: String,
    /// `file:line:col`
    location: String,
    what: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    why: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    hint: Option<String>,
    /// the calls from the checked function to `function`, outermost first
    call_path: Vec<JsonCall>,
}

impl JsonEntry {
    fn new(program: &Program, r: &FnReport, e: &Entry) -> JsonEntry {
        let call_path = r.tree.path(e.function).into_iter().map(|c| JsonCall {
            function: item_path(program, c.caller),
            location: location(program, c.caller, c.span),
        });
        JsonEntry {
            group: e.group,
            kind: e.kind,
            function: item_path(program, e.function),
            location: location(program, e.function, e.span),
            what: e.what.clone(),
            why: e.why.clone(),
            hint: e.hint.clone(),
            call_path: call_path.collect(),
        }
    }
}

/// A call in the JSON form: the calling function and where the call is.
#[derive(Serialize)]
struct JsonCall {
    function: String,
    location: String,
}

/// `file:line:col` of `span` in the module of `f`.
fn location(program: &Program, f: DefId, span: Span) -> String {
    let (file, line, col) = short_location(program, def_module(program, f), span.lo);
    format!("{file}:{line}:{col}")
}

/// `file:line` of the definition of `f`.
fn def_location(program: &Program, f: DefId) -> String {
    let span = if (f.0 as usize) < program.defs.len() { program.def(f).span } else { Span::default() };
    let (file, line, _) = short_location(program, def_module(program, f), span.lo);
    format!("{file}:{line}")
}
