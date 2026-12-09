//! The instrumentation report (book: `hbc/report.md`).
//!
//! Built from the classified instrumentation table of hybrid borrow checking (every operation that is not
//! erased becomes an entry) and from the `unsafe` contexts of the program (entries of kind *unsafe*, `U`). Rendered as
//! source excerpts ([`pretty`]), text ([`text`]) or JSON ([`json`]); [`summary_line`] is printed after every build.

pub mod groups;
pub mod json;
pub mod pretty;
pub mod static_mode;
pub mod text;
pub mod wording;

use std::collections::BTreeMap;

use crate::datastructures::instrumentation::{
    CheckRef, Classified, EntryKind, InstrTable, ItemReport, Reason, ReasonKind, Report, ReportEntry, ReportSummary,
    SiteRole, Verdict,
};
use crate::datastructures::ir::hir::{self, ExprKind};
use crate::datastructures::ir::mir::{InstrId, RtKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::Typed;
use crate::passes::mir_build::pretty::instr_id;
use crate::passes::resolver::Program;
use crate::utils::diag::{Diag, Severity};
use crate::utils::items::{def_module, item_path, short_location};

/// Output format of `--report`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Format {
    Text,
    Json,
}

/// The hint of the test of a memory predicate.
const TEST_HINT: &str = "the test reads at run time what is recorded about links (and keeps those records up to date); it \
                         disappears where the compiler proves the predicate";

/// Order of the entries of an item: source position, category code, ordinal.
type SortKey = (usize, u8, u32);

/// An `unsafe` context or a deliberate leak: an entry of kind *unsafe* or *leak* that does not come from the
/// instrumentation table.
struct SourceEntry {
    item: DefId,
    span: Span,
    operation: String,
}

/// Builds the report of a program; the operations the program writes explicitly (D141) only with `explicit`.
pub fn build(program: &Program, typed: &Typed, table: &InstrTable, explicit: bool) -> Report {
    // (item) -> entries with their sort key
    let mut items: BTreeMap<DefId, Vec<(SortKey, ReportEntry)>> = BTreeMap::new();
    let mut summary = ReportSummary {
        mode: match table.mode {
            crate::datastructures::instrumentation::HbcMode::Full => "full".into(),
            crate::datastructures::instrumentation::HbcMode::Optimized => "optimized".into(),
        },
        instrumented: table.total(),
        ..Default::default()
    };
    for e in &table.entries {
        if table.disabled.contains(&e.info.id) {
            summary.disabled_cycle_checks += 1;
            continue;
        }
        if e.erased() {
            summary.eliminated += 1;
            continue;
        }
        // the tests of an `assume` are part of its check, which has an entry of its own
        if e.info.role == SiteRole::AssumedTest || e.info.role == SiteRole::Explicit && !explicit {
            continue;
        }
        let kind = e.info.id.kind;
        let module = def_module(program, e.info.id.item);
        let (file, line, col) = short_location(program, module, e.info.origin.span.lo);
        let reasons = residual_reasons(&e.verdict);
        let entry_kind = match e.info.role {
            SiteRole::Test => EntryKind::Test,
            _ => entry_kind(kind),
        };
        match entry_kind {
            EntryKind::Check => summary.checks += 1,
            EntryKind::AssumedCheck => {
                summary.checks += 1;
                summary.assumed += 1;
            }
            EntryKind::Blocking => summary.blocking += 1,
            EntryKind::Test => summary.tests += 1,
            _ => summary.bookkeeping += 1,
        }
        let entry = ReportEntry {
            id: instr_id(&e.info.id),
            kind: entry_kind,
            category: e.info.category.to_string(),
            location: format!("{file}:{line}:{col}"),
            operation: operation_text(&e.info.description),
            checks: wording::checks(kind).map(str::to_string),
            reasons: wording::reasons(&reasons),
            unproven: wording::unproven(kind, &reasons),
            hints: match entry_kind {
                EntryKind::Test => vec![TEST_HINT.to_string()],
                _ => wording::hints(kind, &reasons),
            },
            observed_by: e.observers.iter().map(|o| check_ref(program, o)).collect(),
            rt: Some(kind),
            site: (module, e.info.origin.span),
            related: e.info.related.clone(),
        };
        let key = (e.info.origin.span.lo, kind.code() as u8, e.info.id.ordinal);
        items.entry(e.info.id.item).or_default().push((key, entry));
    }
    let unsafe_entry = SourceKind {
        code: 'U',
        kind: EntryKind::Unsafe,
        category: "unsafe",
        reason: "memory safety is assumed, not checked",
        hint: "the programmer is responsible for the safety of this code (see 'Unsafe code and FFI')",
    };
    summary.unsafe_contexts = add_source_entries(program, &mut items, unsafe_contexts(program, typed), &unsafe_entry);
    let leak_entry = SourceKind {
        code: 'M',
        kind: EntryKind::Leak,
        category: "memory",
        reason: "the memory of the owning raw pointer is never freed",
        hint: "free the memory instead (pass the pointer to the function that frees it), unless it must live until the \
               program ends",
    };
    summary.leaks = add_source_entries(program, &mut items, leaks(program, typed), &leak_entry);
    let mut out: Vec<(DefId, ItemReport)> = items
        .into_iter()
        .map(|(item, mut entries)| {
            entries.sort_by_key(|(k, _)| *k);
            let module = def_module(program, item);
            let span = if (item.0 as usize) < program.defs.len() { program.def(item).span } else { Span::default() };
            let (file, line, _) = short_location(program, module, span.lo);
            let report = ItemReport {
                item: item_path(program, item),
                location: format!("{file}:{line}"),
                entries: entries.into_iter().map(|(_, e)| e).collect(),
            };
            (item, report)
        })
        .collect();
    out.sort_by_key(|(item, _)| {
        let module = def_module(program, *item);
        let lo = if (item.0 as usize) < program.defs.len() { program.def(*item).span.lo } else { usize::MAX };
        (module, lo, *item)
    });
    summary.functions = out.len();
    let items: Vec<ItemReport> = out.into_iter().map(|(_, r)| r).collect();
    Report { items, summary }
}

/// The kind of report entry of a residual runtime operation of kind `kind`.
fn entry_kind(kind: RtKind) -> EntryKind {
    match kind {
        _ if kind.is_blocking() => EntryKind::Blocking,
        RtKind::Assumption => EntryKind::AssumedCheck,
        _ if kind.is_check() => EntryKind::Check,
        _ => EntryKind::Bookkeeping,
    }
}

/// One note per group of `report` (D133) except the `unsafe` contexts, at the site of its check or operation: what
/// is checked, why it is needed, why the compiler could not prove it and how to remove it, with the bookkeeping the
/// check needs as labelled locations (the report as diagnostics, shown by editors).
pub fn residual_diags(report: &Report) -> Vec<Diag> {
    let groups = groups::groups(report);
    groups.iter().filter(|g| g.head.kind != EntryKind::Unsafe).map(group_note).collect()
}

/// The note on the group `g`: its head entry with its explanation, the related locations of the operation and one
/// label per bookkeeping operation the check needs.
pub(super) fn group_note(g: &groups::Group) -> Diag {
    let e = g.head;
    let msg = format!("runtime {} {} remains in `{}`: {}", what_entry(e), e.id, g.item, e.operation);
    let (module, span) = e.site;
    let d = e.related.iter().fold(Diag::new(Severity::Note, module, span, msg), |d, (s, m)| d.label(module, *s, m.clone()));
    let label = |item: &str, b: &ReportEntry| format!("{} ({})", wording::purpose(b, e), entry_ref(item, g.item, b));
    let d = g.bookkeeping.iter().fold(d, |d, (item, b)| d.label(b.site.0, b.site.1, label(item, b)));
    let d = match &e.checks {
        Some(what) => d.note(format!("checks: {what}")),
        None => d,
    };
    let reasons = e.reasons.iter().map(|r| format!("needed because: {r}"));
    let unproven = e.unproven.iter().map(|u| format!("not proven: {u}"));
    let hints = e.hints.iter().map(|h| format!("hint: {h}"));
    reasons.chain(unproven).chain(hints).fold(d, Diag::note)
}

/// The id of the entry `e` of `item` as seen from an entry of `from`: `l0001`, or `l0001 in `f`` in another item.
pub(super) fn entry_ref(item: &str, from: &str, e: &ReportEntry) -> String {
    if item == from { e.id.clone() } else { format!("{} in `{item}`", e.id) }
}

/// "lifetime check", "access bookkeeping", "blocking operation": the category and kind of the entry `e`.
pub(super) fn what_entry(e: &ReportEntry) -> String {
    match e.kind.name() {
        kind if kind == e.category => format!("{kind} operation"),
        kind => format!("{} {kind}", e.category),
    }
}

/// A diagnostic with message `msg` at the site of the residual entry `e`, with its reasons and hints as notes.
fn entry_diag(program: &Program, e: &Classified, severity: Severity, msg: String) -> Diag {
    let module = def_module(program, e.info.id.item);
    let reasons = residual_reasons(&e.verdict);
    let kind = e.info.id.kind;
    let d = Diag::new(severity, module, e.info.origin.span, msg);
    let d = match wording::checks(kind) {
        Some(what) => d.note(format!("checks: {what}")),
        None => d,
    };
    let notes = wording::reasons(&reasons).into_iter().map(|r| format!("needed because: {r}"));
    let unproven = wording::unproven(kind, &reasons).into_iter().map(|u| format!("not proven: {u}"));
    let hints = wording::hints(kind, &reasons).into_iter().map(|h| format!("hint: {h}"));
    notes.chain(unproven).chain(hints).fold(d, Diag::note)
}

/// `check` as an item path and report id.
fn check_ref(program: &Program, check: &InstrId) -> CheckRef {
    CheckRef { item: item_path(program, check.item), check: instr_id(check) }
}

/// The reasons why an operation with verdict `verdict` remains.
fn residual_reasons(verdict: &Verdict) -> Vec<Reason> {
    match verdict {
        Verdict::Residual(r) => r.clone(),
        Verdict::Refuted(msg) => vec![Reason::new(ReasonKind::PathJoin, msg.clone())],
        Verdict::Proven => vec![],
    }
}

/// The operation part of an instrumentation description (`"lifetime check: destroying `x`"` → `"destroying `x`"`).
fn operation_text(description: &str) -> String {
    match description.split_once(": ") {
        Some((_, rest)) => rest.to_string(),
        None => description.to_string(),
    }
}

/// What the entries of a kind of [`SourceEntry`] say.
struct SourceKind {
    /// the letter of their ids (`U0001`)
    code: char,
    kind: EntryKind,
    category: &'static str,
    reason: &'static str,
    hint: &'static str,
}

/// Adds the `entries` as report entries of kind `what` to their items (numbered per item in source order); returns
/// their number.
fn add_source_entries(
    program: &Program,
    items: &mut BTreeMap<DefId, Vec<(SortKey, ReportEntry)>>,
    mut entries: Vec<SourceEntry>,
    what: &SourceKind,
) -> usize {
    entries.sort_by_key(|a| (a.item, a.span.lo));
    let count = entries.len();
    let mut ordinal: BTreeMap<DefId, u32> = BTreeMap::new();
    for a in entries {
        let n = ordinal.entry(a.item).or_default();
        *n += 1;
        let module = def_module(program, a.item);
        let (file, line, col) = short_location(program, module, a.span.lo);
        let entry = ReportEntry {
            id: format!("{}{:04}", what.code, *n),
            kind: what.kind,
            category: what.category.into(),
            location: format!("{file}:{line}:{col}"),
            operation: a.operation,
            checks: None,
            reasons: vec![what.reason.into()],
            unproven: Vec::new(),
            hints: vec![what.hint.into()],
            observed_by: Vec::new(),
            rt: None,
            site: (module, a.span),
            related: Vec::new(),
        };
        items.entry(a.item).or_default().push(((a.span.lo, what.code as u8, *n), entry));
    }
    count
}

/// The bodies of the program outside of the standard library (whose unsafe code is trusted, not listed):
/// functions and initializers of globals.
fn bodies<'t>(program: &'t Program, typed: &'t Typed) -> impl Iterator<Item = (&'t DefId, &'t hir::Body)> {
    let all = typed.bodies.iter().chain(typed.statics.iter().map(|(d, (_, b))| (d, b)));
    all.filter(move |(d, _)| !program.module(def_module(program, **d)).name.starts_with("std."))
}

/// The deliberate leaks `ignore p` of all bodies (D128).
fn leaks(program: &Program, typed: &Typed) -> Vec<SourceEntry> {
    let mut out = Vec::new();
    for (def, body) in bodies(program, typed) {
        for e in &body.exprs {
            let ExprKind::Leak(address) = e.kind else { continue };
            let pointer = match body.expr(address).kind {
                ExprKind::Cast(p) => body.expr(p),
                _ => body.expr(address),
            };
            let operation = match pointer.kind {
                ExprKind::Local(l) => format!("deliberate leak (`ignore`) of the owning raw pointer `{}`", body.local(l).name),
                _ => "deliberate leak (`ignore`) of an owning raw pointer".to_string(),
            };
            out.push(SourceEntry { item: *def, span: e.span, operation });
        }
    }
    out
}

/// The `unsafe` contexts of all bodies (outermost ones only).
fn unsafe_contexts(program: &Program, typed: &Typed) -> Vec<SourceEntry> {
    let mut out = Vec::new();
    for (def, body) in bodies(program, typed) {
        let unsafes: Vec<(Span, &hir::Expr)> = body
            .exprs
            .iter()
            .filter_map(|e| match &e.kind {
                ExprKind::Unsafe(inner) => Some((e.span, body.expr(*inner))),
                _ => None,
            })
            .collect();
        for (span, inner) in &unsafes {
            let nested =
                unsafes.iter().any(|(s, _)| s.lo <= span.lo && span.hi <= s.hi && (s.lo, s.hi) != (span.lo, span.hi));
            if nested {
                continue;
            }
            let operation = match &inner.kind {
                ExprKind::Call { callee, .. } => format!("unsafe call to `{}`", item_path(program, *callee)),
                ExprKind::CallIndirect { .. } => "unsafe call through a function pointer".to_string(),
                ExprKind::Deref(_) => "dereference of a raw pointer".to_string(),
                _ => "unsafe block".to_string(),
            };
            out.push(SourceEntry { item: *def, span: *span, operation });
        }
    }
    out
}

/// One-line summary printed after every build.
pub fn summary_line(report: &Report) -> String {
    let s = &report.summary;
    let plural = |n: usize, one: &str, many: &str| format!("{n} {}", if n == 1 { one } else { many });
    let mode = if s.mode == "full" { " [full instrumentation]" } else { "" };
    let assumed = match s.assumed {
        0 => String::new(),
        a => format!("{a} assumed, "),
    };
    let tests = match s.tests {
        0 => String::new(),
        n => format!(", {}", plural(n, "test", "tests")),
    };
    let blocking = match s.blocking {
        0 => String::new(),
        n => format!(", {}", plural(n, "blocking operation", "blocking operations")),
    };
    let leaks = match s.leaks {
        0 => String::new(),
        n => format!(", {}", plural(n, "deliberate leak", "deliberate leaks")),
    };
    format!(
        "hbc: {} ({assumed}with {}), {}{blocking}{tests}{leaks} in {}; {} of {} runtime operations eliminated \
         statically{mode}{}",
        plural(s.checks, "check", "checks"),
        plural(s.bookkeeping, "bookkeeping operation", "bookkeeping operations"),
        plural(s.unsafe_contexts, "unsafe context", "unsafe contexts"),
        plural(s.functions, "function", "functions"),
        s.eliminated,
        s.instrumented,
        text::disabled_note(s),
    )
}
