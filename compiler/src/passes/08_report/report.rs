//! The instrumentation report (book: `hbc/report.md`).
//!
//! Built from the classified instrumentation table of hybrid borrow checking (every operation that is not
//! erased becomes an entry) and from the `unsafe` contexts of the program (entries of kind *unsafe*, `U`). Rendered as
//! source excerpts ([`pretty`]), text ([`text`]) or JSON ([`json`]); [`summary_line`] is printed after every build.

pub mod json;
pub mod pretty;
pub mod static_mode;
pub mod text;

use std::collections::BTreeMap;

use crate::datastructures::instrumentation::{
    Classified, EntryKind, InstrTable, ItemReport, Reason, ReasonKind, Report, ReportEntry, ReportSummary, SiteRole, Verdict,
};
use crate::datastructures::ir::hir::{self, ExprKind};
use crate::datastructures::ir::mir::RtKind;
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
const TEST_HINT: &str = "the test reads the metadata of hybrid borrow checking at run time (and keeps it maintained); it \
                         disappears where the compiler proves the predicate";

/// Order of the entries of an item: source position, category code, ordinal.
type SortKey = (usize, u8, u32);

/// An `unsafe` context: an entry of kind *unsafe*.
struct UnsafeContext {
    item: DefId,
    span: Span,
    operation: String,
}

/// Builds the report of a program.
pub fn build(program: &Program, typed: &Typed, table: &InstrTable) -> Report {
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
        if e.info.role == SiteRole::AssumedTest {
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
            reasons: reasons.iter().map(reason_text).collect(),
            hints: match entry_kind {
                EntryKind::Test => vec![TEST_HINT.to_string()],
                _ => hints(kind, &reasons),
            },
            site: (module, e.info.origin.span),
            related: e.info.related.clone(),
        };
        let key = (e.info.origin.span.lo, kind.code() as u8, e.info.id.ordinal);
        items.entry(e.info.id.item).or_default().push((key, entry));
    }
    let mut contexts = unsafe_contexts(program, typed);
    contexts.sort_by_key(|a| (a.item, a.span.lo));
    let mut ordinal: BTreeMap<DefId, u32> = BTreeMap::new();
    for a in contexts {
        let n = ordinal.entry(a.item).or_default();
        *n += 1;
        let module = def_module(program, a.item);
        let (file, line, col) = short_location(program, module, a.span.lo);
        let entry = ReportEntry {
            id: format!("U{:04}", *n),
            kind: EntryKind::Unsafe,
            category: "unsafe".into(),
            location: format!("{file}:{line}:{col}"),
            operation: a.operation,
            reasons: vec!["memory safety is assumed, not checked".into()],
            hints: vec!["the programmer is responsible for the safety of this code (see 'Unsafe code and FFI')".into()],
            site: (module, a.span),
            related: Vec::new(),
        };
        summary.unsafe_contexts += 1;
        items.entry(a.item).or_default().push(((a.span.lo, b'U', *n), entry));
    }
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
    let mut items: Vec<ItemReport> = out.into_iter().map(|(_, r)| r).collect();
    relate_observers(&mut items);
    Report { items, summary }
}

/// Adds to every check the sites of the bookkeeping it observes in its module (the link creations a lifetime
/// check counts, ...), as related locations.
fn relate_observers(items: &mut [ItemReport]) {
    let mut observed: Vec<(usize, usize, Span, String)> = Vec::new();
    for (i, item) in items.iter().enumerate() {
        for (j, e) in item.entries.iter().enumerate() {
            let by = format!("observed by {} in `{}`", e.id, item.item);
            for other in items.iter().flat_map(|it| &it.entries) {
                if other.reasons.iter().any(|r| r.ends_with(&by)) && other.site.0 == e.site.0 {
                    observed.push((i, j, other.site.1, format!("{} ({})", other.operation, other.id)));
                }
            }
        }
    }
    for (i, j, span, what) in observed {
        items[i].entries[j].related.push((span, what));
    }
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

/// One note per runtime operation that remains in `report` (every entry but the `unsafe` contexts), at its site: what the
/// operation does, its reasons and the hints how to make it static (the report entries as diagnostics, shown by
/// editors).
pub fn residual_diags(report: &Report) -> Vec<Diag> {
    let entries = report.items.iter().flat_map(|item| item.entries.iter().map(move |e| (&item.item, e)));
    entries.filter(|(_, e)| e.kind != EntryKind::Unsafe).map(|(item, e)| entry_note(item, e)).collect()
}

/// The note on the entry `e` of the item `item`.
fn entry_note(item: &str, e: &ReportEntry) -> Diag {
    let msg = format!("runtime {} {} {} remains in `{item}`: {}", e.category, e.kind.name(), e.id, e.operation);
    let (module, span) = e.site;
    let d = e.related.iter().fold(Diag::new(Severity::Note, module, span, msg), |d, (s, m)| d.label(module, *s, m.clone()));
    explained(d, &e.reasons, &e.hints)
}

/// A diagnostic with message `msg` at the site of the residual entry `e`, with its reasons and hints as notes.
fn entry_diag(program: &Program, e: &Classified, severity: Severity, msg: String) -> Diag {
    let module = def_module(program, e.info.id.item);
    let reasons = residual_reasons(&e.verdict);
    let hints = hints(e.info.id.kind, &reasons);
    let reasons: Vec<String> = reasons.iter().map(reason_text).collect();
    explained(Diag::new(severity, module, e.info.origin.span, msg), &reasons, &hints)
}

/// `d` with a `reason: ` note per reason and a `hint: ` note per hint.
fn explained(d: Diag, reasons: &[String], hints: &[String]) -> Diag {
    let reasons = reasons.iter().map(|r| format!("reason: {r}"));
    let hints = hints.iter().map(|h| format!("hint: {h}"));
    reasons.chain(hints).fold(d, Diag::note)
}

/// The reasons why an operation with verdict `verdict` remains.
fn residual_reasons(verdict: &Verdict) -> Vec<Reason> {
    match verdict {
        Verdict::Residual(r) => r.clone(),
        Verdict::Refuted(msg) => vec![Reason::new(ReasonKind::PathJoin, msg.clone())],
        Verdict::Proven => vec![],
    }
}

/// `"stored link — 'Node.prev' links may point into 'Node'"`
fn reason_text(reason: &Reason) -> String {
    format!("{} — {}", reason.kind.name(), reason.detail)
}

/// The operation part of an instrumentation description (`"lifetime check: destroying `x`"` → `"destroying `x`"`).
fn operation_text(description: &str) -> String {
    match description.split_once(": ") {
        Some((_, rest)) => rest.to_string(),
        None => description.to_string(),
    }
}

/// The hint for a check that only stays because of links that are not used any more.
fn unused_link_hint() -> String {
    "a link lives until the end of its scope, used or not: declare the unused link in an inner block that ends \
     before this point"
        .to_string()
}

/// Suggested changes after which an entry may disappear.
pub fn hints(kind: RtKind, reasons: &[Reason]) -> Vec<String> {
    let has = |k: ReasonKind| reasons.iter().any(|r| r.kind == k);
    let mut out = Vec::new();
    match kind {
        RtKind::LifetimeCheck => {
            if has(ReasonKind::StoredLink) {
                out.push(
                    "clear the stored links into the object before destroying it, or keep the linked objects in one \
                     destruction group"
                        .to_string(),
                );
            }
            if has(ReasonKind::HeapTarget) {
                out.push("links into heap objects are counted at run time; prefer links into local variables".into());
            }
            if has(ReasonKind::Loop) || has(ReasonKind::PathJoin) {
                out.push("end the link before the destruction on every path (declare it in an inner block)".into());
            }
            if has(ReasonKind::UnusedLink) {
                out.push(unused_link_hint());
            }
            if has(ReasonKind::UnknownCallee) {
                out.push("do not pass the link to function pointers or extern functions".into());
            }
            if has(ReasonKind::MetadataUse) {
                out.push(
                    "the access or ownership checks on the variable need its metadata; prove those first"
                        .into(),
                );
            }
        }
        RtKind::RelocationCheck => {
            if has(ReasonKind::UnusedLink) {
                out.push(unused_link_hint());
            }
            out.push("do not keep links into a growable array while it may grow; use indices instead".into())
        }
        RtKind::AccessCheck => {
            out.push("do not access the locked object through other paths while the lock is held".into())
        }
        RtKind::OwnershipCheck => {
            if has(ReasonKind::StoredLink) || has(ReasonKind::Parameter) {
                out.push(
                    "install owners through local owner variables instead of links, install freshly allocated \
                     objects (`new`), or take the owner from below the destination in the same function (through \
                     the same link, without a call in between)"
                        .to_string(),
                );
            } else {
                out.push("install a freshly allocated object (`new`) or an owner held in a local variable".into());
            }
        }
        RtKind::BoundsCheck => {
            out.push("iterate with `for x in a` or `for i in 0..a.len`, or index with constants".into())
        }
        RtKind::LinkCount | RtKind::ParentUpdate => {
            out.push("disappears when the checks that observe it are proven".into())
        }
        RtKind::ViewRegistration if has(ReasonKind::Threads) => out.push(
            "a context holds this view while it runs; pass a copy or move the value into the context instead".into(),
        ),
        RtKind::ViewRegistration => out.push("disappears when the checks that observe it are proven".into()),
        RtKind::IsolationCheck => out.push(
            "move values whose types contain no links, or that are built in this function and never linked".into(),
        ),
        RtKind::LockAcquire => out.push(
            "waits while another thread holds the lock; keep `lock` blocks on shared-mutable storage short".into(),
        ),
        RtKind::Assumption => out.push(
            "the program assumes the condition and checks it at run time; establish it by a test that the compiler \
             sees (`if`, `while`) to make the check static, and remove the `assume` once the compiler proves it"
                .into(),
        ),
        RtKind::DeadlockCheck => out.push(
            "do not call functions that may lock or join (or functions through pointers) inside `lock` blocks on \
             shared-mutable storage"
                .into(),
        ),
    }
    out
}

/// The `unsafe` contexts of all bodies (outermost ones only).
fn unsafe_contexts(program: &Program, typed: &Typed) -> Vec<UnsafeContext> {
    let mut out = Vec::new();
    let bodies = typed.bodies.iter().chain(typed.statics.iter().map(|(d, (_, b))| (d, b)));
    for (def, body) in bodies {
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
            out.push(UnsafeContext { item: *def, span: *span, operation });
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
        a => format!(" ({a} assumed)"),
    };
    let tests = match s.tests {
        0 => String::new(),
        n => format!(", {}", plural(n, "test", "tests")),
    };
    let blocking = match s.blocking {
        0 => String::new(),
        n => format!(", {}", plural(n, "blocking operation", "blocking operations")),
    };
    format!(
        "hbc: {}{assumed}, {}, {}{blocking}{tests} in {}; {} of {} runtime operations eliminated statically{mode}{}",
        plural(s.checks, "check", "checks"),
        plural(s.bookkeeping, "bookkeeping operation", "bookkeeping operations"),
        plural(s.unsafe_contexts, "unsafe context", "unsafe contexts"),
        plural(s.functions, "function", "functions"),
        s.eliminated,
        s.instrumented,
        text::disabled_note(s),
    )
}
