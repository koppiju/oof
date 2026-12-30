//! The instrumentation report (book: `hbc/report.md`).
//!
//! Built from the classified instrumentation table of hybrid borrow checking (every operation that is not
//! erased becomes an entry), from the stack checks it left (`P`, [`stack`]), from the integer operations whose checks
//! remain (`V`, `Z`, [`checked_operations`]) and from the `unsafe` contexts of the program (entries of kind *unsafe*,
//! `U`). The entries of library functions that the program's own code reaches are
//! listed at the calls that reach them ([`attribution`]). Rendered as
//! source excerpts ([`pretty`]), text ([`text`]) or JSON ([`json`]); [`summary_line`] is printed after every build.

mod attribution;
pub mod capabilities;
pub mod checked_operations;
pub mod failures;
mod foreign_promises;
pub mod groups;
mod held_views;
pub mod json;
pub mod pretty;
pub mod probe;
pub mod stack;
mod guard;
mod statement;
pub mod static_mode;
pub mod termination;
pub mod text;
pub mod wording;

use std::collections::BTreeMap;
use std::iter;

use self::attribution::{Call, CallGraph};
use self::held_views::Registrations;
use crate::datastructures::capabilities::Capability;
use crate::datastructures::instrumentation::{
    CheckRef, Classified, EntryFix, EntryKind, HbcMode, Insertion, InstrTable, ItemReport, LibrarySite, LockBlock,
    Reason, ReasonKind, Report, ReportEntry, ReportErrorRelease, ReportLock, ReportLockTarget, ReportSolverProof,
    ReportSummary, SiteRole, SolverProof, SolverProofKind, SourceSite, SubsumedCheck, Verdict, needed_by,
};
use crate::datastructures::ir::hir::{self, ExprKind};
use crate::datastructures::ir::mir::{Body, ErrorRelease, InstrId, RtKind};
use crate::datastructures::span::Span;
use crate::datastructures::stack::StackPlan;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::sigs::Typed;
use crate::passes::hbc::HbcOutput;
use crate::passes::mir_build::pretty::instr_id;
use crate::passes::resolver::Program;
use crate::utils::diag::{Diag, Fix, Severity};
use crate::utils::fx_hash::FxHashMap;
use crate::utils::items::{def_module, in_runtime, item_path, short_location};

/// Output format of `--report`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Format {
    Text,
    Json,
    /// the sites that break a capability (`--report=waits`, `--report=panics`, `--report=allocs`; D170), as text
    Sites(Capability),
    /// what is not proven to halt (`--report=termination`), as text, or as JSON (`--report=termination-json`)
    Termination { json: bool },
}

/// The hint of the test of a memory predicate.
const TEST_HINT: &str = "it disappears where the compiler proves the predicate: the test reads at run time what is \
                         recorded about links, and keeps those records up to date.";

/// Order of the entries of an item: source position, category code, ordinal.
type SortKey = (usize, u8, u32);

/// The entries of the report by item, each with its sort key (sorted only when the item reports are built).
type ItemEntries = BTreeMap<DefId, Vec<(SortKey, ReportEntry)>>;

/// What the report lists besides the runtime operations the compiler inserts for memory safety, the stack checks
/// and the `unsafe` contexts.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Contents {
    /// the operations the program writes explicitly (D141, D157; `--report=all`)
    pub explicit: bool,
    /// the checks of `assume` (D157), also without `explicit`: the editor marks them like the other runtime checks,
    /// since they may panic as well
    pub assumptions: bool,
    /// the integer operations whose checks remain (D-2026-12-17a; left out by `--no-arith-report`)
    pub arithmetic: bool,
    /// whether the arithmetic checks of a function are one group ([`Report::group_arithmetic`])
    pub group_arithmetic: bool,
}

impl Contents {
    /// Whether the report leaves out the operation `e`, which the program may write itself.
    fn hides(self, e: &Classified) -> bool {
        !self.explicit && written(e) && !(self.assumptions && assumed(e))
    }

    /// Whether the remaining operation `e` has an entry of its own: not the tests of an `assume`, which are part of
    /// its check, and not one the report leaves out ([`Contents::hides`]).
    fn lists(self, e: &Classified) -> bool {
        !matches!(e.info.role, SiteRole::AssumedTest(_)) && !self.hides(e)
    }
}

/// An `unsafe` context: an entry of kind *unsafe* that does not come from the instrumentation table.
pub(crate) struct SourceEntry {
    pub item: DefId,
    pub span: Span,
    /// what it is: `unsafe call to `f``, `unsafe block`
    pub operation: String,
    /// what the program assumes there about foreign functions ([`foreign_promises`])
    pub assumed: Vec<String>,
}

/// Builds the report of a program from what hybrid borrow checking found (`hbc`: the classified operations and the
/// stack checks), with the further entries that `contents` asks for. `bodies` are the bodies after hybrid borrow
/// checking (their calls attribute the operations of library functions to the program's calls; their integer
/// operations are the arithmetic checks).
pub fn build(
    program: &Program,
    typed: &Typed,
    hbc: &HbcOutput,
    bodies: &FxHashMap<DefId, Body>,
    contents: Contents,
) -> Report {
    let (table, stack_plan, explicit) = (&hbc.table, &hbc.stack, contents.explicit);
    let graph = CallGraph::new(program, typed, bodies);
    // (item) -> entries with their sort key
    let mut items: ItemEntries = BTreeMap::new();
    let mut summary = ReportSummary {
        mode: match table.mode {
            HbcMode::Full => "full".into(),
            HbcMode::Optimized => "optimized".into(),
        },
        instrumented: table.total(),
        locks: Some(table.locks).filter(|l| explicit && l.blocks > 0),
        ..Default::default()
    };
    add_table_entries(program, &graph, table, contents, &mut summary, &mut items);
    let unsafe_entry = SourceKind {
        code: 'U',
        kind: EntryKind::Unsafe,
        category: "unsafe",
        reason: "memory safety is assumed, not checked",
        why: "Why it is not checked: the programmer is responsible for the safety of this code (see 'Unsafe code and \
              FFI').",
    };
    summary.unsafe_contexts = add_source_entries(program, &mut items, unsafe_contexts(program, typed), &unsafe_entry);
    count_runtime_unsafe(program, typed, &mut summary);
    add_stack_entries(program, stack_plan, &mut summary, &mut items);
    // the checks of integer operations are no instrumentation sites: they are counted among the checks only
    if contents.arithmetic {
        for a in checked_operations::arithmetic_entries(program, typed, bodies, hbc) {
            // a check in a library function that the program does not call is none of the program
            if !checked_operations::is_own(program, a.item) && graph.reaching(a.item).is_empty() {
                continue;
            }
            summary.checks += 1;
            items.entry(a.item).or_default().push((a.key, a.entry));
        }
    }
    attribute_library_entries(&graph, &mut items);
    finish_entries(&graph, &mut summary, &mut items);
    let items = item_reports(program, items);
    summary.functions = items.len();
    let subsumed = subsumed_checks(program, table);
    summary.subsumed = subsumed.len();
    let solver_proven = solver_proofs(program, &hbc.solver_proofs);
    summary.solver_proven = solver_proven.len();
    summary.solver_proven_checks = solver_proven.iter().filter(|p| p.kind == SolverProofKind::Check).count();
    let locks = lock_blocks(program, table);
    let group_arithmetic = contents.group_arithmetic;
    let error_releases = Vec::new();
    Report { items, summary, group_arithmetic, stack: None, locks, subsumed, solver_proven, error_releases }
}

/// Adds the operations of the instrumentation table `table` that `contents` lists to `items` and counts them in
/// `summary`.
fn add_table_entries(
    program: &Program,
    graph: &CallGraph,
    table: &InstrTable,
    contents: Contents,
    summary: &mut ReportSummary,
    items: &mut ItemEntries,
) {
    let readers_of = Readers::new(table, contents);
    let registrations = Registrations::new(table);
    for e in &table.entries {
        // operations the program writes itself (D141, D157) are neither listed nor counted, unless asked for
        if contents.hides(e) {
            summary.instrumented -= 1;
            summary.explicit_bookkeeping += usize::from(hidden_bookkeeping(table, e));
            continue;
        }
        if table.disabled.contains(&e.info.id) {
            summary.disabled_cycle_checks += 1;
            continue;
        }
        if e.erased() {
            summary.eliminated += 1;
            continue;
        }
        let (readers, hidden_reader) = readers_of.of(e);
        // bookkeeping that only operations the program writes read exists only for them: hidden with them
        if readers.is_empty() && hidden_reader {
            summary.instrumented -= 1;
            summary.explicit_bookkeeping += usize::from(hidden_bookkeeping(table, e));
            continue;
        }
        if !contents.lists(e) {
            continue;
        }
        let entry = table_entry(program, graph, &registrations, e, &readers);
        count_entry(summary, entry.kind);
        let key = (e.info.origin.span.lo, e.info.id.kind.code() as u8, e.info.id.ordinal);
        items.entry(e.info.id.item).or_default().push((key, entry));
    }
}

/// Adds the stack checks of `stack_plan` to `items` and counts them in `summary`, together with the checks that
/// proven-bounded recursions eliminate.
fn add_stack_entries(program: &Program, stack_plan: &StackPlan, summary: &mut ReportSummary, items: &mut ItemEntries) {
    for (item, position, entry) in stack::entries(program, stack_plan) {
        summary.checks += 1;
        summary.stack_checks += 1;
        items.entry(item).or_default().push(((position, stack::CODE as u8, 0), entry));
    }
    // a function's stack check is a runtime operation like the others: a recursion proven bounded eliminates it
    // (a recursion bounded by the input replaces the checks of its functions by those before the calls entering it)
    let bounded = stack_plan.bounded.iter().map(|b| &b.funcs).chain(stack_plan.measured.iter().map(|m| &m.funcs));
    let proven: usize = bounded.map(Vec::len).sum();
    let needs = stack_plan.need_checks().count();
    summary.instrumented += stack_plan.checks.len() + needs + proven;
    summary.eliminated += proven;
}

/// Counts the checks of every entry by category and words the links of relocated operations (`graph` names a
/// copy as the alternative where one exists).
fn finish_entries(graph: &CallGraph, summary: &mut ReportSummary, items: &mut ItemEntries) {
    for e in items.values_mut().flatten().map(|(_, e)| e) {
        if matches!(e.kind, EntryKind::Check | EntryKind::AssumedCheck | EntryKind::InvariantCheck) {
            *summary.by_category.entry(e.category.clone()).or_default() += 1;
        }
        if !e.links_from.is_empty() {
            let copy = e.links_from.iter().find_map(|s| Some((s.clone(), graph.copy_alternative(s)?)));
            wording::relocation_links(e, copy);
        }
    }
}

/// The report entry of the operation `e` of the instrumentation table that the report lists; `readers` are the
/// listed operations that read it (for bookkeeping).
fn table_entry(
    program: &Program,
    graph: &CallGraph,
    registrations: &Registrations,
    e: &Classified,
    readers: &[InstrId],
) -> ReportEntry {
    let kind = e.info.id.kind;
    let module = def_module(program, e.info.id.item);
    let (file, line, col) = short_location(program, module, e.info.origin.span.lo);
    let reasons = residual_reasons(&e.verdict);
    // the analysis names the checks it found; the report names the reported operations that read them
    let reasons = match (readers, reasons.first()) {
        ([], _) | (_, None) => reasons,
        (_, Some(r)) => {
            let names: Vec<String> =
                readers.iter().map(|c| format!("{} in `{}`", instr_id(c), item_path(program, c.item))).collect();
            vec![Reason::new(r.kind, needed_by(&names))]
        }
    };
    let entry_kind = match e.info.role {
        SiteRole::Test => EntryKind::Test,
        _ if reasons.iter().any(|r| r.kind == ReasonKind::Removal) => EntryKind::InvariantCheck,
        _ => entry_kind(kind),
    };
    let operation = operation_text(&e.info.description);
    let views = registrations.of(&reasons, true);
    let id = instr_id(&e.info.id);
    let links_from = match kind {
        RtKind::RelocationCheck => {
            let origins: Vec<_> = reasons.iter().flat_map(|r| r.origins.iter().cloned()).collect();
            graph.link_sources(&origins, &id)
        }
        _ => Vec::new(),
    };
    ReportEntry {
        id,
        kind: entry_kind,
        category: e.info.category.to_string(),
        location: format!("{file}:{line}:{col}"),
        message: wording::message(entry_kind, Some(kind), &operation, &reasons),
        explanation: wording::explanation(entry_kind, kind, &operation, &reasons),
        checks: wording::checks(kind, &operation, &reasons),
        reasons: wording::reasons(&reasons),
        unproven: wording::unproven(kind, &reasons),
        hints: match entry_kind {
            EntryKind::Test => vec![TEST_HINT.to_string()],
            _ => wording::hints(kind, &operation, &reasons, &views.bindings),
        },
        operation,
        observed_by: readers.iter().map(|o| check_ref(program, o)).collect(),
        rt: Some(kind),
        site: (module, e.info.origin.span),
        related: [e.info.related.clone(), views.labels].concat(),
        fixes: insertions(&reasons).into_iter().map(|i| entry_fix(program, module, i)).collect(),
        inside: None,
        called_at: Vec::new(),
        links_from,
        in_loop_copy: false,
    }
}

/// Counts an entry of kind `kind` in the summary.
fn count_entry(summary: &mut ReportSummary, kind: EntryKind) {
    match kind {
        EntryKind::Check => summary.checks += 1,
        EntryKind::InvariantCheck => {
            summary.checks += 1;
            summary.invariant += 1;
        }
        EntryKind::AssumedCheck => {
            summary.checks += 1;
            summary.assumed += 1;
        }
        EntryKind::Blocking => summary.blocking += 1,
        EntryKind::Test => summary.tests += 1,
        _ => summary.bookkeeping += 1,
    }
}

/// The reports of the items with entries, in the order of their declarations; the entries of each item sorted by
/// their keys.
fn item_reports(program: &Program, items: ItemEntries) -> Vec<ItemReport> {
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
    out.into_iter().map(|(_, r)| r).collect()
}

/// Lists the entries of library functions that the program's own code reaches (except bookkeeping, which is shown
/// with the checks that need it) at the outermost calls from the program's code that reach them: in the function
/// with the first such call, at that call, with the library location as `inside` (see [`attribution`]).
fn attribute_library_entries(graph: &CallGraph, items: &mut ItemEntries) {
    let library: Vec<DefId> = items.keys().copied().filter(|f| graph.is_library(*f)).collect();
    for f in library {
        let mut kept = Vec::new();
        for (key, e) in items.remove(&f).unwrap_or_default() {
            let calls = if e.kind == EntryKind::Bookkeeping { Vec::new() } else { graph.reaching(f) };
            match calls.first() {
                Some(first) => {
                    let key = (first.span.lo, key.1, key.2);
                    items.entry(first.caller).or_default().push((key, at_calls(graph, f, e, &calls)));
                }
                None => kept.push((key, e)),
            }
        }
        if !kept.is_empty() {
            items.insert(f, kept);
        }
    }
}

/// The entry `e` of the library function `f`, listed at the program's `calls` that reach it (at least one).
fn at_calls(graph: &CallGraph, f: DefId, mut e: ReportEntry, calls: &[Call]) -> ReportEntry {
    let library = graph.item(f);
    let what = format!("{} {}", what_entry(&e), e.id);
    let label = |c: &Call| match (c.destroys, c.callee == f) {
        (true, _) => format!("destroys a value whose destructor `{}` runs the {what}", graph.item(c.callee)),
        (false, true) => format!("calls `{library}`, which runs the {what}"),
        (false, false) => format!("calls `{}`, which reaches the {what} in `{library}`", graph.item(c.callee)),
    };
    e.called_at = calls.iter().map(|c| graph.site(c.caller, c.span, label(c))).collect();
    e.inside = Some(LibrarySite { item: library, location: e.location.clone(), site: e.site });
    e.location = e.called_at[0].location.clone();
    e.site = e.called_at[0].site;
    // the quick fixes would edit the library, and so would the hints for an integer operation
    e.fixes.clear();
    if e.category == checked_operations::CATEGORY {
        e.hints = vec![graph.library_hint(f)];
    }
    e
}

/// The checks erased by subsumption, each with the check that subsumes it, in source order.
fn subsumed_checks(program: &Program, table: &InstrTable) -> Vec<SubsumedCheck> {
    let span = |id: &InstrId| table.entries.iter().find(|e| e.info.id == *id).map_or(0, |e| e.info.origin.span.lo);
    let location = |id: &InstrId| {
        let (file, line, col) = short_location(program, def_module(program, id.item), span(id));
        format!("{file}:{line}:{col}")
    };
    let mut erased: Vec<(&InstrId, &InstrId)> = table.subsumed.iter().collect();
    erased.sort_by_key(|(id, _)| (id.item, span(id), **id));
    erased
        .into_iter()
        .map(|(id, by)| SubsumedCheck {
            item: item_path(program, id.item),
            id: instr_id(id),
            location: location(id),
            by: instr_id(by),
            by_location: location(by),
        })
        .collect()
}

/// The conditions and checks proven by the solver, in the order of their functions and positions.
fn solver_proofs(program: &Program, proofs: &[SolverProof]) -> Vec<ReportSolverProof> {
    let mut proofs: Vec<&SolverProof> = proofs.iter().collect();
    proofs.sort_by_key(|p| (p.item, p.span.lo));
    let entry = |p: &SolverProof| {
        let (file, line, col) = short_location(program, def_module(program, p.item), p.span.lo);
        ReportSolverProof {
            item: item_path(program, p.item),
            location: format!("{file}:{line}:{col}"),
            condition: p.subject.clone(),
            kind: p.kind,
        }
    };
    proofs.into_iter().map(entry).collect()
}

/// The `lock` blocks on shared-mutable storage with their lowering, in the order of their acquisitions.
fn lock_blocks(program: &Program, table: &InstrTable) -> Vec<ReportLock> {
    let span = |id: InstrId| table.entries.iter().find(|e| e.info.id == id).map(|e| e.info.origin.span.lo);
    let block = |b: &LockBlock| {
        let (file, line, col) = short_location(program, def_module(program, b.id.item), span(b.id).unwrap_or(0));
        let targets = b.targets.iter().map(|(t, l)| ReportLockTarget { target: t.clone(), lowering: *l });
        ReportLock {
            item: item_path(program, b.id.item),
            location: format!("{file}:{line}:{col}"),
            lowering: b.cost(),
            targets: targets.collect(),
        }
    };
    table.lock_blocks.iter().map(block).collect()
}

/// The JSON entries of the values given up by error-path destructors at error exits (`releases`, from drop
/// elaboration).
pub fn error_releases(program: &Program, releases: &[ErrorRelease]) -> Vec<ReportErrorRelease> {
    let entry = |r: &ErrorRelease| {
        let (file, line, col) = short_location(program, r.module, r.span.lo);
        ReportErrorRelease {
            item: item_path(program, r.item),
            location: format!("{file}:{line}:{col}"),
            value: r.value.clone(),
            destructor: r.destructor.clone(),
            call: r.call(),
        }
    };
    releases.iter().map(entry).collect()
}

/// Whether the program writes the operation `e` itself, so that the report lists it only on request: the locks and
/// views of `lock` blocks and match arms (D141), and the check of an `assume` with the tests in its condition (D157).
fn written(e: &Classified) -> bool {
    matches!(e.info.role, SiteRole::Explicit | SiteRole::AssumedTest(_)) || e.info.id.kind == RtKind::Assumption
}

/// Whether `e`, an operation the report leaves out because the program writes it or only such operations read it,
/// is bookkeeping that remains at run time: the summary still counts it (`explicit_bookkeeping`), since its cost
/// is that of any other bookkeeping.
fn hidden_bookkeeping(table: &InstrTable, e: &Classified) -> bool {
    !e.erased() && !table.disabled.contains(&e.info.id) && entry_kind(e.info.id.kind) == EntryKind::Bookkeeping
}

/// Whether `e` belongs to an `assume`: its check or a test in its condition.
fn assumed(e: &Classified) -> bool {
    matches!(e.info.role, SiteRole::AssumedTest(_)) || e.info.id.kind == RtKind::Assumption
}

/// The reported operations that read at run time what a bookkeeping operation maintains (D133).
struct Readers<'t> {
    by_id: FxHashMap<InstrId, &'t Classified>,
    contents: Contents,
    mode: HbcMode,
}

impl<'t> Readers<'t> {
    fn new(table: &'t InstrTable, contents: Contents) -> Readers<'t> {
        Readers { by_id: table.entries.iter().map(|e| (e.info.id, e)).collect(), contents, mode: table.mode }
    }

    /// The reported operations among the observers of `e` (the checks and tests the analysis found to read what `e`
    /// maintains), in order and without duplicates, and whether an operation the program writes itself and the
    /// report does not list reads it too. The test of a memory predicate in an `assume` is part of the
    /// assumption's check, which reads the bookkeeping in its place; an observer without an entry of its own is
    /// followed to the operation it belongs to in the same way. Every remaining bookkeeping operation with
    /// observers in optimized mode has a reader (possibly an unlisted one): otherwise nothing would read it and it
    /// would have been erased.
    fn of(&self, e: &Classified) -> (Vec<InstrId>, bool) {
        let mut out: Vec<InstrId> = Vec::new();
        let mut unlisted_reader = false;
        for o in &e.observers {
            let mut cur = self.by_id.get(o).copied();
            while let Some(c) = cur {
                if c.erased() {
                    break;
                }
                if self.contents.hides(c) {
                    unlisted_reader = true;
                    break;
                }
                if self.contents.lists(c) {
                    if !out.contains(&c.info.id) {
                        out.push(c.info.id);
                    }
                    break;
                }
                cur = match c.info.role {
                    SiteRole::AssumedTest(s) => self.by_id.get(&s).copied(),
                    _ => None,
                };
            }
        }
        debug_assert!(
            e.observers.is_empty() || !out.is_empty() || unlisted_reader || self.mode == HbcMode::Full,
            "the bookkeeping operation {:?} remains, but no reported operation reads it (observers {:?})",
            e.info.id,
            e.observers
        );
        (out, unlisted_reader)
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

/// One note per check of `report` (and per operation that belongs to no check) except the `unsafe` contexts, at its
/// site: what is checked, why it is needed, why the compiler could not prove it and how to remove it, with the
/// bookkeeping the check needs as labelled locations (the report as diagnostics, shown by editors). A check inside a
/// library function has a note at every call that reaches it. An operation in a loop that is compiled twice has
/// one note ([`ReportEntry::in_loop_copy`]).
pub fn residual_diags(report: &Report) -> Vec<Diag> {
    let groups = groups::groups(report);
    let notes = groups.iter().filter(|g| g.head.kind != EntryKind::Unsafe && !g.head.in_loop_copy);
    notes.flat_map(call_notes).collect()
}

/// The note on the group `g`, or one at each call if several calls reach its check inside a library function.
fn call_notes(g: &groups::Group) -> Vec<Diag> {
    if g.head.called_at.len() < 2 {
        return vec![group_note(g)];
    }
    let note = |call: &SourceSite| {
        let head = ReportEntry { site: call.site, called_at: vec![call.clone()], ..g.head.clone() };
        group_note(&groups::Group { head: &head, ..g.clone() })
    };
    g.head.called_at.iter().map(note).collect()
}

/// The note on the group `g`: its head entry with its explanation, the related locations of the operation, one
/// label per bookkeeping operation the check needs and, for an operation of a library function listed at the
/// program's calls, the further calls and the operation in the library; for a relocation check, where the links that
/// may point into the elements come from.
pub(super) fn group_note(g: &groups::Group) -> Diag {
    let e = g.head;
    let (module, span) = e.site;
    let d = Diag::new(Severity::Note, module, span, headline(e, g.item)).with_primary_first();
    let d = e.called_at.iter().skip(1).fold(d, |d, c| d.label(c.site.0, c.site.1, c.what.clone()));
    let d = e.links_from.iter().fold(d, |d, c| d.label(c.site.0, c.site.1, c.what.clone()));
    // the related locations are in the module of the operation itself
    let (operation_module, d) = match &e.inside {
        Some(l) => (l.site.0, d.label(l.site.0, l.site.1, format!("the {}: {}", what_entry(e), e.operation))),
        None => (module, d),
    };
    let d = e.related.iter().fold(d, |d, (s, m)| d.label(operation_module, *s, m.clone()));
    let further = |a: &ReportEntry| format!("arithmetic check {}: {}", a.id, a.message);
    let d = g.arithmetic.iter().fold(d, |d, a| d.label(a.site.0, a.site.1, further(a)));
    let label = |item: &str, b: &ReportEntry| format!("{} ({})", wording::purpose(b, e), entry_ref(item, g.item, b));
    let d = g.bookkeeping.iter().fold(d, |d, (item, b)| d.label(b.site.0, b.site.1, label(item, b)));
    let d = e.explanation.iter().fold(d, |d, n| d.note(n.clone()));
    let d = e.hints.iter().fold(d, |d, h| d.note(wording::how_to_remove(h)));
    let d = if g.arithmetic.is_empty() { d } else { d.note(ARITHMETIC_DETAILS) };
    with_fixes(d, e)
}

/// `d` with the quick fixes of the entry `e`.
fn with_fixes(d: Diag, e: &ReportEntry) -> Diag {
    e.fixes.iter().fold(d, |d, f| d.fix(Fix::replace(f.title.clone(), f.span(), f.insert.clone())))
}

/// The line after the further arithmetic checks of a group.
const ARITHMETIC_DETAILS: &str = "Details of the further arithmetic checks: --report=all";

/// The insertions of the remedies among `reasons` (quick fixes).
fn insertions(reasons: &[Reason]) -> Vec<Insertion> {
    reasons.iter().filter_map(|r| r.remedy.as_ref()?.insertion.clone()).collect()
}

/// The quick fix of an entry for an insertion into `module`, with its location.
fn entry_fix(program: &Program, module: ModuleId, i: Insertion) -> EntryFix {
    let (file, line, col) = short_location(program, module, i.at);
    let location = format!("{file}:{line}:{col}");
    EntryFix { title: i.title, location, at: i.at, insert: i.text, replaced: i.replaced }
}

/// The quick fix of an insertion.
fn quick_fix(i: &Insertion) -> Fix {
    Fix::replace(i.title.clone(), i.span(), i.text.clone())
}

/// The headline of the entry `e` of `item`: "runtime check L0001 in `List::pop`: overwriting `prev.next` destroys
/// the `Node` it holds, and the compiler cannot prove that no link still points into it".
pub(super) fn headline(e: &ReportEntry, item: &str) -> String {
    let what = match e.kind {
        EntryKind::Check | EntryKind::AssumedCheck | EntryKind::InvariantCheck => "runtime check",
        EntryKind::Test => "runtime test",
        EntryKind::Bookkeeping => "bookkeeping",
        EntryKind::Blocking => "blocking operation",
        EntryKind::Unsafe => "unsafe context",
    };
    match &e.inside {
        Some(l) => format!("{what} {} in `{}` (called from {}): {}", e.id, l.item, callers(e), e.message),
        None => format!("{what} {} in `{item}`: {}", e.id, e.message),
    }
}

/// "`fib`", "`fib` and `main`": the functions of the program whose calls reach the entry `e` of a library function.
fn callers(e: &ReportEntry) -> String {
    let mut names: Vec<String> = Vec::new();
    for c in &e.called_at {
        let name = format!("`{}`", c.item);
        if !names.contains(&name) {
            names.push(name);
        }
    }
    match names.split_last() {
        Some((last, [])) => last.clone(),
        Some((last, rest)) => format!("{} and {last}", rest.join(", ")),
        None => String::new(),
    }
}

/// The id of the entry `e` of `item` as seen from an entry of `from`: `l0001`, or "l0001 in `f`" in another item.
pub(super) fn entry_ref(item: &str, from: &str, e: &ReportEntry) -> String {
    if item == from { e.id.clone() } else { format!("{} in `{item}`", e.id) }
}

/// The label of the entry `e` at its site: what [`what_entry`] says, and for an operation of a library function
/// listed at a call, that it is inside that function ("relocation check inside `Map::insert`").
pub(super) fn site_label(e: &ReportEntry) -> String {
    match &e.inside {
        Some(l) => format!("{} inside `{}`", what_entry(e), l.item),
        None => what_entry(e),
    }
}

/// "lifetime check", "access bookkeeping", "blocking operation": the category and kind of the entry `e`.
pub(super) fn what_entry(e: &ReportEntry) -> String {
    match e.kind.name() {
        kind if kind == e.category => format!("{kind} operation"),
        kind => format!("{} {kind}", e.category),
    }
}

/// A diagnostic with message `msg` at the site of the residual entry `e`, with the locations of the views it
/// conflicts with as labels (of the `registrations` of the program) and its explanation and hints as notes.
fn entry_diag(program: &Program, views: &Registrations, e: &Classified, severity: Severity, msg: String) -> Diag {
    let module = def_module(program, e.info.id.item);
    let reasons = residual_reasons(&e.verdict);
    let views = views.of(&reasons, false);
    let kind = e.info.id.kind;
    let d = Diag::new(severity, module, e.info.origin.span, msg);
    let d = views.labels.into_iter().fold(d, |d, (s, m)| d.label(module, s, m));
    let operation = operation_text(&e.info.description);
    let d = wording::explanation(entry_kind(kind), kind, &operation, &reasons).into_iter().fold(d, Diag::note);
    let d = wording::hints(kind, &operation, &reasons, &views.bindings).into_iter().fold(d, |d, h| d.hint(h));
    insertions(&reasons).iter().fold(d, |d, f| d.fix(quick_fix(f)))
}

/// `check` as an item path and report id.
fn check_ref(program: &Program, check: &InstrId) -> CheckRef {
    CheckRef { item: item_path(program, check.item), check: instr_id(check) }
}

/// The reasons why an operation with verdict `verdict` remains.
pub(super) fn residual_reasons(verdict: &Verdict) -> Vec<Reason> {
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
    /// the explanation of the entries, as a sentence
    why: &'static str,
}

/// Adds the `entries` as report entries of kind `what` to their items (numbered per item in source order); returns
/// their number.
fn add_source_entries(
    program: &Program,
    items: &mut ItemEntries,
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
            message: wording::message(what.kind, None, &a.operation, &[]),
            explanation: iter::once(what.why.into()).chain(a.assumed).collect(),
            operation: a.operation,
            checks: None,
            reasons: vec![what.reason.into()],
            unproven: Vec::new(),
            hints: Vec::new(),
            observed_by: Vec::new(),
            rt: None,
            site: (module, a.span),
            related: Vec::new(),
            fixes: Vec::new(),
            inside: None,
            called_at: Vec::new(),
            links_from: Vec::new(),
            in_loop_copy: false,
        };
        items.entry(a.item).or_default().push(((a.span.lo, what.code as u8, *n), entry));
    }
    count
}

/// Whose bodies a pass over the bodies visits: the program's own, or those of the runtime layer `rt`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BodyOwner {
    /// the program outside of liboof (whose unsafe code is trusted, not listed)
    Program,
    /// the runtime written in oof (D-2026-12-22j), whose unsafe code is counted in the summary
    Runtime,
}

/// The bodies of `owner` that the program compiles: functions and initializers of globals.
fn bodies<'t>(
    program: &'t Program,
    typed: &'t Typed,
    owner: BodyOwner,
) -> impl Iterator<Item = (&'t DefId, &'t hir::Body)> {
    let all = typed.bodies.iter().chain(typed.statics.iter().map(|(d, (_, b))| (d, b)));
    all.filter(move |(d, _)| match owner {
        BodyOwner::Program => !program.module(def_module(program, **d)).is_library(),
        BodyOwner::Runtime => in_runtime(program, **d),
    })
}

/// Counts the `unsafe` contexts of the runtime functions the program compiles, and those functions, into the
/// summary: the runtime's unchecked code is trusted like the rest of liboof but stays visible (D-2026-12-22j). Its
/// code has no checks: the runtime layer is always compiled in `@static(all)` mode.
fn count_runtime_unsafe(program: &Program, typed: &Typed, summary: &mut ReportSummary) {
    let contexts = unsafe_contexts_of(program, typed, BodyOwner::Runtime);
    summary.runtime_unsafe = contexts.len();
    summary.runtime_functions = typed.bodies.keys().filter(|d| in_runtime(program, **d)).count();
}

/// The `unsafe` contexts of the program's own bodies (outermost ones only).
pub(crate) fn unsafe_contexts(program: &Program, typed: &Typed) -> Vec<SourceEntry> {
    unsafe_contexts_of(program, typed, BodyOwner::Program)
}

/// The `unsafe` contexts of the bodies of `owner` (outermost ones only).
fn unsafe_contexts_of(program: &Program, typed: &Typed, owner: BodyOwner) -> Vec<SourceEntry> {
    let mut out = Vec::new();
    for (def, body) in bodies(program, typed, owner) {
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
            let assumed = foreign_promises::assumed_in(program, typed, (*def, body), *span);
            out.push(SourceEntry { item: *def, span: *span, operation, assumed });
        }
    }
    out
}

/// The summary of the report as one line (the [summary](text::summary) of the text report): printed after every
/// build unless the text report, which ends with it, is printed.
pub fn summary_line(report: &Report) -> String {
    format!("hbc: {}", text::summary(&report.summary).trim_end())
}
