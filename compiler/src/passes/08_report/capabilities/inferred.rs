//! The capabilities the compiler infers for every function, declared or not ([`Inferred`]): what the language server
//! shows on hover and as inlay hints. Nothing is analysed here: the effect capabilities are read from the capability
//! check ([`super::with_checks`]), `@pure` from the purity check (`Typed::pure_fns` and the functions with side
//! effects it found) and halting from the termination inference. A capability a function lacks comes with the first
//! reason, in one line: "`a / b`: a division by zero (or an overflow) is not excluded (line 2)", or the call that
//! passes the lack on ("calls `parse` (line 4), which may panic").

use super::Check;
use super::purity;
use crate::datastructures::capabilities::{Capability, Evidence, Halting, Inferred};
use crate::datastructures::ir::mir::{Body, Callee, TerminatorKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, DefKind};
use crate::datastructures::types::sigs::Typed;
use crate::passes::hbc::HbcOutput;
use crate::passes::hbc::call_summaries::{self, Cause, Summary};
use crate::passes::hbc::summaries::callees;
use crate::passes::hbc::types::TypeRel;
use crate::passes::report::termination::EditorView;
use crate::passes::resolver::Program;
use crate::utils::fx_hash::FxHashMap;
use crate::utils::items::{def_module, item_path, location};

/// The longest code snippet a reason quotes, in characters; longer sites are named by what they are only.
const MAX_SNIPPET: usize = 40;

/// The code of a program after hybrid borrow checking, with what the checks found that the inference reads.
pub(crate) struct Checked<'c> {
    pub program: &'c Program,
    /// the monomorphized program, with [`Typed::pure_fns`] filled in by the purity check
    pub typed: &'c Typed,
    /// the final bodies
    pub bodies: &'c FxHashMap<DefId, Body>,
    pub hbc: &'c HbcOutput,
    /// the functions with side effects, with why (`purity::Purity::impure`)
    pub impure: &'c Summary<()>,
}

/// What the compiler infers for each function of the program (not for lambdas and the initializers of globals),
/// with what the termination inference proves of each (a function without an entry in [`EditorView::halting`] is
/// taken to halt).
pub(crate) fn infer(code: &Checked, termination: &EditorView) -> FxHashMap<DefId, Inferred> {
    let Checked { program, typed, bodies, hbc, impure } = *code;
    let mut proven_checks: FxHashMap<DefId, usize> = FxHashMap::default();
    for site in hbc.table.entries.iter().filter(|e| e.erased() && e.info.id.kind.is_check()) {
        *proven_checks.entry(site.info.id.item).or_default() += 1;
    }
    let side_effects = purity::reasons(program, typed, bodies, impure);
    super::with_checks(program, typed, bodies, hbc, |checks| {
        let named = |f: &&DefId| matches!(program.def(**f).kind, DefKind::Fn | DefKind::AssocFn);
        let functions = bodies.keys().filter(named);
        let infer = |f: DefId| {
            let mut lacks: Vec<(Capability, String)> =
                checks.iter().filter_map(|c| Some((c.cap, c.lack(f)?))).collect();
            lacks.extend(side_effects.get(&f).map(|why| (Capability::Pure, why.clone())));
            lacks.sort_by_key(|(cap, _)| *cap);
            let halting = termination.halting.get(&f).cloned().unwrap_or(Halting::Proven);
            let evidence = Evidence {
                loops: termination.loops.get(&f).copied().unwrap_or(0),
                proven_checks: proven_checks.get(&f).copied().unwrap_or(0),
                ..checks.first().map_or_else(Evidence::default, |c| calls(program, c.rel, &bodies[&f]))
            };
            Inferred { lacks, halting, evidence }
        };
        functions.map(|f| (*f, infer(*f))).collect()
    })
}

/// The calls of `body`, as the [`Evidence`] names them.
fn calls(program: &Program, rel: &TypeRel, body: &Body) -> Evidence {
    let callees = callees(rel, body);
    let named = callees.iter().flatten().filter(|g| **g != body.owner);
    let mut calls: Vec<String> = named.map(|g| item_path(program, *g)).collect();
    calls.sort();
    calls.dedup();
    let built_in = |callee: &Callee| matches!(callee, Callee::Intrinsic { .. } | Callee::Spawn(_));
    let terminators = body.blocks.iter().map(|bb| &bb.terminator.kind);
    let built_in = terminators.into_iter().any(|t| matches!(t, TerminatorKind::Call { callee, .. } if built_in(callee)));
    Evidence {
        calls,
        other_calls: built_in || callees.contains(&None),
        recursive: callees.contains(&Some(body.owner)),
        ..Evidence::default()
    }
}

impl Check<'_> {
    /// Why `f` breaks the capability, if it does.
    fn lack(&self, f: DefId) -> Option<String> {
        let cause = self.summary.get(&f)?.get(&())?;
        let site = |span: Span| self.own(f).find(|s| s.span == span);
        let here = |span: Span| site(span).map_or_else(|| self.cap.violation().to_string(), |s| s.what.clone());
        Some(reason(self.program, f, *cause, &here, self.cap.violation()))
    }
}

/// The reason `cause` of the function `f`, in one line: the site itself, with its code if that is short
/// (`here` says what the site at a span is), or the call through which `f` is reached by it, ending in
/// "which {which}". Each with the line in the module of `f`.
pub(crate) fn reason(program: &Program, f: DefId, cause: Cause, here: &dyn Fn(Span) -> String, which: &str) -> String {
    let module = def_module(program, f);
    let line = |span: Span| location(program, module, span.lo).1;
    match cause {
        Cause::Here(span) => {
            let what = here(span);
            // the code, unless the text names it already
            match snippet(program, f, span).filter(|code| !what.contains(&format!("`{code}`"))) {
                Some(code) => format!("`{code}`: {what} (line {})", line(span)),
                None => format!("{what} (line {})", line(span)),
            }
        }
        Cause::Calls(span, g) => {
            let runs = call_summaries::runs(program, g);
            format!("{runs} `{}` (line {}), which {which}", item_path(program, g), line(span))
        }
    }
}

/// The code at `span` in the module of `f`, if it is on one line and short.
fn snippet(program: &Program, f: DefId, span: Span) -> Option<String> {
    let source = &program.modules.get(def_module(program, f).0 as usize)?.source;
    let code = source.get(span.lo..span.hi)?.trim();
    let short = !code.is_empty() && !code.contains('\n') && code.chars().count() <= MAX_SNIPPET;
    short.then(|| code.to_string())
}
