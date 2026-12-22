//! The capabilities the compiler infers for every function, declared or not ([`Inferred`]): what the language server
//! shows on hover and as inlay hints. Nothing is analysed here: the effect capabilities are read from the capability
//! check ([`super::with_checks`]), `@pure` from the purity check (`Typed::pure_fns` and the functions with side
//! effects it found) and halting from the termination inference. A capability a function lacks comes with the first
//! reason, in one line: "`a / b`: a division by zero (or an overflow) is not excluded (line 2)", or the call that
//! passes the lack on ("calls `parse` (line 4), which may panic").

use super::Check;
use super::purity;
use crate::datastructures::capabilities::{Capability, Halting, Inferred};
use crate::datastructures::ir::mir::Body;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, DefKind};
use crate::datastructures::types::sigs::Typed;
use crate::passes::hbc::HbcOutput;
use crate::passes::hbc::call_summaries::{self, Cause, Summary};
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
/// with `halting`, what the termination inference proves of each (`termination::EditorView::halting`; a function
/// without an entry is taken to halt).
pub(crate) fn infer(code: &Checked, halting: &FxHashMap<DefId, Halting>) -> FxHashMap<DefId, Inferred> {
    let Checked { program, typed, bodies, hbc, impure } = *code;
    let side_effects = purity::reasons(program, typed, bodies, impure);
    super::with_checks(program, typed, bodies, hbc, |checks| {
        let named = |f: &&DefId| matches!(program.def(**f).kind, DefKind::Fn | DefKind::AssocFn);
        let functions = bodies.keys().filter(named);
        let infer = |f: DefId| {
            let mut lacks: Vec<(Capability, String)> =
                checks.iter().filter_map(|c| Some((c.cap, c.lack(f)?))).collect();
            lacks.extend(side_effects.get(&f).map(|why| (Capability::Pure, why.clone())));
            lacks.sort_by_key(|(cap, _)| *cap);
            Inferred { lacks, halting: halting.get(&f).cloned().unwrap_or(Halting::Proven) }
        };
        functions.map(|f| (*f, infer(*f))).collect()
    })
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
