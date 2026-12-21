//! What the language server shows of the termination inference: the advice (as notes in the editor) and, on hover
//! over a function that halts only once its inputs arrive, why: the wait for input it makes, or the call that leads
//! to one.

use super::{Inferred, Kind, Strictness};
use crate::datastructures::ir::mir::Body;
use crate::datastructures::stack::StackPlan;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::Typed;
use crate::passes::hbc::call_summaries::Cause;
use crate::passes::hbc::sorted_defs;
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;
use crate::utils::fx_hash::FxHashMap;

/// The termination inference as the editor shows it.
pub struct EditorView {
    /// the advice on the functions of the program ([`super::advice`])
    pub advice: Vec<Diag>,
    /// for each function that halts only once its inputs arrive, why, as hover shows it
    pub given_input: FxHashMap<DefId, String>,
}

/// Runs the inference once for the editor.
pub fn editor(
    program: &Program,
    typed: &Typed,
    code: (&FxHashMap<DefId, Body>, &StackPlan),
    assumptions: super::Assumptions,
) -> EditorView {
    Inferred::with(program, typed, code, assumptions, |inferred| EditorView {
        advice: inferred.advice(),
        given_input: inferred.given_input(),
    })
}

impl Inferred<'_> {
    /// Why each function that is proven to halt only once its inputs arrive waits for input: its own call of a
    /// function declared `@halts(input)`, or the first call of a function that waits for input.
    fn given_input(&self) -> FxHashMap<DefId, String> {
        let waits = |f: &DefId| !self.result.proven(*f) && self.result.proven_at(*f, Strictness::GivenInput);
        let reason = |f: DefId| -> Option<String> {
            let text = match self.result.unproven.get(&f)?.get(&())? {
                Cause::Here(span) => {
                    let site = self.result.own(f).iter().find(|s| s.span == *span && s.kind == Kind::InputWait)?;
                    let callee = self.name(site.callee?);
                    format!("it calls `{callee}` here ({}), which is declared `@halts(input)`", self.place(f, *span))
                }
                Cause::Calls(span, g) => {
                    format!("it calls `{}` here ({}), which waits for input", self.name(*g), self.place(f, *span))
                }
            };
            Some(format!("once its inputs arrive: {text}"))
        };
        sorted_defs(self.bodies).into_iter().filter(waits).filter_map(|f| Some((f, reason(f)?))).collect()
    }
}
