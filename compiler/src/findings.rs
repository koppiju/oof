//! What the compiler found out about a program without errors that does not stop it: the operations for which a runtime
//! check remains, the loops and recursions it cannot prove to end, the attributes it infers for the functions, and the
//! values that error exits give up. The language server shows them; for a program with errors they are found for its
//! intact functions ([`crate::despite_errors`]).

use crate::datastructures::capabilities::Inferred;
use crate::datastructures::instrumentation::Report;
use crate::datastructures::ir::mir::ErrorRelease;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::sigs::Typed;
use crate::driver::Options;
use crate::passes::hbc::HbcOutput;
use crate::passes::hbc::call_summaries::Summary;
use crate::passes::mir_build::MirOutput;
use crate::passes::report::termination::LockWait;
use crate::passes::report::{self, capabilities};
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;
use crate::utils::fx_hash::FxHashMap;

/// The findings of [`Findings::of`].
#[derive(Debug, Default)]
pub struct Findings {
    /// the runtime operations that remain
    pub report: Report,
    /// one note per slice whose bounds are checked at run time, and the advice on what is not proven to end
    pub further: Vec<Diag>,
    /// the waits for locks among `further`, with the functions they wait for
    pub lock_waits: Vec<LockWait>,
    /// the capabilities inferred for each function, declared or not (generic functions have none: their instances
    /// are checked)
    pub inferred: FxHashMap<DefId, Inferred>,
    /// the values given up by error-path destructors at error exits
    pub error_releases: Vec<ErrorRelease>,
    /// where a check stays only because the solver is not available ([`HbcOutput::undecided`])
    undecided: Vec<(ModuleId, Span)>,
}

impl Findings {
    /// The findings in the program after hybrid borrow checking (`impure`: its functions with side effects);
    /// `contents`: what the report lists.
    pub(crate) fn of(
        program: &Program,
        typed: &Typed,
        (mir, hbc, impure): (MirOutput, &HbcOutput, &Summary<()>),
        contents: report::Contents,
        options: Options,
    ) -> Findings {
        let report = report::build(program, typed, hbc, &mir.bodies, contents);
        let mut further = report::checked_operations::slice_notes(program, typed, &mir.bodies, hbc);
        // the advice on what is not proven to halt (D-2026-12-13b)
        let code = (&mir.bodies, &hbc.stack);
        let termination = report::termination::editor(program, typed, code, options.termination_assumptions());
        let checked = capabilities::inferred::Checked { program, typed, bodies: &mir.bodies, hbc, impure };
        let inferred = capabilities::inferred::infer(&checked, &termination);
        further.extend(termination.advice);
        Findings {
            report,
            further,
            lock_waits: termination.lock_waits,
            inferred,
            error_releases: mir.error_releases,
            undecided: hbc.undecided.clone(),
        }
    }

    /// The notes at the runtime operations that remain and the further advice.
    pub fn advice(self) -> Vec<Diag> {
        let mut out = report::residual_diags(&self.report);
        out.extend(self.further);
        out.iter_mut().for_each(|d| d.settle_undecided(&self.undecided));
        out
    }
}
