//! The C `main` of a probe executable (the test runs of preconditions, `passes::report::probe`): it hands two
//! generated functions to the probe runner of the runtime (`runtime/oofrt_probe.c`), which reads the inputs
//! from the command line and runs them in child processes. A program built for testing hands the cases of its
//! parameterized tests to the same runner (`test_main.rs`).
//!
//! `oof_probe_setup` sets the program up like its `main` would (entry hooks, globals, the globals of the main thread);
//! the runner calls it once, before the first child starts (for test cases: in every child). `oof_probe_call` calls
//! a probe, by its index, with an input converted to its parameter types. The globals are never destroyed: the
//! children exit after their calls.

use std::fmt::Write as _;

use super::Cx;
use super::c_compiler::PROBE_MAIN;
use super::globals::{FLOAT_MODE, GLOBALS_SETUP};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};

impl Cx<'_> {
    /// The functions `oof_probe_setup` and `oof_probe_call` and the C `main` that passes them to the runner;
    /// `hooks` are the entry hooks to run in the setup.
    pub(super) fn probe_main(&mut self, hooks: &[DefId]) -> String {
        let prelude = self.runner_prelude(hooks);
        let mut cases = String::new();
        for (i, probe) in self.probes.clone().into_iter().enumerate() {
            let call = self.runner_call(probe, 0);
            let _ = write!(cases, "\n        case {i}: (void){call}; break;");
        }
        format!(
            "{prelude}\
             static void oof_probe_call(uint32_t probe, const uint64_t *args) {{\n    (void)args;\n    \
             switch (probe) {{{cases}\n        default: break;\n    }}\n}}\n\n\
             int main(int argc, char **argv) {{\n    \
             return {PROBE_MAIN}(argc, argv, oof_probe_setup, oof_probe_call, 0);\n}}\n"
        )
    }

    /// The declaration of the runner's entry and the function `oof_probe_setup`, which runs the entry `hooks` and
    /// initializes the globals.
    pub(super) fn runner_prelude(&mut self, hooks: &[DefId]) -> String {
        let (setup, _) = self.hook_calls(hooks);
        format!(
            "int {PROBE_MAIN}(int argc, char **argv, void (*setup)(int, char **), \
             void (*call)(uint32_t, const uint64_t *), int fresh);\n\n\
             static void oof_probe_setup(int argc, char **argv) {{\n    (void)argc;\n    (void)argv;\n    {FLOAT_MODE}{setup}\n    \
             {GLOBALS_SETUP}\n}}\n\n"
        )
    }

    /// The call of `f` with the input words `args[first..]` converted to its parameter types.
    pub(super) fn runner_call(&mut self, f: DefId, first: usize) -> String {
        let name = self.fn_name(f);
        let body = &self.bodies[&f];
        let tys: Vec<_> = body.args().map(|a| body.local(a).ty).collect();
        let args: Vec<String> =
            tys.into_iter().enumerate().map(|(i, ty)| self.input_value(ty, &format!("args[{}]", first + i))).collect();
        format!("{name}({})", args.join(", "))
    }

    /// The C value of type `ty` (an integer, `u1`, `char` or plain enum) of the input word `word`: its bit pattern
    /// for numbers, the variant id for an enum.
    pub(super) fn input_value(&mut self, ty: TyId, word: &str) -> String {
        match self.typed.types.kind(ty) {
            TyKind::Enum { def, .. } => {
                let def = *def;
                self.variant_of_id(def, word)
            }
            _ => format!("({}){word}", self.cty(ty)),
        }
    }
}
