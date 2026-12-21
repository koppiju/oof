//! The C `main` of a probe executable (the test runs of preconditions, `passes::report::probe`): it hands two
//! generated functions to the probe runner of the runtime (`runtime/oofrt_probe_posix.c`), which reads the inputs
//! from the command line and runs them in child processes.
//!
//! `oof_probe_setup` sets the program up like its `main` would (entry hooks, globals, the globals of the main thread);
//! the runner calls it once, before the first child starts. `oof_probe_call` calls a probe, by its index, with an
//! input converted to its parameter types. The globals are never destroyed: the children exit after their calls.

use std::fmt::Write as _;

use super::Cx;
use super::c_compiler::PROBE_MAIN;
use super::globals::GLOBALS_SETUP;
use crate::datastructures::types::def::DefId;

impl Cx<'_> {
    /// The functions `oof_probe_setup` and `oof_probe_call` and the C `main` that passes them to the runner;
    /// `hooks` are the entry hooks to run in the setup.
    pub(super) fn probe_main(&mut self, hooks: &[DefId]) -> String {
        let (setup, _) = self.hook_calls(hooks);
        let mut cases = String::new();
        for (i, probe) in self.probes.clone().into_iter().enumerate() {
            let call = self.probe_call(probe);
            let _ = write!(cases, "\n        case {i}: (void){call}; break;");
        }
        format!(
            "int {PROBE_MAIN}(int argc, char **argv, void (*setup)(int, char **), \
             void (*call)(uint32_t, const uint64_t *));\n\n\
             static void oof_probe_setup(int argc, char **argv) {{\n    (void)argc;\n    (void)argv;{setup}\n    \
             {GLOBALS_SETUP}\n}}\n\n\
             static void oof_probe_call(uint32_t probe, const uint64_t *args) {{\n    (void)args;\n    \
             switch (probe) {{{cases}\n        default: break;\n    }}\n}}\n\n\
             int main(int argc, char **argv) {{\n    \
             return {PROBE_MAIN}(argc, argv, oof_probe_setup, oof_probe_call);\n}}\n"
        )
    }

    /// The call of `probe` with the input words `args[0..]` converted to its parameter types.
    fn probe_call(&mut self, probe: DefId) -> String {
        let name = self.fn_name(probe);
        let body = &self.bodies[&probe];
        let tys: Vec<_> = body.args().map(|a| body.local(a).ty).collect();
        let args: Vec<String> =
            tys.into_iter().enumerate().map(|(i, ty)| format!("({})args[{i}]", self.cty(ty))).collect();
        format!("{name}({})", args.join(", "))
    }
}
