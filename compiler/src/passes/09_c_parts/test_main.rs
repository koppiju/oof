//! The C `main` of a program built for testing (`oofc test`): it runs the test that the environment variable
//! `OOF_TEST` numbers (by its index in `Typed::tests`) instead of the program's `main`.
//!
//! A parameterized test takes its input as words: its parameters, then the globals it assigns `test::any()` to
//! (`Typed::test_plans`). `oof_test_case` stores the globals' values for `test::any()` (`oofrt_test_slot`) and calls
//! the test with the parameters converted to their types ([`Cx::runner_call`]). The program runs one case, the one
//! in `OOF_TEST_ARGS` (decimal words separated by blanks), when `OOF_TEST` names the test; with `OOF_TEST_CASES` set
//! it hands the cases on its command line to the runner of the runtime instead (`runtime/oofrt_probe.c`),
//! which runs each in a child process of its own that sets the program up anew.

use std::fmt::Write as _;

use super::Cx;
use super::c_compiler::PROBE_MAIN;
use crate::datastructures::types::def::DefId;

impl Cx<'_> {
    /// The statements of the C `main` of a program built for testing: the test `OOF_TEST` names (by its index in
    /// `Typed::tests`) if the variable is set, `call` (of the program's `main`) otherwise.
    pub(super) fn test_dispatch(&mut self, call: &str) -> String {
        let mut cases = String::new();
        for (i, t) in self.typed.tests.clone().into_iter().enumerate() {
            let run = match self.inputs_of(t) {
                0 => format!("oofrt_test_started(); {}(); oofrt_test_returned();", self.fn_name(t)),
                n => format!(
                    "{{ uint64_t args[{n}]; if (oofrt_test_args(args, {n})) {{ oof_test_case({i}, args); }} \
                     else {{ status = 2; }} }}"
                ),
            };
            let _ = write!(cases, "\n        case {i}: {run} break;");
        }
        format!(
            "const char *test = getenv(\"OOF_TEST\");\n    if (test) {{\n        switch (atoi(test)) {{{cases}\n        \
             default: status = 2;\n        }}\n    }} else {{\n        {call}\n    }}"
        )
    }

    /// For a program with parameterized tests: the C functions that run their cases (before `main`), and the first
    /// statement of `main`, which hands the cases to the runner if `OOF_TEST_CASES` is set. `None` if no test has
    /// inputs.
    pub(super) fn test_cases(&mut self, hooks: &[DefId]) -> Option<(String, String)> {
        let tests = self.typed.tests.clone();
        if tests.iter().all(|t| self.inputs_of(*t) == 0) {
            return None;
        }
        let mut cases = String::new();
        for (i, t) in tests.into_iter().enumerate() {
            if self.inputs_of(t) > 0 {
                let _ = write!(cases, "\n        case {i}: {{{}\n        }} break;", self.test_case(t));
            }
        }
        let functions = format!(
            "{}int oofrt_test_args(uint64_t *out, int count);\n\n\
             static void oof_test_case(uint32_t test, const uint64_t *args) {{\n    \
             oofrt_test_started();\n    \
             switch (test) {{{cases}\n        default: break;\n    }}\n    oofrt_test_returned();\n}}\n\n",
            self.runner_prelude(hooks)
        );
        let start = format!(
            "\n    if (getenv(\"OOF_TEST_CASES\")) {{\n        \
             return {PROBE_MAIN}(argc, argv, oof_probe_setup, oof_test_case, 1);\n    }}"
        );
        Some((functions, start))
    }

    /// The statements of one case of the test `t`: the values of its global inputs stored for `test::any()`, then
    /// the call with its parameters.
    fn test_case(&mut self, t: DefId) -> String {
        let params = self.typed.fns.get(&t).map_or(0, |s| s.params.len());
        let globals = self.typed.test_plans.get(&t).map(|p| p.globals.clone()).unwrap_or_default();
        let mut out = String::new();
        for (k, g) in globals.into_iter().enumerate() {
            let ty = self.typed.statics[&g].0;
            let cty = self.cty(ty);
            let value = self.input_value(ty, &format!("args[{}]", params + k));
            let _ = write!(out, "\n            *({cty} *)oofrt_test_slot({k}) = {value};");
        }
        let _ = write!(out, "\n            (void){};", self.runner_call(t, 0));
        out
    }

    /// The number of inputs of the test `t`: its parameters and global inputs.
    fn inputs_of(&self, t: DefId) -> usize {
        self.typed.test_plans.get(&t).map_or(0, |p| p.globals.len() + self.typed.fns.get(&t).map_or(0, |s| s.params.len()))
    }
}
