//! Test functions (`@test`, `docs/language-reference/src/items/functions.md#test-functions`): functions of a module
//! that take no parameters, return `u0`, cannot fail and are not `pub`. Only the test runner calls them (`oofc
//! test`, `poof test`); programs are built without them otherwise, so no code may call one or take its address.

use super::Checker;
use crate::datastructures::ir::hir::ExprKind;
use crate::datastructures::types::def::DefId;

impl<'p> Checker<'p> {
    /// Checks the `@test` functions and records them in declaration order.
    pub(super) fn check_test_fns(&mut self) {
        let tests: Vec<DefId> = self
            .fn_items
            .iter()
            .filter(|(_, info)| Self::has_attr(&info.item.attrs, "test"))
            .map(|(d, _)| *d)
            .collect();
        for &t in &tests {
            self.check_test_signature(t);
        }
        self.check_test_uses(&tests);
        self.tests = tests;
    }

    fn check_test_signature(&mut self, t: DefId) {
        let info = &self.fn_items[&t];
        let (module, item, f) = (info.module, info.item, info.f);
        let member =
            info.self_def.is_some() || info.trait_decl.is_some() || info.trait_impl.is_some() || info.is_extern;
        let Some(sig) = self.fns.get(&t) else { return };
        let problem = if member {
            Some("a test is a function of a module, not of an `impl` block, a trait or an `extern` block")
        } else if !sig.params.is_empty() || sig.ret != self.common.unit || !f.sig.generics.is_empty() {
            Some("a test takes no parameters and returns `u0`: the test runner calls it without arguments")
        } else if sig.error_ty.is_some() {
            Some("a test cannot fail with an error: it fails by panicking (handle the errors with `catch` or `!!`)")
        } else if item.is_pub || f.sig.is_unsafe {
            Some("a test is neither `pub` nor `unsafe`: only the test runner calls it")
        } else {
            None
        };
        if let Some(why) = problem {
            self.enter_module(module);
            let name = &f.sig.name.name;
            let d = self
                .err(f.sig.span, format!("invalid signature of the test `{name}`"))
                .note(why)
                .hint(format!("declare it as `u0 {name}()`"));
            self.emit(d);
        }
    }

    /// Reports every call of a test and every use of one as a value.
    fn check_test_uses(&mut self, tests: &[DefId]) {
        if tests.is_empty() {
            return;
        }
        let mut uses = Vec::new();
        for (owner, body) in self.bodies.iter() {
            for e in &body.exprs {
                if let ExprKind::Call { callee: d, .. } | ExprKind::FnRef { def: d, .. } = &e.kind
                    && tests.contains(d)
                {
                    uses.push((*owner, *d, e.span));
                }
            }
        }
        uses.sort_by_key(|(owner, _, span)| (*owner, span.lo));
        for (owner, test, span) in uses {
            self.enter_module(self.program.def(owner).module);
            let name = self.program.def(test).name.clone();
            let d = self
                .err(span, format!("the test `{name}` cannot be called or used as a value"))
                .with_label(self.def_label(test, format!("`{name}` is declared `@test` here")))
                .note("tests are run by the test runner (`oofc test`) and are not part of the program otherwise")
                .hint("move the code both need into a function of its own, and call that one");
            self.emit(d);
        }
    }
}
