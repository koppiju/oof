//! Global variables (`docs/language-reference/src/items/globals.md`): their C definitions, the functions that
//! initialize and destroy them, and the C `main` that runs these around the program's `main` (D103).
//!
//! Folded constants are C constants. The other globals are zero-initialized storage that their initializer bodies
//! fill in the initialization order (`Typed::init_order`): the globals shared by all threads in
//! `oof_init_globals`, before `main`; the `@tls` globals (thread-local storage of the port, `OOFPORT_TLS`) in
//! `oof_init_tls`, which every thread runs when it starts — the main thread after `oof_init_globals`, the thread of a
//! task through the hooks of the runtime (`oofrt_thread_hooks`), also of a task that an initializer starts. They are destroyed in the reverse order: `oof_drop_tls` when a thread
//! ends (the main thread's after `main` returns), then `oof_drop_globals`.
//!
//! A `sync` global, and a mutable global that a `lock` block or an arm with in-place bindings may hold a view on
//! ([`viewed_globals`](crate::passes::mir_build::viewed_globals)), is *rooted*: a storage root of its own with
//! metadata next to its value (`oof_g_N.v`), for its lock, or for the views, which the access checks of any function
//! that uses the global directly read.

use std::fmt::Write as _;

use super::Cx;
use super::units::DataDef;
use crate::datastructures::ir::mir;
use crate::datastructures::types::def::DefId;

/// The first statement of the setup of a program, before the entry hooks.
pub(super) const FLOAT_MODE: &str = "oofrt_float_mode();";

/// The statements of a C `main` that initialize the globals of the program and of its main thread, and make every task
/// initialize its own. The hooks come first: the initializer of a shared global may start tasks.
pub(super) const GLOBALS_SETUP: &str =
    "oofrt_thread_hooks(oof_init_tls, oof_drop_tls);\n    oof_init_globals();\n    oof_init_tls();";

impl<'a> Cx<'a> {
    /// Emits the definitions of all globals and returns the C functions initializing and destroying them.
    pub(super) fn globals_and_lifecycle(&mut self) -> String {
        let mut statics: Vec<DefId> = self.typed.statics.keys().copied().collect();
        statics.sort();
        for def in statics {
            self.declare_global(def);
        }
        let mut out = String::new();
        for tls in [false, true] {
            out.push_str(&self.init_fn(tls));
            out.push_str(&self.drop_fn(tls));
        }
        out
    }

    /// The C `main` of the program: [`Self::c_main`] with its `main` function, if it has one.
    pub(super) fn program_main(&mut self, hooks: &[DefId]) -> String {
        let returns_value = self.typed.main.is_some_and(|m| match self.bodies.get(&m) {
            Some(b) => !self.is_zst(b.local(mir::RETURN_PLACE).ty),
            None => self.typed.fns.get(&m).map(|s| !self.is_zst(s.result)).unwrap_or(false),
        });
        let name = self.typed.main.map(|m| self.fn_name(m));
        self.c_main(name.as_deref(), returns_value, hooks)
    }

    /// The C `main`: runs the entry `hooks` (with `argc`/`argv` for those that take them; only then does the C
    /// `main` declare them), initializes the globals, runs the program's `main` (`name`; `returns_value` if its
    /// result is the exit status) and destroys the globals.
    ///
    /// A program built for testing (with `@test` functions, `Typed::tests`) runs the test numbered by the
    /// environment variable `OOF_TEST` instead of `main` if it is set ([`Self::test_dispatch`]), or the cases of a
    /// parameterized test ([`Self::test_cases`]); `name` is `None` for a program without `main`.
    fn c_main(&mut self, name: Option<&str>, returns_value: bool, hooks: &[DefId]) -> String {
        let call = match (name, returns_value) {
            (Some(name), true) => format!("status = (int){name}();"),
            (Some(name), false) => format!("{name}();"),
            (None, _) => String::new(),
        };
        let call = match self.typed.tests.is_empty() {
            true => call,
            false => self.test_dispatch(&call),
        };
        // a program with parameterized tests hands their cases to the runner before setting itself up
        let (cases, start) = self.test_cases(hooks).unwrap_or_default();
        let (setup, uses_args) = self.hook_calls(hooks);
        let params = if uses_args || !cases.is_empty() { "int argc, char **argv" } else { "void" };
        format!(
            "{cases}int main({params}) {{{start}\n    {FLOAT_MODE}{setup}\n    {GLOBALS_SETUP}\n    int status = 0;\n    {call}\n    \
             oof_drop_tls();\n    oof_drop_globals();\n    return status;\n}}\n"
        )
    }

    /// The calls of the entry `hooks`, each on a line of its own, and whether one of them takes `argc` and `argv`.
    pub(super) fn hook_calls(&mut self, hooks: &[DefId]) -> (String, bool) {
        let mut uses_args = false;
        let mut setup = String::new();
        for h in hooks {
            let hook = self.fn_name(*h);
            match self.typed.fns[h].params.is_empty() {
                true => { let _ = write!(setup, "\n    {hook}();"); }
                false => {
                    uses_args = true;
                    let _ = write!(setup, "\n    {hook}(argc, (void *)argv);");
                }
            }
        }
        (setup, uses_args)
    }

    /// The entry hooks to run before `main` (`@entry_hook`, design of liboof §5.5): those of the modules of which
    /// the program uses other code, in the order of the modules. A program that uses no such module starts
    /// without any setup.
    pub(super) fn entry_hooks_in_use(&self) -> Vec<DefId> {
        let known = |d: &DefId| (d.0 as usize) < self.program.defs.len();
        let mut hooks: Vec<DefId> = self.typed.fns.iter().filter(|(_, s)| s.entry_hook).map(|(d, _)| *d).collect();
        hooks.retain(|h| {
            let module = self.program.def(*h).module;
            self.emitted.iter().filter(|d| known(d)).any(|d| d != h && self.program.def(*d).module == module)
        });
        hooks.sort_by_key(|h| (self.program.def(*h).module, *h));
        hooks
    }

    /// The globals of one group in the initialization order: the `@tls` ones (`tls`) or those shared by all threads.
    fn group(&self, tls: bool) -> Vec<DefId> {
        self.typed.init_order.iter().copied().filter(|d| self.typed.tls_statics.contains(d) == tls).collect()
    }

    /// Whether the global `def` is a storage root of its own (see the module documentation).
    pub(crate) fn rooted_global(&self, def: DefId) -> bool {
        self.typed.sync_statics.contains(&def)
            || self.viewed_globals.contains(&def) && !self.is_zst(self.typed.statics[&def].0)
    }

    /// The rooted globals of the group (`@tls` ones if `tls`), in the order of their definitions.
    fn rooted_in_group(&self, tls: bool) -> Vec<DefId> {
        let mut rooted: Vec<DefId> = self.typed.sync_statics.iter().chain(&self.viewed_globals).copied().collect();
        rooted.retain(|d| self.rooted_global(*d) && self.typed.tls_statics.contains(d) == tls);
        rooted.sort();
        rooted.dedup();
        rooted
    }

    /// The C expression of the storage of the global `def` (a rooted global's value is next to its header).
    fn global_value(&self, def: DefId) -> String {
        let field = if self.rooted_global(def) { ".v" } else { "" };
        format!("oof_g_{}{field}", def.0)
    }

    /// `oof_init_globals` or `oof_init_tls`: runs the initializers of the group that are not folded constants.
    fn init_fn(&mut self, tls: bool) -> String {
        let name = if tls { "oof_init_tls" } else { "oof_init_globals" };
        let mut out = format!("static void {name}(void) {{\n");
        for enter in self.rooted_in_group(tls).into_iter().filter_map(|def| self.rooted_global_enter(def)) {
            let _ = writeln!(out, "    {enter}");
        }
        for def in self.group(tls) {
            if self.typed.static_consts.contains_key(&def) || !self.bodies.contains_key(&def) {
                continue;
            }
            let f = self.fn_name(def);
            if self.is_zst(self.typed.statics[&def].0) {
                let _ = writeln!(out, "    {f}();");
            } else {
                let _ = writeln!(out, "    {} = {f}();", self.global_value(def));
            }
        }
        out.push_str("}\n\n");
        out
    }

    /// `oof_drop_globals` or `oof_drop_tls`: destroys the globals of the group in the reverse initialization order.
    fn drop_fn(&mut self, tls: bool) -> String {
        let name = if tls { "oof_drop_tls" } else { "oof_drop_globals" };
        let mut out = format!("static void {name}(void) {{\n");
        for def in self.group(tls).into_iter().rev() {
            let ty = self.typed.statics[&def].0;
            if !self.needs_drop(ty) {
                continue;
            }
            let g = self.glue(ty);
            let value = self.global_value(def);
            match self.freeze_span(ty, &format!("&{value}")) {
                Some((freeze, thaw)) => {
                    let _ = writeln!(out, "    {{ oofrt_frozen_span span; {freeze} {g}(&{value}); {thaw} }}");
                }
                None => {
                    let _ = writeln!(out, "    {g}(&{value});");
                }
            }
        }
        for leave in self.rooted_in_group(tls).into_iter().filter_map(|def| self.rooted_global_leave(def)) {
            let _ = writeln!(out, "    {leave}");
        }
        out.push_str("}\n\n");
        out
    }

    /// The C definition of the global `def`: a constant for a folded one, otherwise zero-initialized storage —
    /// thread-local for a `@tls` global, next to its metadata for a rooted one.
    fn declare_global(&mut self, def: DefId) {
        let ty = self.typed.statics[&def].0;
        if let Some(&value) = self.typed.static_consts.get(&def) {
            let cty = self.cty(ty);
            let c = self.constant(&mir::Const::Int { value: value as u128, ty }, None);
            self.define_data(DataDef::internal(format!("const {cty} oof_g_{}", def.0), Some(c)));
            return;
        }
        if self.is_zst(ty) {
            return;
        }
        let cty = self.cty(ty);
        let data = if self.rooted_global(def) {
            self.rooted_global_def(def, &cty)
        } else {
            let storage = if self.typed.tls_statics.contains(&def) { "OOFPORT_TLS " } else { "" };
            DataDef::internal(format!("{storage}{cty} oof_g_{}", def.0), None)
        };
        self.define_data(data);
    }
}
