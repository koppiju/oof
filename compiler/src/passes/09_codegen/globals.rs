//! Global variables (`docs/language-reference/src/items/globals.md`): their C definitions, the functions that
//! initialize and destroy them, and the C `main` that runs these around the program's `main` (D103).
//!
//! Folded constants are C constants. The other globals are zero-initialized storage that their initializer bodies
//! fill in the initialization order (`Typed::init_order`): the globals shared by all threads in
//! `oof_init_globals`, before `main`; the `@tls` globals (C `_Thread_local` storage) in `oof_init_tls`, which every
//! thread runs when it starts — the main thread after `oof_init_globals`, the thread of a context through the hooks
//! of the runtime (`oofrt_thread_hooks`). They are destroyed in the reverse order: `oof_drop_tls` when a thread
//! ends (the main thread's after `main` returns), then `oof_drop_globals`.

use std::fmt::Write as _;

use super::Cx;
use crate::datastructures::ir::mir;
use crate::datastructures::types::def::DefId;

/// The SAL module that provides the command-line arguments.
const ARGS_MODULE: &str = "sal.env";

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

    /// The C `main`: initializes the globals, runs the program's `main` (`name`; `returns_value` if its result is
    /// the exit status) and destroys the globals. Only a program that uses the command-line arguments
    /// ([`Cx::uses_args`]) receives them: its `main` stores them in the SAL port first.
    pub(super) fn c_main(&self, name: &str, returns_value: bool) -> String {
        let (call, status) = match returns_value {
            true => (format!("int status = (int){name}();"), "status"),
            false => (format!("{name}();"), "0"),
        };
        let (prototype, params, store_args) = match self.uses_args() {
            true => ("void oofsal_set_args(int argc, char **argv);\n", "int argc, char **argv", "\n    oofsal_set_args(argc, argv);"),
            false => ("", "void", ""),
        };
        format!(
            "{prototype}int main({params}) {{{store_args}\n    oof_init_globals();\n    \
             oofrt_thread_hooks(oof_init_tls, oof_drop_tls);\n    oof_init_tls();\n    {call}\n    oof_drop_tls();\n    \
             oof_drop_globals();\n    return {status};\n}}\n"
        )
    }

    /// Whether the program reads its command-line arguments: whether code of the SAL module [`ARGS_MODULE`] is
    /// emitted (design of liboof: no setup around `main` for features a program does not use).
    fn uses_args(&self) -> bool {
        let Some(module) = self.program.module_named(ARGS_MODULE) else { return false };
        let known = |d: &&DefId| (d.0 as usize) < self.program.defs.len();
        self.emitted.iter().filter(known).any(|d| self.program.def(*d).module == module)
    }

    /// The globals of one group in the initialization order: the `@tls` ones (`tls`) or those shared by all threads.
    fn group(&self, tls: bool) -> Vec<DefId> {
        self.typed.init_order.iter().copied().filter(|d| self.typed.tls_statics.contains(d) == tls).collect()
    }

    /// The C expression of the storage of the global `def` (an `smu` global's value is next to its header).
    fn global_value(&self, def: DefId) -> String {
        let field = if self.typed.smu_statics.contains(&def) { ".v" } else { "" };
        format!("oof_g_{}{field}", def.0)
    }

    /// `oof_init_globals` or `oof_init_tls`: runs the initializers of the group that are not folded constants.
    fn init_fn(&mut self, tls: bool) -> String {
        let name = if tls { "oof_init_tls" } else { "oof_init_globals" };
        let mut out = format!("static void {name}(void) {{\n");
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
            let root = match self.typed.smu_statics.contains(&def) {
                true => format!("oof_g_{}.h.words", def.0),
                false => "NULL".into(),
            };
            let _ = writeln!(out, "    {g}(&{}, {root});", self.global_value(def));
        }
        out.push_str("}\n\n");
        out
    }

    /// The C definition of the global `def`: a constant for a folded one, otherwise zero-initialized storage —
    /// thread-local for a `@tls` global, with the header holding the lock for an `smu` global (a storage root of its
    /// own).
    fn declare_global(&mut self, def: DefId) {
        let ty = self.typed.statics[&def].0;
        if let Some(&value) = self.typed.static_consts.get(&def) {
            let cty = self.cty(ty);
            let c = self.constant(&mir::Const::Int { value: value as u128, ty }, None);
            let _ = writeln!(self.globals, "static const {cty} oof_g_{} = {c};", def.0);
            return;
        }
        if self.is_zst(ty) {
            return;
        }
        let cty = self.cty(ty);
        if self.typed.smu_statics.contains(&def) {
            let _ = writeln!(
                self.globals,
                "static struct {{ oofrt_frame_header h; {cty} v; }} oof_g_{} = {{OOFRT_SMU_GLOBAL_HEADER}};",
                def.0
            );
        } else {
            let storage = if self.typed.tls_statics.contains(&def) { "static _Thread_local" } else { "static" };
            let _ = writeln!(self.globals, "{storage} {cty} oof_g_{};", def.0);
        }
    }
}
