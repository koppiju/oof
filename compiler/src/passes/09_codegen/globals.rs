//! Global variables (`docs/language-reference/src/items/globals.md`): their C definitions, the functions that
//! initialize and destroy them, and the C `main` that runs these around the program's `main` (D103).
//!
//! Folded constants are C constants. The other globals are zero-initialized storage that their initializer bodies
//! fill in the initialization order (`Typed::init_order`), in `oof_init_globals` before `main`; after `main`
//! returns, `oof_drop_globals` destroys them in the reverse order.

use std::fmt::Write as _;

use super::Cx;
use crate::datastructures::ir::mir;
use crate::datastructures::types::def::DefId;

impl<'a> Cx<'a> {
    /// Emits the definitions of all globals and returns the C functions initializing and destroying them.
    pub(super) fn globals_and_lifecycle(&mut self) -> String {
        let mut statics: Vec<DefId> = self.typed.statics.keys().copied().collect();
        statics.sort();
        for def in statics {
            self.declare_global(def);
        }
        let mut out = self.init_fn();
        out.push_str(&self.drop_fn());
        out
    }

    /// The C `main`: initializes the globals, runs the program's `main` (`name`; `returns_value` if its result is
    /// the exit status) and destroys the globals.
    pub(super) fn c_main(&self, name: &str, returns_value: bool) -> String {
        let (call, status) = match returns_value {
            true => (format!("int status = (int){name}();"), "status"),
            false => (format!("{name}();"), "0"),
        };
        format!(
            "int main(void) {{\n    oof_init_globals();\n    {call}\n    oof_drop_globals();\n    return {status};\n}}\n"
        )
    }

    /// The C expression of the storage of the global `def` (an `smu` global's value is next to its header).
    fn global_value(&self, def: DefId) -> String {
        let field = if self.typed.smu_statics.contains(&def) { ".v" } else { "" };
        format!("oof_g_{}{field}", def.0)
    }

    /// `oof_init_globals`: runs the initializers that are not folded constants, in the initialization order.
    fn init_fn(&mut self) -> String {
        let mut out = String::from("static void oof_init_globals(void) {\n");
        for def in self.typed.init_order.clone() {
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

    /// `oof_drop_globals`, run after `main` returns: destroys the globals in the reverse initialization order (D103).
    fn drop_fn(&mut self) -> String {
        let mut out = String::from("static void oof_drop_globals(void) {\n");
        for def in self.typed.init_order.clone().into_iter().rev() {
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

    /// The C definition of the global `def`: a constant for a folded one, otherwise zero-initialized storage (with
    /// the header holding the lock for an `smu` global, which is a storage root of its own).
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
            let _ = writeln!(self.globals, "static {cty} oof_g_{};", def.0);
        }
    }
}
