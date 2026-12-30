//! Exported runtime functions (`@export("oofrt_…")`, D-2026-12-22j): a function of the runtime written in oof (the
//! liboof layer `rt`) that the C parts call by its symbol — the code the compiler generates and the C runtime during
//! the transition. The backend defines the symbol as an alias of the function, and a program using the module
//! compiles its exported functions even if no body names them.
//!
//! An exported function has a C signature: it is not generic and not a method, cannot fail, and its parameters and
//! result are FFI-safe, as for an `extern` function. Its symbol starts with `oofrt_` (the runtime's prefix, which no
//! C library function uses) and is exported once.

use super::Checker;
use crate::datastructures::ir::ast;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::foreign_links::Direction;
use crate::datastructures::types::sigs::ParamSig;
use crate::datastructures::types::ty::TyId;
use crate::passes::resolver::{Layer, is_runtime_function};

/// The attribute that exports a runtime function.
const EXPORT: &str = "export";

impl<'p> Checker<'p> {
    /// The symbol under which the function `def` of `module` is exported (`@export("oofrt_x")`), if it is declared
    /// so and may be; reports misplaced and malformed exports.
    pub(super) fn check_export(
        &mut self,
        def: DefId,
        (module, attrs): (ModuleId, &[ast::Attribute]),
        (params, sig): (&[ParamSig], &ast::FnSig),
        (ret, error_ty): (TyId, Option<TyId>),
        method_or_generic: bool,
    ) -> Option<String> {
        let attr = attrs.iter().find(|a| a.name.name == EXPORT)?;
        if Layer::of_module(&self.program.module(module).name) != Some(Layer::Rt) {
            let d = self
                .err(attr.span, "`@export` is only allowed in modules of `rt`")
                .note("it makes a function of the runtime written in oof callable from the C parts of a program")
                .hint("remove `@export`; to call oof code from C, pass a function pointer");
            self.emit(d);
            return None;
        }
        let symbol = self.export_symbol(attr)?;
        if method_or_generic || error_ty.is_some() {
            let d = self
                .err(attr.span, "an exported function has a C signature: no generic parameters, no receiver, no error")
                .note("C calls it by its symbol, with the C calling convention")
                .hint("declare it as a plain function outside of an `impl`, and return errors as numbers");
            self.emit(d);
            return None;
        }
        self.check_c_signature(params, sig, ret, Direction::FromC);
        if let Some(&first) = self.exports.get(&symbol) {
            let label = self.def_label(first, "first exported here");
            let d = self
                .err(attr.span, format!("the symbol `{symbol}` is exported twice"))
                .with_label(label)
                .note("a symbol names one function in the program")
                .hint("rename one of the symbols");
            self.emit(d);
            return None;
        }
        self.exports.insert(symbol.clone(), def);
        Some(symbol)
    }

    /// The symbol named by the argument of `@export(..)`, or `None` after reporting a malformed one.
    fn export_symbol(&mut self, attr: &ast::Attribute) -> Option<String> {
        let symbol = match attr.args.as_slice() {
            [ast::Expr { kind: ast::ExprKind::Lit(ast::Lit::Str(bytes)), .. }] => {
                String::from_utf8_lossy(bytes).into_owned()
            }
            _ => {
                let d = self
                    .err(attr.span, "`@export` takes the symbol as a string")
                    .hint("write e.g. `@export(\"oofrt_text_new\")`");
                self.emit(d);
                return None;
            }
        };
        let valid = symbol.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
        if !is_runtime_function(&symbol) || !valid {
            let d = self
                .err(attr.args[0].span, format!("`{symbol}` is not a symbol of the runtime"))
                .note("exported symbols start with `oofrt_` and consist of letters, digits and `_`, so that they never \
                       clash with a function of the C library")
                .hint(format!("write `oofrt_{}`", symbol.trim_start_matches("oofrt_")));
            self.emit(d);
            return None;
        }
        Some(symbol)
    }
}
