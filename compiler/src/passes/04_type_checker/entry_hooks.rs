//! Entry hooks (`@entry_hook`, design of liboof §5.5): a function of a SAL port module that prepares the port before
//! `main`, in exactly the programs that use the module (`passes::c_parts`, the C `main`). This keeps the start of a
//! program free of setup for features it does not use: only a program using `sal.env` receives `argc`/`argv`.
//!
//! An entry hook takes no parameters, or the C `main`'s arguments `(i32 argc, #mut #mut char argv)`, and returns
//! `u0`. It cannot fail, is not generic and is not a method; a module has at most one.

use super::Checker;
use crate::datastructures::ir::ast;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::sigs::ParamSig;
use crate::datastructures::types::ty::{IntTy, TyId, TyKind};
use crate::passes::resolver::Layer;

impl<'p> Checker<'p> {
    /// Whether the function `def` of `module` is declared `@entry_hook` (and may be one); reports misplaced and
    /// malformed entry hooks.
    pub(super) fn check_entry_hook(
        &mut self,
        def: DefId,
        (module, attrs): (ModuleId, &[ast::Attribute]),
        (params, ret, error_ty): (&[ParamSig], TyId, Option<TyId>),
        method_or_generic: bool,
    ) -> bool {
        let Some(a) = attrs.iter().find(|a| a.name.name == "entry_hook") else { return false };
        if Layer::of_module(&self.program.module(module).name) != Some(Layer::Sal) {
            let d = self
                .err(a.span, "`@entry_hook` is only allowed in modules of `sal`")
                .note("an entry hook prepares a SAL port before `main`; a program does its own setup in `main`")
                .hint("remove `@entry_hook` and call the function from `main`");
            self.emit(d);
            return false;
        }
        if method_or_generic || error_ty.is_some() || ret != self.common.unit || !self.entry_hook_params(params) {
            let d = self
                .err(a.span, "an entry hook takes no parameters or `(i32 argc, #mut #mut char argv)` and returns `u0`")
                .note("it is called by the program's C `main`, which has nothing else to pass and no caller to fail to")
                .hint("declare it as `u0 name()` or `u0 name(i32 argc, #mut #mut char argv)`, outside of an `impl`");
            self.emit(d);
            return false;
        }
        let earlier = self.entry_hooks.iter().copied().find(|h| self.program.def(*h).module == module);
        if let Some(first) = earlier {
            let label = self.def_label(first, "the module's entry hook is declared here");
            let d = self
                .err(a.span, "a module has at most one entry hook")
                .with_label(label)
                .note("the hooks run in the order of the modules; within a module one function does all the setup")
                .hint("merge the setup into one function");
            self.emit(d);
            return false;
        }
        self.entry_hooks.push(def);
        true
    }

    /// Whether `params` are those of an entry hook: none, or `(i32 argc, #mut #mut char argv)`.
    fn entry_hook_params(&mut self, params: &[ParamSig]) -> bool {
        match params {
            [] => true,
            [argc, argv] => {
                let argc_ok = self.kind_of(argc.ty) == TyKind::Int(IntTy::I32);
                let argv_ok = match self.kind_of(argv.ty) {
                    TyKind::Raw { mutable: true, own: false, target } => match self.kind_of(target) {
                        TyKind::Raw { mutable: true, own: false, target } => self.kind_of(target) == TyKind::Char,
                        _ => false,
                    },
                    _ => false,
                };
                argc_ok && argv_ok
            }
            _ => false,
        }
    }
}
