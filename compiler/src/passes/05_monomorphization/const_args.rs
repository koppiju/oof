//! The checks of const arguments (D164) that only the instances can make: the type checker checks the bounds of the
//! const parameters wherever the arguments are values in the source, but an instance created from a generic item
//! (`f[N - 1]` inside `g[usize N]`) gets its values only here. An instance whose arguments violate a bound, or
//! whose array lengths are negative or undefined (`[T; N - 1]` with `N = 0`), is reported.

use super::Mono;
use crate::datastructures::types::consts::ArrayLen;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::diag::{Diag, Label};

impl Mono<'_> {
    /// Reports the bounds of the const parameters of `def` that the arguments `args` violate.
    pub(super) fn check_const_bounds(&mut self, def: DefId, args: &[TyId]) {
        let Some(g) = self.generic.generics.get(&def).cloned() else { return };
        for bound in &g.const_bounds {
            if self.typed.types.eval_const_cond(&bound.cond, args) != Some(false) {
                continue;
            }
            let instance = self.instance_display(def, args);
            let name = self.program.def(def).name.clone();
            let module = self.program.def(def).module;
            let msg = format!("the instance `{instance}` does not satisfy the bound `{}` of `{name}`", bound.text);
            let mut d = Diag::error(module, bound.span, msg)
                .note("its arguments are computed from the const parameters of a generic item, so they are known only \
                       for its instances");
            if let Some(label) = self.instantiated_by() {
                d = d.with_label(label);
            }
            self.diags.push(d.hint("bound the const parameters of the generic item that computes the arguments, so \
                                    that its own callers are checked"));
        }
    }

    /// The length `len` of an array type in an instance: a generic length that substitution did not make a number
    /// is negative or undefined (reported) and becomes 0. A length that still names parameters stays.
    pub(super) fn concrete_len(&mut self, len: ArrayLen) -> ArrayLen {
        let ArrayLen::Generic(l) = len else { return len };
        if self.typed.types.has_params(l) {
            return len;
        }
        let shown = self.ty_display(l);
        let undefined = matches!(self.typed.types.kind(l), TyKind::ConstExpr { .. });
        let what = if undefined { "undefined" } else { "negative" };
        let (module, span, msg) = match &self.current {
            Some((def, args)) => {
                let d = self.program.def(*def);
                let instance = self.instance_display(*def, args);
                (d.module, d.span, format!("an array length of the instance `{instance}` is {what}: `{shown}`"))
            }
            None => return ArrayLen::Known(0),
        };
        if !self.diags.iter().any(|d| d.span == span && d.module == module) {
            let d = Diag::error(module, span, msg)
                .note("the length is computed from the values of the const parameters of the instance")
                .hint("bound the const parameters so that every length is 0 or more, e.g. `usize N: N > 0` for a length \
                       `N - 1`");
            self.diags.push(d);
        }
        ArrayLen::Known(0)
    }

    /// `name[args]` of the instance of the generic item `def` with the arguments `args`.
    fn instance_display(&self, def: DefId, args: &[TyId]) -> String {
        let shown: Vec<String> = args.iter().map(|a| self.ty_display(*a)).collect();
        format!("{}[{}]", self.program.def(def).name, shown.join(", "))
    }

    /// A label at the generic item whose instance is being created, which gave the arguments.
    fn instantiated_by(&self) -> Option<Label> {
        let (def, args) = self.current.as_ref()?;
        let d = self.program.def(*def);
        let msg = format!("the arguments are computed in the instance `{}`", self.instance_display(*def, args));
        Some(Label { module: d.module, span: d.span, msg })
    }
}
