//! The checks of const arguments (D164) that only the instances can make: the type checker checks the bounds of the
//! const parameters wherever the arguments are values in the source, but an instance created from a generic item
//! (`f[N - 1]` inside `g[usize N]`) gets its values only here. An instance is reported, and not created, if a value
//! is undefined or lies outside of the type of its parameter (`f[-1]` for a `usize N`), if the arguments violate a
//! bound, or if the values would go on for ever (`f[N + 1]` inside `f[usize N]`). An array length that is negative or
//! undefined (`[T; N - 1]` with `N = 0`) is reported too.
//!
//! The later passes rely on the values being values of the types: the literal that replaces a parameter `u8 M` is a
//! fact for the analyses, and `M = -1` would prove an index in bounds that is 255 when the program runs. Every
//! instance is created after [`Mono::rejects_const_args`], whatever way its arguments came.

use super::{Instance, Mono};
use crate::datastructures::types::consts::ArrayLen;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::generics::{GenericParam, Generics};
use crate::datastructures::types::display::with_type_args;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::diag::{Diag, Label};

/// How many instances of one generic item may need each other in a chain. More than the 256 values of a `u8`, so that
/// a count beyond them is reported as such.
const MAX_CHAIN: usize = 300;

/// How many instances an error shows of the start and of the end of a long chain.
const SHOWN_CHAIN: usize = 3;

impl Mono<'_> {
    /// Whether the instance of `def` for the arguments `args` cannot be created because of the values of its const
    /// parameters; the reason is reported once.
    pub(super) fn rejects_const_args(&mut self, def: DefId, args: &[TyId]) -> bool {
        let Some(g) = self.generic.generics.get(&def).filter(|g| g.has_const_params()).cloned() else { return false };
        let instance = (def, args.to_vec());
        if self.rejected.contains(&instance) {
            return true;
        }
        let reported = self.diags.len();
        for (param, arg) in g.params.iter().zip(args) {
            self.check_const_value(def, args, param, *arg);
        }
        if self.diags.len() == reported {
            self.check_const_bounds(def, &g, args);
        }
        if self.diags.len() == reported {
            self.check_const_chain(def, args);
        }
        let errors = self.diags.split_off(reported);
        if errors.is_empty() {
            return false;
        }
        if self.current.is_some() {
            self.diags.extend(errors);
            self.rejected.insert(instance);
        } else if self.unexplained.iter().all(|(i, _)| *i != instance) {
            self.unexplained.push((instance, errors));
        }
        true
    }

    /// Reports the rejected instances that no other instance needs.
    pub(super) fn report_unexplained(&mut self) {
        for (instance, errors) in std::mem::take(&mut self.unexplained) {
            if !self.rejected.contains(&instance) {
                self.diags.extend(errors);
            }
        }
    }

    /// Reports the value `arg` of the parameter `param` of `def` if it is undefined or no value of the parameter's
    /// type.
    fn check_const_value(&mut self, def: DefId, args: &[TyId], param: &GenericParam, arg: TyId) {
        let Some(kind) = param.kind else { return };
        let TyKind::Int(it) = self.typed.types.kind(kind) else { return };
        let (ty, (lo, hi)) = (it.name(), it.range());
        let shown = self.ty_display(arg);
        let (what, why) = match self.typed.types.kind(arg) {
            TyKind::ConstValue(v) if !(lo..=hi).contains(&v.value) => {
                (format!("is {shown}, which does not fit `{ty}`"), format!("`{ty}` holds {lo} to {hi}"))
            }
            TyKind::ConstExpr { .. } if !self.typed.types.has_params(arg) => (
                format!("is undefined: `{shown}`"),
                "it divides by zero or leaves the range of the integers".to_string(),
            ),
            _ => return,
        };
        let name = &self.program.def(def).name;
        let msg = format!("the value given for the const parameter `{}` of `{name}` {what}", param.name);
        let declared = self.program.def(def).module;
        // the item that computes the value; the type checker checked the arguments written in concrete code
        let (module, span) = match &self.current {
            Some((from, _)) => (self.program.def(*from).module, self.program.def(*from).span),
            None => (declared, param.span),
        };
        let mut d = Diag::error(module, span, msg)
            .label(declared, param.span, format!("`{}` is declared here with the type `{ty}`", param.name))
            .note(why)
            .note(self.chain_note(def, args));
        if let Some(label) = self.instantiated_by() {
            d = d.with_label(label);
        }
        self.diags.push(d.hint(
            "bound the const parameters of the generic item that computes the value, so that its own callers are \
             checked, e.g. `usize N: N > 0` for a value `N - 1`",
        ));
    }

    /// Reports the instance of `def` for `args` if the chain of instances that need each other goes through ever new
    /// ones of `def`.
    fn check_const_chain(&mut self, def: DefId, args: &[TyId]) {
        let Some(from) = &self.current else { return };
        if self.chain(from).filter(|(d, _)| *d == def).count() < MAX_CHAIN {
            return;
        }
        let d = self.program.def(def);
        let d = Diag::error(d.module, d.span, format!("the instances of `{}` never end", d.name))
            .note(
                "each instance needs another one with new values of the const parameters: an instance is created for \
                 every call in its code, also for one that would not run",
            )
            .note(self.chain_note(def, args))
            .note(format!("the compiler stops after {MAX_CHAIN} instances of one item that need each other"))
            .hint("pass the value that changes as an ordinary parameter");
        self.diags.push(d);
    }

    /// The instance `from` and the ones that led to it, the last one first.
    fn chain<'m>(&'m self, from: &'m Instance) -> impl Iterator<Item = &'m Instance> {
        std::iter::successors(Some(from), |i| self.origins.get(*i))
    }

    /// The note that shows the instances that lead to the instance of `def` for `args`, which is not created.
    fn chain_note(&self, def: DefId, args: &[TyId]) -> String {
        let mut chain: Vec<&Instance> = self.current.iter().flat_map(|from| self.chain(from)).collect();
        chain.reverse();
        let mut shown: Vec<String> =
            chain.iter().map(|(d, a)| format!("`{}`", self.instance_display(*d, a))).collect();
        shown.push(format!("`{}`", self.instance_display(def, args)));
        if shown.len() > 2 * SHOWN_CHAIN + 1 {
            shown.splice(SHOWN_CHAIN..shown.len() - SHOWN_CHAIN, ["..".to_string()]);
        }
        format!("the instances that lead here: {}", shown.join(" -> "))
    }

    /// Reports the bounds of the const parameters of `def`, whose generics are `g`, that the arguments `args` violate.
    fn check_const_bounds(&mut self, def: DefId, g: &Generics, args: &[TyId]) {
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
    /// is negative, too large for a `usize`, undefined or the result of an error (reported) and becomes 0. A length
    /// that still names parameters stays.
    pub(super) fn concrete_len(&mut self, len: ArrayLen) -> ArrayLen {
        const AT_LEAST_ZERO: &str = "bound the const parameters so that every length is 0 or more, e.g. `usize N: N > 0` \
                                     for a length `N - 1`";
        let ArrayLen::Generic(l) = len else { return len };
        if self.typed.types.has_params(l) {
            return len;
        }
        // an argument of the instance could not be computed, which is reported where it is written
        if self.typed.types.with_errors().contains(&l) {
            return ArrayLen::Known(0);
        }
        let shown = self.ty_display(l);
        let (what, hint) = match self.typed.types.kind(l) {
            TyKind::ConstValue(v) if v.value > 0 => (
                "too large for a `usize`",
                "bound the const parameters so that every length fits, e.g. `usize N: N < 1000` for a length `N + 1`",
            ),
            TyKind::ConstValue(_) => ("negative", AT_LEAST_ZERO),
            _ => ("undefined", AT_LEAST_ZERO),
        };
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
                .hint(hint);
            self.diags.push(d);
        }
        ArrayLen::Known(0)
    }

    /// `name[args]` of the instance of the generic item `def` with the arguments `args`.
    pub(super) fn instance_display(&self, def: DefId, args: &[TyId]) -> String {
        let shown: Vec<String> = args.iter().map(|a| self.ty_display(*a)).collect();
        with_type_args(&self.program.def(def).name, &shown.join(", "))
    }

    /// A label at the generic item whose instance is being created, which gave the arguments.
    fn instantiated_by(&self) -> Option<Label> {
        let (def, args) = self.current.as_ref()?;
        let d = self.program.def(*def);
        let msg = format!("the arguments are computed in the instance `{}`", self.instance_display(*def, args));
        Some(Label { module: d.module, span: d.span, msg })
    }
}
