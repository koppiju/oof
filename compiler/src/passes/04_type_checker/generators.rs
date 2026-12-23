//! Generators (D239, `docs/language-reference/src/items/annotations.md`): a library function declared
//! `@implements(Trait)` produces the impl of `Trait` for every struct or enum that requests it with `@impl(Trait)`.
//!
//! The checker records the generators (`collect_generators`, while items are collected), turns every `@impl(Trait)`
//! of a trait with a generator into a request (`structs.rs`), and checks the generators' signatures and the kinds of
//! the requesting types once the signatures are lowered (`check_generators`). Running a generator needs compile-time
//! evaluation; until then a request is reported with a warning and produces no impl.

use super::Checker;
use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::annotations::{Generator, GeneratorInput, GeneratorRequest};
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::diag::Diag;

/// The module declaring the types a generator takes and returns.
const META: &str = "std.meta";

/// The signature every generator has, for hints.
const GENERATOR_SIG: &str = "Code name(&Struct s)` (or `&Enum`, `&Item`), with `use std.meta::{Code, Struct}`";

impl<'p> Checker<'p> {
    /// Records every free function declared `@implements(Trait)` as the generator of `Trait`: one per trait, and
    /// none of a trait the compiler implements itself. Runs after the items of the modules are collected (the
    /// methods of impls are not yet), before the `@impl` requests are.
    pub(super) fn collect_generators(&mut self) {
        let declared: Vec<_> = self
            .fn_items
            .iter()
            .flat_map(|(d, info)| {
                let attrs = info.item.attrs.iter().filter(|a| a.name.name == "implements");
                attrs.map(move |a| (*d, info.module, a))
            })
            .collect();
        for (func, module, attr) in declared {
            if !self.is_free_fn(func) {
                // reported by `check_generators`, once the methods of impls are collected too
                continue;
            }
            self.enter_module(module);
            let [arg] = attr.args.as_slice() else {
                let d = self
                    .err(attr.span, "`@implements` names one trait")
                    .note("a generator produces the impl of exactly one trait")
                    .hint("write `@implements(Trait)`, or `@implements(unsafe Trait)` if its code may be `unsafe`");
                self.emit(d);
                continue;
            };
            let (allows_unsafe, path) = match &arg.kind {
                ast::ExprKind::Unsafe(inner) => (true, inner.as_ref()),
                _ => (false, arg),
            };
            let ast::ExprKind::Path { path, type_args } = &path.kind else {
                let msg = "the argument of `@implements` must be a trait name";
                self.error_hint(arg.span, msg, "write `@implements(Trait)`");
                continue;
            };
            if !type_args.is_empty() {
                self.unsupported(arg.span, "generators of generic traits are");
                continue;
            }
            let Some(tr) = self.resolve_trait(path, arg.span) else { continue };
            if self.is_builtin_impl_trait(tr) {
                let name = &self.program.def(tr).name;
                let d = self
                    .err(arg.span, format!("the compiler implements `{name}` itself"))
                    .note(format!("`@impl({name})` makes the compiler implement `{name}`; a generator would compete"))
                    .hint("declare a trait of your own for the generator");
                self.emit(d);
                continue;
            }
            let generator = Generator { func, module, allows_unsafe, span: attr.span, input: None };
            if let Some(first) = self.annotations.generators.get(&tr) {
                let name = &self.program.def(tr).name;
                let d = self
                    .err(attr.span, format!("the trait `{name}` has two generators"))
                    .note("`@impl(Trait)` asks the one generator of the trait for the impl")
                    .label(first.module, first.span, "the first generator is declared here")
                    .hint("remove one of the `@implements` attributes");
                self.emit(d);
                continue;
            }
            self.annotations.generators.insert(tr, generator);
        }
    }

    /// Whether `func` is a function outside of any impl, trait or extern block.
    fn is_free_fn(&self, func: DefId) -> bool {
        let info = &self.fn_items[&func];
        info.self_def.is_none() && info.trait_decl.is_none() && info.trait_impl.is_none() && !info.is_extern
    }

    /// Whether `@impl(tr)` makes the compiler implement `tr` (`Copy`, `Clone`, `Fmt`, `Eq`, `Hash`, `Ord`).
    fn is_builtin_impl_trait(&mut self, tr: DefId) -> bool {
        Some(tr) == self.lang.copy || self.derived_set_mut(tr).is_some()
    }

    /// `@impl(tr)` (written at `span`) on the struct or enum `def`: a request for the generator of `tr`, if it has
    /// one.
    pub(super) fn generator_request(&mut self, def: DefId, tr: DefId, span: Span, is_struct: bool) -> bool {
        if !self.annotations.generators.contains_key(&tr) {
            return false;
        }
        let request = GeneratorRequest { module: self.module, span, is_struct };
        self.annotations.requests.insert((def, tr), request);
        true
    }

    /// Checks the signature of every generator, `Code name(&Struct s)` (or `&Enum`, `&Item`), and that each request
    /// comes from a kind of type its generator takes. Runs once the signatures are lowered.
    pub(super) fn check_generators(&mut self) {
        self.report_method_generators();
        let generators: Vec<(DefId, DefId)> = self.annotations.generators.iter().map(|(t, g)| (*t, g.func)).collect();
        for (tr, func) in generators {
            let input = self.generator_input(func);
            if let Some(g) = self.annotations.generators.get_mut(&tr) {
                g.input = input;
            }
        }
        let requests: Vec<_> = self.annotations.requests.iter().map(|(k, r)| (*k, r.clone())).collect();
        for ((def, tr), request) in requests {
            self.check_request(def, tr, &request);
        }
    }

    /// Reports `@implements` on the functions that are not free functions: methods, trait members and extern
    /// functions.
    fn report_method_generators(&mut self) {
        let misplaced: Vec<(DefId, ModuleId, Span)> = self
            .fn_items
            .iter()
            .filter(|(d, _)| !self.is_free_fn(**d))
            .flat_map(|(d, info)| {
                let attrs = info.item.attrs.iter().filter(|a| a.name.name == "implements");
                attrs.map(move |a| (*d, info.module, a.span))
            })
            .collect();
        for (func, module, span) in misplaced {
            self.enter_module(module);
            let d = self
                .err(span, "only a free function can be a generator")
                .note("a generator is called with the description of a type, not on a value or through a trait")
                .local_label(self.program.def(func).span, "this is a method or an extern function")
                .hint(format!("declare a free function `{GENERATOR_SIG}"));
            self.emit(d);
        }
    }

    /// The input the generator `func` takes, after checking its signature (reported if wrong).
    fn generator_input(&mut self, func: DefId) -> Option<GeneratorInput> {
        let info = &self.fn_items[&func];
        let (module, sig_ast) = (info.module, &info.f.sig);
        self.enter_module(module);
        let sig = self.fns.get(&func)?.clone();
        let wrong = |cx: &mut Self, span: Span, what: String| {
            let d = cx
                .err(span, what)
                .note("a generator receives the description of a struct or enum and returns the code of the impl")
                .hint(format!("declare it as `{GENERATOR_SIG}"));
            cx.emit(d);
            None
        };
        if !sig_ast.generics.is_empty() {
            return wrong(self, sig_ast.name.span, "a generator cannot have type parameters".into());
        }
        if self.meta_type_name(sig.ret).as_deref() != Some("Code") || sig.error_ty.is_some() {
            let found = self.ty_str(sig.ret);
            return wrong(self, sig_ast.ret.span, format!("a generator returns `Code`, not `{found}`"));
        }
        let [param] = sig.params.as_slice() else {
            let span = sig_ast.params.get(1).map_or(sig_ast.name.span, |p| p.span);
            return wrong(self, span, "a generator takes exactly one parameter".into());
        };
        let target = match self.types.kind(param.ty) {
            TyKind::Link { mutable: false, target } => Some(*target),
            _ => None,
        };
        let input = target.and_then(|t| match self.meta_type_name(t)?.as_str() {
            "Struct" => Some(GeneratorInput::Struct),
            "Enum" => Some(GeneratorInput::Enum),
            "Item" => Some(GeneratorInput::Item),
            _ => None,
        });
        if input.is_none() {
            let found = self.ty_str(param.ty);
            let span = sig_ast.params[0].ty.span;
            return wrong(self, span, format!("a generator takes `&Struct`, `&Enum` or `&Item`, not `{found}`"));
        }
        input
    }

    /// The name of `ty` if it is a struct or enum declared in `std.meta`.
    fn meta_type_name(&self, ty: TyId) -> Option<String> {
        let meta: ModuleId = self.program.module_named(META)?;
        let def = match self.types.kind(ty) {
            TyKind::Struct { def, .. } | TyKind::Enum { def, .. } => *def,
            _ => return None,
        };
        let d = self.program.def(def);
        (d.module == meta).then(|| d.name.clone())
    }

    /// A request on `def` for the generator of `tr`: the generator must take the kind of `def`. Every valid request
    /// is reported with a warning, since generators do not run yet.
    fn check_request(&mut self, def: DefId, tr: DefId, request: &GeneratorRequest) {
        let generator = self.annotations.generators[&tr].clone();
        self.enter_module(request.module);
        let (trait_name, type_name) = (self.program.def(tr).name.clone(), self.program.def(def).name.clone());
        let fn_name = self.program.def(generator.func).name.clone();
        let fn_span = self.program.def(generator.func).span;
        let Some(input) = generator.input else { return };
        if !input.accepts(request.is_struct) {
            let kind = if request.is_struct { "a struct" } else { "an enum" };
            let d = self
                .err(request.span, format!("the generator of `{trait_name}` cannot implement it for {kind}"))
                .note(format!("`{fn_name}` takes a `&{}`", input.meta_type()))
                .label(generator.module, fn_span, "the generator is declared here")
                .local_label(self.program.def(def).span, format!("`{type_name}` is {kind}"))
                .hint(format!("implement `{trait_name}` with `impl {trait_name} for {type_name} {{ .. }}`"));
            self.emit(d);
            return;
        }
        let msg = format!("the impl of `{trait_name}` for `{type_name}` is not generated yet");
        let d = Diag::warning(self.module, request.span, msg)
            .label(generator.module, fn_span, format!("`{fn_name}` generates it"))
            .note("running generators needs compile-time evaluation (`@const`), which this version does not have")
            .note(format!("hint: until then, write `impl {trait_name} for {type_name} {{ .. }}`"));
        self.emit(d);
    }
}
