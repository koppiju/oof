//! Generic traits (D225, the part of D162 that iterators need;
//! `docs/language-reference/src/items/traits.md#generic-traits`).
//!
//! A trait may have type parameters, `trait Iterator[T] { ?T mut.next() }`, and a member may name a trait as its
//! return type, `trait Iterable[T] { Iterator[T] .iter() }`: each impl chooses a type implementing it (an *opaque*
//! return type). Inside the trait, the members' type parameters are `Self`, the declared parameters, and one hidden
//! parameter per opaque return type ([`TraitSig`]). An impl names the arguments in its header, `impl Iterator[u32]
//! for Counter`; the hidden ones are the return types of its functions.
//!
//! A type implements a generic trait once per set of declared arguments (`impl FromError[FsErr] for Response` and
//! `impl FromError[NetErr] for Response` are two traits for `Response`); the hidden arguments are chosen by the impl.
//! Where a type has a single impl of the trait, the arguments are a function of the implementing type, as
//! associated types would be: a call of a member on a known type takes them from the impl
//! ([`Checker::trait_member_args`]). Where it has several, a call infers them from its arguments and must match one
//! of the impls ([`Checker::check_trait_call_args`]); `x!` picks the `FromError` impl by the error type of `x`
//! (`expr/errors.rs`). The bounds of a trait's parameters are checked in `trait_bounds.rs`; bounds naming a generic
//! trait (`T: Iterator[u32]`) are planned (D162).

use super::Checker;
use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, DefKind, ModuleId};
use crate::datastructures::types::generics::{GenericParam, Generics};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::Binding;
use crate::utils::diag::Diag;

impl<'p> Checker<'p> {
    /// The type parameters of the members of the trait `def` (declared as `t` in `module`): `Self` bounded by the
    /// trait, the declared parameters with their bounds, then a hidden parameter, bounded by the named trait, for
    /// every member whose return type is a trait. All of them are inherited by the members; every bound includes its
    /// supertraits (`trait_bounds.rs`).
    pub(super) fn trait_generics(&mut self, module: ModuleId, def: DefId, t: &ast::TraitItem) -> Generics {
        let mut params = vec![GenericParam::ty("Self", self.with_supertraits(vec![def]))];
        for p in &t.generics {
            if p.name.name == "Self" || params.iter().any(|q| q.name == p.name.name) {
                self.error_hint(
                    p.name.span,
                    format!("the type parameter `{}` is declared more than once", p.name.name),
                    "rename the type parameter (`Self` names the implementing type)",
                );
            }
            let bounds: Vec<DefId> = p.bounds.iter().filter_map(|b| self.lower_bound(b)).collect();
            let bounds = self.with_supertraits(bounds);
            params.push(GenericParam { span: p.name.span, ..GenericParam::ty(p.name.name.clone(), bounds) });
        }
        for member in &t.items {
            let ast::ItemKind::Fn(f) = &member.kind else { continue };
            if let Some(tr) = self.opaque_trait(module, &f.sig.ret) {
                let bounds = self.with_supertraits(vec![tr]);
                params.push(GenericParam::ty(self.source_text(f.sig.ret.span), bounds));
            }
        }
        let n = params.len();
        Generics { params, inherited: n, const_bounds: Vec::new() }
    }

    /// The trait named by the type `ty` (written in `module`) if it is the return type of a trait member: an opaque
    /// return type.
    pub(super) fn opaque_trait(&self, module: ModuleId, ty: &ast::Type) -> Option<DefId> {
        let ast::TypeKind::Path { path, .. } = &ty.kind else { return None };
        match self.program.resolve_path(module, path) {
            Some(Binding::Def(d)) if self.program.def(d).kind == DefKind::Trait => Some(d),
            _ => None,
        }
    }

    /// The hidden type parameter that is the return type of the trait member `member`, if it returns an opaque type
    /// (in the generics of the member, which must be in scope).
    pub(super) fn opaque_ret_param(&mut self, member: DefId) -> Option<TyId> {
        let tr = self.member_trait(member)?;
        let index = self.traits.get(&tr)?.opaque.iter().find(|o| o.member == member)?.index;
        Some(self.param_ty(index))
    }

    /// Whether the trait `tr` has type parameters (declared or hidden).
    pub(super) fn is_generic_trait(&self, tr: DefId) -> bool {
        self.traits.get(&tr).is_some_and(|t| t.arity() > 0)
    }

    /// Lowers the arguments of the opaque return types (`Iterator[T]` of `Iterator[T] .iter()`) in terms of the
    /// trait's parameters, once all signatures are known.
    pub(super) fn lower_opaque_rets(&mut self) {
        let mut traits: Vec<DefId> = self.traits.keys().copied().collect();
        traits.sort();
        for tr in traits {
            for k in 0..self.traits[&tr].opaque.len() {
                let (member, named) = (self.traits[&tr].opaque[k].member, self.traits[&tr].opaque[k].trait_);
                let ret = self.opaque_rets[&member];
                self.enter_generic_item(self.program.def(member).module, member);
                let ast::TypeKind::Path { args, .. } = &ret.kind else { continue };
                let lowered: Vec<TyId> = args.iter().map(|a| self.lower_ty(a)).collect();
                if self.check_trait_arity(named, lowered.len(), ret.span) {
                    let spans: Vec<Span> = args.iter().map(|a| a.span).collect();
                    self.check_trait_arg_bounds(named, &lowered, &spans, ret.span);
                }
                self.traits.get_mut(&tr).expect("a trait").opaque[k].args = lowered;
            }
        }
    }

    /// Reports `count` type arguments (written at `span`) for the trait `tr`, which declares a different number.
    /// Returns whether the count is right.
    pub(super) fn check_trait_arity(&mut self, tr: DefId, count: usize, span: Span) -> bool {
        let declared = self.traits.get(&tr).map_or(0, |t| t.params);
        if declared == count {
            return true;
        }
        let name = self.program.def(tr).name.clone();
        let label = self.def_label(tr, format!("`{name}` is declared here with {declared} type parameter(s)"));
        let d = self
            .err(span, format!("the trait `{}` takes {} type argument(s), but {} are given", name, declared, count))
            .with_label(label)
            .note("an impl of a generic trait names its arguments after the trait: `impl Iterator[u32] for Counter`");
        let d = match declared {
            0 => d.hint(format!("remove the type arguments: `{name}`")),
            _ => d.hint(format!("give `{name}` exactly {declared} type argument(s)")),
        };
        self.emit(d);
        false
    }

    /// The arguments of the trait in the header of the impl `imp` of `tr`, lowered in the impl's scope; the hidden
    /// parameters are filled in by [`Self::bind_opaque_args`] (error types until then).
    pub(super) fn impl_trait_args(&mut self, imp: &ast::ImplItem, tr: DefId) -> Vec<TyId> {
        let span = imp.trait_.as_ref().map_or(imp.self_ty.span, |p| p.span);
        let mut args: Vec<TyId> = imp.trait_args.iter().map(|a| self.lower_ty(a)).collect();
        let arity = self.traits.get(&tr).map_or(0, |t| t.arity());
        if !self.check_trait_arity(tr, args.len(), span) {
            args.clear();
        }
        args.resize(arity, self.common.error);
        args
    }

    /// Sets the hidden arguments of the impl `i` (with the impl functions `fns`): the return types of the functions
    /// implementing the members with an opaque return type.
    pub(super) fn bind_opaque_args(&mut self, i: usize, fns: &[DefId]) {
        let tr = self.trait_impls[i].trait_;
        let Some(sig) = self.traits.get(&tr) else { return };
        let opaque: Vec<(DefId, usize)> = sig.opaque.iter().map(|o| (o.member, o.index)).collect();
        for (member, index) in opaque {
            let name = &self.program.def(member).name;
            let Some(f) = fns.iter().find(|f| self.program.def(**f).name == *name) else { continue };
            let Some(ret) = self.fns.get(f).map(|s| s.ret) else { continue };
            // the hidden parameter `index` (after `Self`) is the trait argument `index - 1`
            self.trait_impls[i].trait_args[index - 1] = ret;
        }
    }

    /// Checks that the type an impl chose for each opaque return type implements the named trait with the named
    /// arguments (`MapIter[K, V]`, returned by `iter` of `impl Iterable[(&K, &V)] for Map[K, V]`, implements
    /// `Iterator[(&K, &V)]`).
    pub(super) fn check_opaque_impls(&mut self) {
        for i in 0..self.trait_impls.len() {
            let (def, module, tr, self_ty) = {
                let imp = &self.trait_impls[i];
                (imp.def, imp.module, imp.trait_, imp.self_ty)
            };
            let Some(sig) = self.traits.get(&tr) else { continue };
            if sig.opaque.is_empty() {
                continue;
            }
            let opaque = sig.opaque.clone();
            self.enter_generic_item(module, def);
            let mut all = vec![self_ty];
            all.extend(self.trait_impls[i].trait_args.iter().copied());
            for o in opaque {
                let chosen = all[o.index];
                if matches!(self.kind_of(chosen), TyKind::Error) {
                    continue;
                }
                let want: Vec<TyId> = o.args.iter().map(|a| self.types.subst(*a, &all)).collect();
                if self.trait_args_of(chosen, o.trait_).is_some_and(|got| self.same_args(&got, &want)) {
                    continue;
                }
                self.report_opaque_mismatch(def, o.member, chosen, o.trait_, &want);
            }
        }
    }

    /// Whether the arguments `got` of an impl are `want` (the hidden arguments of `got` are not compared).
    pub(super) fn same_args(&mut self, got: &[TyId], want: &[TyId]) -> bool {
        want.iter().zip(got).all(|(w, g)| self.eq_infer(*w, *g, false).is_some())
    }

    /// Reports that `chosen`, the return type of the function implementing `member` in the impl `def`, does not
    /// implement `tr[want]`.
    fn report_opaque_mismatch(&mut self, def: DefId, member: DefId, chosen: TyId, tr: DefId, want: &[TyId]) {
        let name = self.program.def(member).name.clone();
        let (cs, tn) = (self.ty_str(chosen), self.program.def(tr).name.clone());
        let args: Vec<String> = want.iter().map(|a| self.ty_str(*a)).collect();
        let wanted = if args.is_empty() { tn.clone() } else { format!("{}[{}]", tn, args.join(", ")) };
        let f = self.program.impls.iter().find(|x| x.def == def).and_then(|x| {
            x.fns.iter().copied().find(|f| self.program.def(*f).name == name)
        });
        let span = f.map_or(self.program.def(def).span, |f| self.program.def(f).span);
        let label = self.def_label(member, format!("the trait declares `{name}` to return some `{wanted}`"));
        let d = self
            .err(span, format!("`{}` returns `{}`, which does not implement `{}`", name, cs, wanted))
            .with_label(label)
            .note("the return type of this member is chosen by each impl, but it must implement the named trait")
            .hint(format!("implement it: `impl {wanted} for {cs} {{ .. }}`, or return a type that does"));
        self.emit(d);
    }

    /// The arguments of the trait `tr` as implemented by the type `ty` (declared, then hidden ones), from the one
    /// impl that covers `ty`; `None` if `ty` does not implement `tr` through an impl, or through several (with
    /// different arguments, [`Self::covering_impls`]). Empty for a non-generic trait.
    pub(super) fn trait_args_of(&mut self, ty: TyId, tr: DefId) -> Option<Vec<TyId>> {
        let mut all = self.covering_impls(ty, tr);
        if all.len() == 1 { all.pop().map(|(_, args)| args) } else { None }
    }

    /// The `impl` items of the trait `tr` that cover `ty`, in their order, each with its arguments of the trait
    /// (declared, then hidden ones).
    pub(super) fn covering_impls(&mut self, ty: TyId, tr: DefId) -> Vec<(DefId, Vec<TyId>)> {
        let impls = self.find_impls(ty, tr);
        impls
            .into_iter()
            .map(|(i, impl_args)| {
                let args = self.trait_impls[i].trait_args.clone();
                (self.trait_impls[i].def, args.into_iter().map(|a| self.types.subst(a, &impl_args)).collect())
            })
            .collect()
    }

    /// The arguments of the trait `tr` as implemented by `ty`, for a use of the trait at `span` that has nothing
    /// but the type to go by (a `for` loop, `catch` on a `Fallible` value): if `ty` implements the trait several
    /// times, an error labels the impls (and the first one is used to go on). `None` if `ty` has no impl of `tr`.
    pub(super) fn single_impl_args(&mut self, ty: TyId, tr: DefId, span: Span) -> Option<Vec<TyId>> {
        let all = self.covering_impls(ty, tr);
        if all.len() > 1 {
            let (ts, tn) = (self.ty_str(ty), self.program.def(tr).name.clone());
            let mut d = self
                .err(span, format!("`{ts}` implements `{tn}` several times, so this use cannot tell which impl it means"))
                .note(format!("here the arguments of `{tn}` follow from the type `{ts}` alone"))
                .hint(format!("keep one impl of `{tn}` for `{ts}`: a type may implement it once per set of arguments, but this use needs one"));
            for (def, a) in &all {
                let implemented = self.trait_str(tr, a);
                let label = self.def_label(*def, format!("`{ts}` implements `{implemented}` here"));
                d = d.with_label(label);
            }
            self.emit(d);
        }
        all.into_iter().next().map(|(_, args)| args)
    }

    /// The trait `tr` with the arguments `args`, as written: `FromError[FsErr]`.
    pub(super) fn trait_str(&mut self, tr: DefId, args: &[TyId]) -> String {
        let name = self.program.def(tr).name.clone();
        let declared = self.traits.get(&tr).map_or(0, |t| t.params);
        let args: Vec<String> = args.iter().take(declared).map(|a| self.ty_str(*a)).collect();
        if args.is_empty() { name } else { format!("{name}[{}]", args.join(", ")) }
    }

    /// The known type arguments of a call of the trait member `member` with the `Self` type `self_ty`: `Self`, then
    /// the trait's arguments if the impl covering `self_ty` gives them.
    pub(super) fn trait_member_args(&mut self, member: DefId, self_ty: TyId) -> Vec<TyId> {
        let mut known = vec![self_ty];
        if let Some(tr) = self.member_trait(member).filter(|tr| self.is_generic_trait(*tr)) {
            let ty = self.resolve(self_ty);
            if self.is_own_self(ty, tr) {
                known.extend((1..=self.traits[&tr].arity()).map(|i| self.param_ty(i)));
            } else if let Some(args) = self.bound_trait_args(ty, tr) {
                known.extend(args);
            } else if !matches!(self.kind_of(ty), TyKind::Param { .. })
                && let Some(args) = self.trait_args_of(ty, tr)
            {
                known.extend(args);
            }
        }
        known
    }

    /// Whether `ty` is `Self` inside the trait `tr` itself (in its provided functions): the arguments of `tr` are
    /// then the trait's own parameters.
    fn is_own_self(&mut self, ty: TyId, tr: DefId) -> bool {
        self.self_def == Some(tr) && matches!(self.kind_of(ty), TyKind::Param { index: 0, .. })
    }

    /// For a call (at `span`) of a member `def` of a generic trait with the type arguments `ty_args`: checks that the
    /// trait's arguments are the ones of the impl for the `Self` type (a call through a type parameter other than the
    /// trait's own `Self` is not supported yet). A call whose arguments have an open literal is checked again for the
    /// type that the literal takes.
    pub(super) fn check_trait_call_args(&mut self, def: DefId, ty_args: &[TyId], span: Span) {
        let Some(tr) = self.member_trait(def).filter(|tr| self.is_generic_trait(*tr)) else { return };
        let Some(&self_ty) = ty_args.first() else { return };
        let self_ty = self.resolve(self_ty);
        let tn = self.program.def(tr).name.clone();
        match self.kind_of(self_ty) {
            TyKind::Error => {}
            // the trait's own parameters, given by `trait_member_args`
            TyKind::Param { .. } if self.is_own_self(self_ty, tr) => {}
            // the arguments a supertrait chain gives, by `trait_member_args`
            TyKind::Param { .. } if self.bound_trait_args(self_ty, tr).is_some() => {}
            TyKind::Param { .. } => {
                self.unsupported(span, &format!("calls of the generic trait `{tn}` through a type parameter are"))
            }
            _ => match self.mismatched_trait_args(def, ty_args, span) {
                Some(d) => self.emit(d),
                None => self.recheck_trait_call(def, ty_args, span),
            },
        }
    }

    /// The error that no impl gives the arguments of the trait in `ty_args`, those of a call at `span` of the member `def`
    /// of a generic trait whose `Self` type is concrete; `None` if one does.
    pub(super) fn mismatched_trait_args(&mut self, def: DefId, ty_args: &[TyId], span: Span) -> Option<Diag> {
        let tr = self.member_trait(def)?;
        let self_ty = self.resolve(*ty_args.first()?);
        let all = self.covering_impls(self_ty, tr);
        if all.len() > 1 {
            return self.args_of_no_impl(tr, self_ty, &all, &ty_args[1..], span);
        }
        let (_, args) = all.into_iter().next()?;
        if self.same_args(&args, &ty_args[1..]) {
            return None;
        }
        let (tn, ts) = (self.program.def(tr).name.clone(), self.ty_str(self_ty));
        let d = self
            .err(span, format!("cannot tell the arguments of `{tn}` for `{ts}` here"))
            .note(format!("the arguments of the generic trait `{tn}` are given by the impl for `{ts}`"))
            .hint("call the function as a method of a value: `x.f(..)`");
        Some(d)
    }

    /// For a call (at `span`) of a member of the trait `tr`, which `self_ty` implements several times (`all`: the
    /// arguments of each impl): the error that the arguments `args` inferred from the call are not those of one of the
    /// impls.
    fn args_of_no_impl(
        &mut self,
        tr: DefId,
        self_ty: TyId,
        all: &[(DefId, Vec<TyId>)],
        args: &[TyId],
        span: Span,
    ) -> Option<Diag> {
        let declared = self.traits.get(&tr).map_or(0, |t| t.params);
        let matches = |c: &mut Self, impl_args: &Vec<TyId>| {
            let n = declared.min(args.len()).min(impl_args.len());
            c.same_args(&impl_args[..n], &args[..n])
        };
        if all.iter().any(|(_, a)| matches(self, a)) {
            return None;
        }
        let ts = self.ty_str(self_ty);
        let wanted = self.trait_str(tr, args);
        let mut d = self
            .err(span, format!("`{ts}` does not implement `{wanted}`"))
            .note(format!("a call of a member of `{}` needs the impl for its arguments", self.program.def(tr).name))
            .hint(
                "pass arguments of the types one of the impls takes: with several impls, a call takes the impl for the \
                 types of its arguments and does not convert them",
            );
        for (def, a) in all {
            let implemented = self.trait_str(tr, a);
            let label = self.def_label(*def, format!("`{ts}` implements `{implemented}` here"));
            d = d.with_label(label);
        }
        Some(d)
    }
}
