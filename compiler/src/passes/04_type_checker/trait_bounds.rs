//! Supertraits and the bounds of trait parameters (the rest of D162;
//! `docs/language-reference/src/items/traits.md#supertraits`).
//!
//! `trait Ord: Eq { .. }` declares `Eq` a *supertrait* of `Ord`: every type implementing `Ord` must implement `Eq`
//! too, so a bound `T: Ord` includes `T: Eq`, and the members of `Eq` can be called through it. The compiler keeps
//! every bound *closed* under supertraits ([`Checker::with_supertraits`]): the bounds of a type parameter, of `Self`
//! in a trait and of a trait's parameters list the implied traits as well, so that everything that consults bounds
//! (method lookup, `implements`, operators) sees them without knowing about supertraits.
//!
//! `trait Show[T: Fmt] { .. }` bounds a parameter of a generic trait: its members may use `Fmt` on `T`, and every
//! impl must give an argument implementing `Fmt` (`impl Show[u32] for Log`).
//!
//! What an impl must provide is checked once all impls are known ([`Checker::check_impl_requirements`]): an impl of
//! a trait needs an impl of each direct supertrait for the same type (the supertraits of those follow from their own
//! impls), and the arguments of a generic trait must satisfy the bounds of its parameters.

use super::Checker;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::ty::TyId;
use crate::utils::diag::{Diag, Label};

impl<'p> Checker<'p> {
    // --------------------------------------------------------------------------------------------
    // declarations
    // --------------------------------------------------------------------------------------------

    /// Resolves the supertraits of every trait (once all traits are collected, so that generic traits are known)
    /// and reports supertraits that are generic traits and cycles.
    pub(super) fn resolve_supertraits(&mut self) {
        let mut decls: Vec<(DefId, ModuleId)> = self.trait_decls.iter().map(|(d, (m, _))| (*d, *m)).collect();
        decls.sort();
        for &(def, module) in &decls {
            let t = self.trait_decls[&def].1;
            self.enter_module(module);
            let supers: Vec<(DefId, Span)> = t
                .supertraits
                .iter()
                .filter_map(|path| self.lower_supertrait(path).map(|s| (s, path.span)))
                .collect();
            self.supertraits.insert(def, supers);
        }
        for (def, _) in decls {
            self.report_supertrait_cycle(def);
        }
    }

    /// The trait named by the supertrait `path`; `None` (reported) if it names no trait or a generic one.
    fn lower_supertrait(&mut self, path: &crate::datastructures::ir::ast::Path) -> Option<DefId> {
        let tr = self.resolve_trait(path, path.span)?;
        if !self.is_generic_trait(tr) {
            return Some(tr);
        }
        let name = self.program.def(tr).name.clone();
        let label = self.def_label(tr, format!("`{name}` is declared here with type parameters"));
        let d = self
            .err(path.span, format!("the generic trait `{name}` cannot be a supertrait yet"))
            .with_label(label)
            .note("a supertrait is named without arguments, like a bound, and the arguments of a generic trait cannot \
                   be written there yet")
            .hint("name a trait without type parameters, or require the generic trait on the impls instead");
        self.emit(d);
        None
    }

    /// Reports the trait `def` if it is its own supertrait (through others), once per cycle: at the trait of the
    /// cycle that is declared first.
    fn report_supertrait_cycle(&mut self, def: DefId) {
        let direct: Vec<DefId> = self.supertraits[&def].iter().map(|(s, _)| *s).collect();
        let reached = self.with_supertraits(direct);
        if !reached.contains(&def) {
            return;
        }
        let cycle: Vec<DefId> = reached
            .into_iter()
            .filter(|t| *t == def || self.with_supertraits(self.direct_supertraits(*t)).contains(&def))
            .collect();
        if cycle.iter().any(|t| *t < def) {
            return;
        }
        let name = self.program.def(def).name.clone();
        let (module, span) = (self.trait_decls[&def].0, self.program.def(def).span);
        let mut d = Diag::error(module, span, format!("the trait `{name}` is its own supertrait"))
            .note("a supertrait must be implemented before the traits that require it, so the supertraits cannot form \
                   a cycle");
        for t in &cycle {
            let (module, _) = self.trait_decls[t];
            for (s, span) in self.supertraits[t].clone() {
                if cycle.contains(&s) {
                    let msg = format!("`{}` requires `{}` here", self.program.def(*t).name, self.program.def(s).name);
                    d = d.with_label(Label { module, span, msg });
                }
            }
        }
        self.emit(d.hint("remove one of the supertraits of the cycle"));
    }

    /// The traits `def` names as supertraits (without theirs).
    fn direct_supertraits(&self, def: DefId) -> Vec<DefId> {
        self.supertraits.get(&def).map_or_else(Vec::new, |s| s.iter().map(|(t, _)| *t).collect())
    }

    /// The bounds `bounds` and all their supertraits (transitively), each once, in the order of first appearance.
    pub(super) fn with_supertraits(&self, bounds: Vec<DefId>) -> Vec<DefId> {
        let mut out: Vec<DefId> = Vec::with_capacity(bounds.len());
        for b in bounds {
            if !out.contains(&b) {
                out.push(b);
            }
        }
        let mut i = 0;
        while i < out.len() {
            for s in self.direct_supertraits(out[i]) {
                if !out.contains(&s) {
                    out.push(s);
                }
            }
            i += 1;
        }
        out
    }

    /// Gives the members of every trait their generics ([`Self::trait_generics`]), once the supertraits are known.
    pub(super) fn trait_member_generics(&mut self) {
        let mut decls: Vec<(DefId, ModuleId)> = self.trait_decls.iter().map(|(d, (m, _))| (*d, *m)).collect();
        decls.sort();
        for (def, module) in decls {
            let t = self.trait_decls[&def].1;
            self.enter_module(module);
            let generics = self.trait_generics(module, def, t);
            for member in self.traits[&def].members.clone() {
                self.item_generics.insert(member, generics.clone());
            }
            self.trait_params.insert(def, generics);
        }
    }

    // --------------------------------------------------------------------------------------------
    // impls
    // --------------------------------------------------------------------------------------------

    /// Checks that every trait impl provides what its trait requires: impls of the supertraits for the same type, and
    /// arguments that satisfy the bounds of the trait's parameters.
    pub(super) fn check_impl_requirements(&mut self) {
        for i in 0..self.trait_impls.len() {
            let (def, module, tr, self_ty) = {
                let imp = &self.trait_impls[i];
                (imp.def, imp.module, imp.trait_, imp.self_ty)
            };
            self.enter_generic_item(module, def);
            for (s, span) in self.supertraits.get(&tr).cloned().unwrap_or_default() {
                if !self.implements(self_ty, s) {
                    self.report_missing_supertrait(def, (tr, self_ty), s, span);
                }
            }
            let args = self.trait_impls[i].trait_args.clone();
            let (trait_span, arg_spans) = self.impl_trait_spans(def);
            self.check_trait_arg_bounds(tr, &args, &arg_spans, trait_span);
        }
    }

    /// The span of the trait named in the header of the impl `def` and those of its arguments (`Show` and `u32` of
    /// `impl Show[u32] for Log`); the impl's span if the header is not at hand.
    fn impl_trait_spans(&self, def: DefId) -> (Span, Vec<Span>) {
        let imp = self.impl_items.iter().find(|i| i.def == def).map(|i| i.imp);
        let trait_span = imp.and_then(|i| i.trait_.as_ref()).map_or(self.program.def(def).span, |p| p.span);
        (trait_span, imp.map_or_else(Vec::new, |i| i.trait_args.iter().map(|a| a.span).collect()))
    }

    /// Reports that the impl `def` of `tr` for `self_ty` has no impl of the supertrait `s` (named at `s_span` in the
    /// declaration of `tr`) beside it.
    fn report_missing_supertrait(&mut self, def: DefId, (tr, self_ty): (DefId, TyId), s: DefId, s_span: Span) {
        let (tn, sn, ts) = (self.program.def(tr).name.clone(), self.program.def(s).name.clone(), self.ty_str(self_ty));
        let module = self.trait_decls[&tr].0;
        let d = self
            .err(self.impl_trait_spans(def).0, format!("`{ts}` implements `{tn}` but not its supertrait `{sn}`"))
            .with_label(Label { module, span: s_span, msg: format!("`{tn}` requires `{sn}` here") })
            .note(format!(
                "every type implementing `{tn}` must implement `{sn}` too: code bounded by `{tn}` may use the members \
                 of `{sn}`"
            ))
            .hint(format!("implement it: `impl {sn} for {ts} {{ .. }}`"));
        self.emit(d);
    }

    /// Checks that the arguments `args` of the generic trait `tr` (written at `arg_spans`, or at `at` if they are not
    /// written) satisfy the bounds of its parameters, in the current generic context.
    pub(super) fn check_trait_arg_bounds(&mut self, tr: DefId, args: &[TyId], arg_spans: &[Span], at: Span) {
        let Some(&(module, t)) = self.trait_decls.get(&tr) else { return };
        for (k, p) in t.generics.iter().enumerate() {
            let Some(&arg) = args.get(k) else { break };
            let Some(bounds) = self.trait_params.get(&tr).map(|g| g.params[k + 1].bounds.clone()) else { return };
            let missing: Vec<DefId> = bounds.into_iter().filter(|b| !self.implements(arg, *b)).collect();
            let Some(&first) = missing.first() else { continue };
            let (tn, ts, pn) = (self.program.def(tr).name.clone(), self.ty_str(arg), p.name.name.clone());
            let names: Vec<String> = missing.iter().map(|b| format!("`{}`", self.program.def(*b).name)).collect();
            let span = arg_spans.get(k).copied().unwrap_or(at);
            let bounds_span = match (p.bounds.first(), p.bounds.last()) {
                (Some(a), Some(b)) => a.span.to(b.span),
                _ => p.name.span,
            };
            let label = Label { module, span: bounds_span, msg: format!("`{tn}` bounds its parameter `{pn}` here") };
            let d = self
                .err(span, format!("the argument `{ts}` of `{tn}` does not implement {}", names.join(", ")))
                .with_label(label)
                .note(format!("the members of `{tn}` may use the bounds of `{pn}`, so each argument must satisfy them"))
                .hint(format!(
                    "implement it: `impl {} for {ts} {{ .. }}`, or give `{tn}` an argument that does",
                    self.program.def(first).name
                ));
            self.emit(d);
        }
    }
}
