//! Default values of parameters and fields (`T name = value`,
//! `docs/language-reference/src/items/functions.md#default-values`): their declarations and their checks.
//!
//! A default value is checked once, where it is declared, as a body of its own: its names are those of the declaring
//! module, it sees the type parameters and the `Self` of the declaration, but no parameters or fields, and it must have
//! the declared type. Calls that leave the argument out contain a copy of the checked value (`expr/default_args.rs`).
//!
//! The values are checked before the function bodies ([`Checker::check_defaults`]); one that a call needs earlier (in the
//! initializer of a global, or in another default value) is checked at that point.

use std::collections::{BTreeMap, BTreeSet};

use super::Checker;
use super::body::BodyCx;
use crate::datastructures::ir::{ast, hir};
use crate::datastructures::library::LibraryFns;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, DefKind, ModuleId};
use crate::datastructures::types::defaults::{DefaultValue, DefaultValues};
use crate::datastructures::types::ty::TyId;
use crate::utils::diag::{Diag, Edit, Fix, Label};

/// The default values of the program while it is checked.
#[derive(Default)]
pub(super) struct Defaults<'p> {
    /// the declared default values and their checked bodies
    pub(super) values: DefaultValues,
    decls: BTreeMap<DefId, DefaultDecl<'p>>,
    /// the default values being checked, innermost last
    checking: Vec<DefId>,
    /// the default values with errors, which are reported already
    failed: BTreeSet<DefId>,
    /// the number of nodes of copied default values, which gives each its id
    pub(super) inserted_nodes: u32,
}

/// Where a default value is declared.
#[derive(Clone, Copy)]
struct DefaultDecl<'p> {
    /// the function, struct or record variant
    owner: DefId,
    module: ModuleId,
    /// the position of the parameter or field
    index: usize,
    param: Param<'p>,
    value: &'p ast::Expr,
}

/// A parameter of a function or a field of a struct or record variant, as written.
#[derive(Clone, Copy)]
struct Param<'p> {
    name: &'p ast::Ident,
    ty: &'p ast::Type,
    cond: Option<&'p ast::Expr>,
    default: Option<&'p ast::Expr>,
}

impl<'p> Param<'p> {
    fn of_fn(f: &'p ast::FnItem) -> Vec<Param<'p>> {
        let param = |p: &'p ast::Param| Param {
            name: &p.name,
            ty: &p.ty,
            cond: p.cond.as_deref(),
            default: p.default.as_deref(),
        };
        f.sig.params.iter().map(param).collect()
    }

    fn of_fields(fields: &'p [ast::FieldDef]) -> Vec<Param<'p>> {
        let param = |f: &'p ast::FieldDef| Param {
            name: &f.name,
            ty: &f.ty,
            cond: f.cond.as_deref(),
            default: f.default.as_deref(),
        };
        fields.iter().map(param).collect()
    }

    /// The part `= value` of the declaration, from the end of the name or condition on.
    fn default_part(&self) -> Option<Span> {
        let before = self.cond.map_or(self.name.span.hi, |c| c.span.hi);
        self.default.map(|e| Span::new(before, e.span.hi))
    }
}

impl<'p> Checker<'p> {
    // --------------------------------------------------------------------------------------------
    // declarations
    // --------------------------------------------------------------------------------------------

    /// Records the default values of all functions, structs and record variants, and reports those on the members of
    /// trait impls: the trait declares them.
    pub(super) fn declare_defaults(&mut self) {
        let mut owners: Vec<(DefId, ModuleId, Vec<Param<'p>>)> = Vec::new();
        for (def, info) in &self.fn_items {
            owners.push((*def, info.module, Param::of_fn(info.f)));
        }
        for (def, (module, _, s)) in &self.struct_items {
            owners.push((*def, *module, Param::of_fields(&s.fields)));
        }
        for (module, _, e) in self.enum_items.values() {
            for v in &e.variants {
                if let (ast::VariantKind::Record(fields), Some(def)) = (&v.kind, self.def_of(*module, v.id)) {
                    owners.push((def, *module, Param::of_fields(fields)));
                }
            }
        }
        for (owner, module, params) in owners {
            if params.iter().all(|p| p.default.is_none()) {
                continue;
            }
            self.enter_module(module);
            match self.fn_items.get(&owner).and_then(|i| i.trait_impl) {
                Some(tr) => self.report_defaults_in_impl(tr, owner, &params),
                None => self.declare_defaults_of(owner, module, &params),
            }
        }
    }

    /// Records the default values among `params`, the parameters or fields of `owner`.
    fn declare_defaults_of(&mut self, owner: DefId, module: ModuleId, params: &[Param<'p>]) {
        let mut values = Vec::new();
        for (index, param) in params.iter().enumerate() {
            let declared = param.default.and_then(|value| Some((value, self.def_of(module, value.id)?)));
            values.push(declared.map(|(value, def)| {
                self.defaults.decls.insert(def, DefaultDecl { owner, module, index, param: *param, value });
                DefaultValue { def, text: self.default_text(def) }
            }));
        }
        self.defaults.values.declare(owner, values);
    }

    /// Reports the default values of `params`, the parameters of the member `f` of an impl of the trait `tr`.
    fn report_defaults_in_impl(&mut self, tr: DefId, f: DefId, params: &[Param<'p>]) {
        let trait_name = self.program.def(tr).name.clone();
        let name = self.program.def(f).name.clone();
        let member = self.trait_member(tr, &name);
        for (index, param) in params.iter().enumerate() {
            let (Some(value), Some(written)) = (param.default, param.default_part()) else { continue };
            let msg = format!("the default value of `{}` is declared by the trait `{trait_name}`, not by its impls", param.name.name);
            let in_trait = member.and_then(|m| self.param_decl(m, index));
            let label = in_trait.map(|(module, p)| match p.default {
                Some(e) => Label { module, span: e.span, msg: "the trait declares the default value here".into() },
                None => Label { module, span: p.name.span, msg: "the trait declares the parameter without one here".into() },
            });
            let d = self.err(value.span, msg).with_label_opt(label).note(format!(
                "a call names the function of the trait, and the type of the value selects the impl: a default value \
                 holds for every impl, so it can only be written in `{trait_name}`"
            ));
            let d = match in_trait {
                Some((_, p)) if p.default.is_none() => {
                    let text = self.written_text(value.span);
                    d.hint(format!("move it into the trait, if it suits every impl: `{} = {text}`", param.name.name))
                }
                _ => d,
            };
            let edit = Edit { span: written, text: String::new() };
            self.emit(d.fix(Fix { title: "remove the default value here".into(), edits: vec![edit] }));
        }
    }

    /// The parameter `index` of the function `f` as declared, with its module.
    fn param_decl(&self, f: DefId, index: usize) -> Option<(ModuleId, Param<'p>)> {
        let info = self.fn_items.get(&f)?;
        Some((info.module, *Param::of_fn(info.f).get(index)?))
    }

    /// The default values that a construction or call of `owner` with the arguments `args` contains, each with its
    /// module and expression.
    pub(super) fn omitted_defaults(&self, owner: DefId, args: &[ast::Arg]) -> Vec<(DefId, ModuleId, &'p ast::Expr)> {
        let positional = args.iter().take_while(|a| a.name.is_none()).count();
        let given = |decl: &DefaultDecl| {
            decl.index < positional || args.iter().flat_map(|a| &a.name).any(|n| n.name == decl.param.name.name)
        };
        let decls = self.defaults.decls.iter().filter(|(_, decl)| decl.owner == owner && !given(decl));
        decls.map(|(d, decl)| (*d, decl.module, decl.value)).collect()
    }

    // --------------------------------------------------------------------------------------------
    // checks
    // --------------------------------------------------------------------------------------------

    /// Checks the default values of the program's own modules, and with `LibraryFns::All` those of the library.
    pub(super) fn check_defaults(&mut self, library: LibraryFns) {
        let all = matches!(library, LibraryFns::All);
        let in_scope = |d: &DefaultDecl| all || !self.program.module(d.module).is_library();
        let defaults: Vec<DefId> = self.defaults.decls.iter().filter(|(_, d)| in_scope(d)).map(|(d, _)| *d).collect();
        for d in defaults {
            self.checked_default(d);
        }
    }

    /// The default values with errors reported so far, for [`Self::recheck_defaults`].
    pub(super) fn failed_defaults(&self) -> BTreeSet<DefId> {
        self.defaults.failed.clone()
    }

    /// Forgets the results of all checks of default values except the reported errors (`failed`): the calls in the
    /// values may have other error types now that the inferred error sets are known.
    pub(super) fn recheck_defaults(&mut self, failed: BTreeSet<DefId>) {
        self.defaults.failed = failed;
        self.defaults.values.bodies.clear();
        self.defaults.values.uses.clear();
        self.defaults.values.copies.clear();
    }

    /// The checked default value `d`, which is checked now if it was not yet; `None` if it has errors, which are
    /// reported.
    pub(super) fn checked_default(&mut self, d: DefId) -> Option<&hir::Body> {
        if !self.defaults.failed.contains(&d) && !self.defaults.values.bodies.contains_key(&d) {
            self.check_default(d);
        }
        self.defaults.values.bodies.get(&d)
    }

    /// Whether the default value `d` is being checked: a call in it needs the value itself.
    pub(super) fn is_checking_default(&self, d: DefId) -> bool {
        self.defaults.checking.contains(&d)
    }

    /// Checks the default value `d` in the context of its declaration, whatever is being checked at the moment.
    fn check_default(&mut self, d: DefId) {
        let decl = self.defaults.decls[&d];
        let context = self.save_context();
        let fstrings_as_text = std::mem::take(&mut self.fstrings_as_text);
        let outer = std::mem::replace(&mut self.b, BodyCx::new(d, self.common.unit));
        let errors = self.diags.errors().count();
        self.defaults.checking.push(d);

        self.enter_owner(decl.owner, decl.module, decl.value.span);
        let ty = self.declared_ty(decl.owner, decl.index);
        let ts = self.ty_str(ty);
        let what = self.param_word(decl.owner);
        let because = self.here(decl.param.ty.span, format!("the {what} `{}` is declared with type `{ts}`", decl.param.name.name));
        let value = self.check_coerce_because(decl.value, ty, Some(because));
        let body = self.finish_checked_body(value);

        self.defaults.checking.pop();
        self.b = outer;
        self.fstrings_as_text = fstrings_as_text;
        self.restore_context(context);
        let broken = body.exprs.iter().any(|e| matches!(e.kind, hir::ExprKind::Error));
        if broken || self.diags.errors().count() > errors {
            self.defaults.failed.insert(d);
        } else {
            self.defaults.values.bodies.insert(d, body);
        }
    }

    /// Starts checking the default value at `value` of a parameter or field of `owner`, declared in `module`.
    fn enter_owner(&mut self, owner: DefId, module: ModuleId, value: Span) {
        if self.fn_items.contains_key(&owner) {
            return self.enter_fn(owner);
        }
        let item = match self.program.def(owner).kind {
            DefKind::Variant => self.program.def(owner).parent.expect("a variant has an enum"),
            _ => owner,
        };
        self.enter_generic_item(module, item);
        self.privileged.extend(self.program.expansions.modules_within(module, value));
    }

    /// The type of the parameter or field `index` of `owner`.
    fn declared_ty(&self, owner: DefId, index: usize) -> TyId {
        let of_fn = self.fns.get(&owner).and_then(|s| s.params.get(index)).map(|p| p.ty);
        let of_struct = || Some(self.structs.get(&owner)?.fields.get(index)?.ty);
        let of_variant = || self.variant_sig(owner)?.1.fields.get(index).copied();
        of_fn.or_else(of_struct).or_else(of_variant).unwrap_or(self.common.error)
    }

    /// What `owner` has: a "parameter" (a function) or a "field".
    fn param_word(&self, owner: DefId) -> &'static str {
        if self.fn_items.contains_key(&owner) { "parameter" } else { "field" }
    }

    // --------------------------------------------------------------------------------------------
    // what a default value cannot do
    // --------------------------------------------------------------------------------------------

    /// The declaration of the default value being checked, if one is.
    fn current_default(&self) -> Option<DefaultDecl<'p>> {
        self.defaults.decls.get(&self.b.owner?).copied()
    }

    /// Whether the code being checked is that of a default value itself, not of a lambda in it.
    pub(super) fn in_default_value(&self) -> bool {
        self.b.lambda.is_none() && self.current_default().is_some()
    }

    /// The error for the unknown name `name` at `span` if it is a parameter or field next to the default value being
    /// checked (or `this`), which the value cannot use.
    pub(super) fn sibling_in_default(&self, name: &str, span: Span) -> Option<Diag> {
        let decl = self.current_default()?;
        let what = self.param_word(decl.owner);
        let owner = &self.program.def(decl.owner).name;
        let sibling = self.params_of(decl.owner, decl.module).into_iter().find(|p| p.name.name == name);
        if sibling.is_none() && name != "this" {
            return None;
        }
        let named = if sibling.is_some() { format!("the {what} `{name}`") } else { "`this`".into() };
        let d = self.err(span, format!("the default value of `{}` cannot use {named}", decl.param.name.name));
        let d = d.with_label_opt(sibling.map(|p| self.here(p.name.span, format!("`{name}` is declared here"))));
        if what == "field" {
            let d = d.note(format!(
                "a default value is an argument of the constructor, computed before the `{owner}` exists: the names in it \
                 are those visible where `{owner}` is declared"
            ));
            return Some(d.hint("declare a constructor that computes the field: `Self init(..) { Self(..) }`"));
        }
        let (ty, value) = (self.written_text(decl.param.ty.span), self.written_text(decl.value.span));
        let param = &decl.param.name.name;
        Some(
            d.note(format!(
                "a default value is computed by the caller before `{owner}` starts, where the parameters do not exist \
                 yet: the names in it are those visible where `{owner}` is declared"
            ))
            .hint(format!(
                "declare the parameter as `?{ty} {param} = none` and choose its value in the body: `{param} else {value}`"
            )),
        )
    }

    /// The parameters or fields of `owner`, declared in `module`.
    fn params_of(&self, owner: DefId, module: ModuleId) -> Vec<Param<'p>> {
        if let Some(info) = self.fn_items.get(&owner) {
            return Param::of_fn(info.f);
        }
        if let Some((_, _, s)) = self.struct_items.get(&owner) {
            return Param::of_fields(&s.fields);
        }
        let item = self.program.def(owner).parent.and_then(|e| self.enum_items.get(&e));
        let variant = item.and_then(|(_, _, e)| e.variants.iter().find(|v| self.def_of(module, v.id) == Some(owner)));
        match variant.map(|v| &v.kind) {
            Some(ast::VariantKind::Record(fields)) => Param::of_fields(fields),
            _ => Vec::new(),
        }
    }
}
