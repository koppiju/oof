//! Traits and trait impls (`docs/language-reference/src/items/traits.md`): trait declarations, the language items, the rules for
//! `impl Trait for T` (members, `override`, signatures, the orphan rule, conflicting impls), and the lookup of
//! methods through traits (`docs/language-reference/src/items/traits.md#method-resolution`).
//!
//! Traits are not generic, and their members have no type parameters of their own; inside a trait, `Self` is the
//! type parameter 0, bounded by the trait itself. A call of a trait member is represented in HIR by the member with
//! the `Self` type as its type argument; monomorphization selects the implementing function.

use std::collections::{HashMap, HashSet};

use super::structs::TypeDecl;
use super::{Checker, FnInfo};
use crate::datastructures::instrumentation::StaticDecl;
use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::conditions::CondExpr;
use crate::datastructures::types::consts::ArrayLen;
use crate::datastructures::types::def::{DefId, DefKind, ModuleId};
use crate::datastructures::types::generics::{IndexItems, IterItems, LangItems, OpaqueRet, TraitImpl, TraitSig};
use crate::datastructures::types::implements::TraitWorld;
use crate::datastructures::types::numeric::NumMarkers;
use crate::passes::resolver::{FINISH_TRY_PRINT, NUM_MODULE};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::Binding;
use crate::utils::diag::Diag;

impl<'p> Checker<'p> {
    // --------------------------------------------------------------------------------------------
    // declarations
    // --------------------------------------------------------------------------------------------

    /// Collects a trait and its members. The members' generics follow once all traits are known
    /// ([`Self::trait_member_generics`]).
    pub(super) fn collect_trait(&mut self, module: ModuleId, item: &'p ast::Item, t: &'p ast::TraitItem) {
        let Some(def) = self.def_of(module, item.id) else { return };
        self.trait_decls.insert(def, (module, t));
        let self_ty = self.types.intern(TyKind::Param { index: 0, name: "Self".into() });
        let params = t.generics.len();
        let mut sig = TraitSig { members: Vec::new(), provided: HashSet::new(), params, opaque: vec![] };
        let mut names: HashMap<&str, Span> = HashMap::new();
        for member in &t.items {
            self.check_item_attrs(member);
            let ast::ItemKind::Fn(f) = &member.kind else {
                let d = self
                    .err(member.span, "only functions can be declared in a trait")
                    .hint("move the item out of the trait");
                self.emit(d);
                continue;
            };
            let Some(d) = self.def_of(module, member.id) else { continue };
            if member.is_pub {
                let d = self
                    .err(member.span, "trait members have the visibility of the trait; `pub` is not allowed here")
                    .hint("remove `pub` (declare the trait `pub` to make its members public)");
                self.emit(d);
            }
            let name = f.sig.name.name.as_str();
            if let Some(first) = names.insert(name, f.sig.name.span) {
                let d = self
                    .err(f.sig.name.span, format!("trait members cannot be overloaded: `{}` is declared twice", name))
                    .local_label(first, format!("`{name}` is first declared here"))
                    .note("an impl implements a trait member by its name alone")
                    .hint("give the members different names");
                self.emit(d);
            }
            if !f.sig.generics.is_empty() {
                self.unsupported(f.sig.name.span, "type parameters of trait functions are");
            }
            if let Some(named) = self.opaque_trait(module, &f.sig.ret) {
                // the hidden parameters follow `Self` and the declared ones, in the order of the members
                let index = 1 + sig.params + sig.opaque.len();
                self.opaque_rets.insert(d, &f.sig.ret);
                sig.opaque.push(OpaqueRet { member: d, index, trait_: named, args: vec![] });
            }
            if f.body.is_some() {
                sig.provided.insert(d);
            }
            sig.members.push(d);
            let info = FnInfo {
                module,
                item: member,
                f,
                self_def: Some(def),
                self_ty: Some(self_ty),
                is_extern: false,
                impl_static: StaticDecl::default(),
                trait_decl: Some(def),
                trait_impl: None,
                provided: false,
            };
            self.fn_items.insert(d, info);
        }
        self.traits.insert(def, sig);
    }

    /// Finds the intrinsic traits, the comparison traits and the functions the compiler calls in the embedded standard
    /// library.
    pub(super) fn find_lang_items(&mut self) {
        let program = self.program;
        let find = |module: &str, name: &str| -> Option<DefId> {
            let m = program.module_named(module)?;
            match program.module(m).names.get(name) {
                Some(Binding::Def(d)) => Some(*d),
                Some(Binding::Fns(fs)) if fs.len() == 1 => Some(fs[0]),
                _ => None,
            }
        };
        let member = |tr: Option<DefId>, name: &str| -> Option<DefId> {
            program.children(tr?).iter().copied().find(|c| program.def(*c).name == name)
        };
        let (copy, clone, eq, ord) =
            (find("std.prelude", "Copy"), find("std.prelude", "Clone"), find("std.cmp", "Eq"), find("std.cmp", "Ord"));
        let fmt = find("std.fmt", "Fmt");
        let hash = find("std.hash", "Hash");
        let hasher = find("std.hash", "Hasher");
        let (iterator, iterable) = (find("std.prelude", "Iterator"), find("std.prelude", "Iterable"));
        let (iterable_mut, into_iterator) = (find("std.prelude", "IterableMut"), find("std.prelude", "IntoIterator"));
        let (index, index_mut) = (find("std.prelude", "Index"), find("std.prelude", "IndexMut"));
        self.lang = LangItems {
            result: find("std.prelude", "Result"),
            fallible: find("std.prelude", "Fallible"),
            into_result: member(find("std.prelude", "Fallible"), "into_result"),
            from_error: find("std.prelude", "FromError"),
            from_error_fn: member(find("std.prelude", "FromError"), "from_error"),
            copy,
            affine: find("std.prelude", "Affine"),
            clone,
            clone_fn: member(clone, "clone"),
            eq,
            eq_fn: member(eq, "eq"),
            ord,
            cmp_fn: member(ord, "cmp"),
            ordering: find("std.cmp", "Ordering"),
            range: find("std.range", "Range"),
            slice_contains: find("std.cmp", "slice_contains"),
            test_any: find("std.test", "any"),
            hash,
            hash_fn: member(hash, "hash"),
            hasher_write_u64: hasher.and_then(|h| program.assoc_fns(h, "write_u64").first().copied()),
            buffer_swap_remove: find("std.prelude", "buffer_swap_remove"),
            optional_eq: find("std.cmp", "optional_eq"),
            slice_eq: find("std.cmp", "slice_eq"),
            slice_order: find("std.cmp", "slice_order"),
            fmt,
            fmt_fn: member(fmt, "fmt"),
            formatter: find("std.fmt", "Formatter"),
            text_formatter: find("std.fmt", "text_formatter"),
            text_finish: find("std.fmt", "text_finish"),
            error_trace: find("std.fmt", "error_trace"),
            finish_try_print: find(FINISH_TRY_PRINT.0, FINISH_TRY_PRINT.1),
            num: NumMarkers {
                num: find(NUM_MODULE, "num"),
                int: find(NUM_MODULE, "int"),
                signed: find(NUM_MODULE, "signed"),
                unsigned: find(NUM_MODULE, "unsigned"),
                float: find(NUM_MODULE, "float"),
            },
            iter: IterItems {
                iterator,
                next: member(iterator, "next"),
                iterable,
                iter: member(iterable, "iter"),
                iterable_mut,
                iter_mut: member(iterable_mut, "iter_mut"),
                into_iterator,
                into_iter: member(into_iterator, "into_iter"),
            },
            index: IndexItems {
                index,
                index_fn: member(index, "index"),
                index_mut,
                index_mut_fn: member(index_mut, "index_mut"),
            },
        };
    }

    /// The trait named in `impl Trait for T`.
    pub(super) fn impl_trait(&mut self, path: &ast::Path) -> Option<DefId> {
        self.resolve_trait(path, path.span).filter(|d| self.traits.contains_key(d))
    }

    /// The trait `path` names (in an impl, a bound or `@impl(..)`, written at `span`); reports a path that names no
    /// trait.
    pub(super) fn resolve_trait(&mut self, path: &ast::Path, span: Span) -> Option<DefId> {
        let name = super::path_str(path);
        match self.program.resolve_path(self.module, path) {
            Some(Binding::Def(d)) if self.program.def(d).kind == DefKind::Trait => return Some(d),
            Some(Binding::Def(d)) => {
                let kind = self.program.def(d).kind;
                let label = self.def_label(d, format!("`{name}` is declared here as {}", kind.described()));
                let d = self.err(span, format!("`{}` is not a trait", name)).with_label(label).hint("name a trait");
                self.emit(d);
            }
            Some(_) => {
                let d = self.err(span, format!("`{}` is not a trait", name)).hint("name a trait");
                self.emit(d);
            }
            None => {
                let d = self.err(span, format!("cannot find trait `{}` in this scope", name));
                let d = self.unknown_name_hint(d, path, "declare the trait, or import its module with `use`");
                self.emit(d);
            }
        }
        None
    }

    /// Records `impl tr[trait_args] for self_ty` (the impl `def` in `module`), checking the orphan rule
    /// (`docs/language-reference/src/items/traits.md#the-orphan-rule`): the impl must be in the module that declares the trait or
    /// in the module that declares the (nominal) type. liboof may implement its traits for built-in types in any of
    /// its modules, so that only the programs using such a module compile the impl.
    pub(super) fn add_trait_impl(
        &mut self,
        module: ModuleId,
        def: DefId,
        tr: DefId,
        self_ty: TyId,
        trait_args: Vec<TyId>,
    ) {
        let trait_module = self.program.def(tr).module;
        let type_module = match self.kind_of(self_ty) {
            TyKind::Struct { def, .. } | TyKind::Enum { def, .. } | TyKind::Ext { def, .. } => {
                Some(self.program.def(def).module)
            }
            _ => None,
        };
        let library = |m: ModuleId| self.program.module(m).is_library();
        let library_builtin = type_module.is_none() && library(module) && library(trait_module);
        if module != trait_module && type_module != Some(module) && !library_builtin {
            let (tn, ts) = (self.program.def(tr).name.clone(), self.ty_str(self_ty));
            let span = self.program.def(def).span;
            let note = if type_module.is_some() {
                "an impl must be in the module that declares the trait or the type, so that at most one impl exists"
                    .to_string()
            } else {
                format!("`{}` is not a struct or enum, so only the module declaring `{}` can implement it", ts, tn)
            };
            let label = self.def_label(tr, format!("the trait `{tn}` is declared here, in another module"));
            let msg = format!("cannot implement the foreign trait `{}` for the foreign type `{}`", tn, ts);
            let d = self
                .err(span, msg)
                .with_label(label)
                .note(note)
                .hint("move the impl into the module of the trait or of the type, or wrap the type in a struct of \
                       this module");
            self.emit(d);
        }
        let generics = self.generics.clone();
        let members = HashMap::new();
        self.trait_impls.push(TraitImpl { def, module, trait_: tr, generics, self_ty, trait_args, members });
    }

    // --------------------------------------------------------------------------------------------
    // impl rules
    // --------------------------------------------------------------------------------------------

    /// Checks every trait impl against its trait (`docs/language-reference/src/items/traits.md#trait-impls`) and records which
    /// function implements which member; then reports conflicting impls.
    pub(super) fn trait_impl_rules(&mut self) {
        self.lower_opaque_rets();
        self.lower_supertrait_args();
        for i in 0..self.trait_impls.len() {
            let (def, module, tr, self_ty) = {
                let imp = &self.trait_impls[i];
                (imp.def, imp.module, imp.trait_, imp.self_ty)
            };
            self.enter_generic_item(module, def);
            let fns: Vec<DefId> = self.program.impls.iter().find(|x| x.def == def).map(|x| x.fns.clone()).unwrap_or_default();
            self.bind_opaque_args(i, &fns);
            let trait_args = self.trait_impls[i].trait_args.clone();
            let mut members = HashMap::new();
            for f in fns {
                if let Some(m) = self.check_impl_member(tr, (self_ty, &trait_args), f)
                    && members.insert(m, f).is_some()
                {
                    let span = self.program.def(f).span;
                    let first = self.def_label(members[&m], "first defined here");
                    let d = self
                        .err(span, format!("`{}` is defined more than once in this impl", self.program.def(f).name))
                        .with_label(first)
                        .hint("remove one of the definitions");
                    self.emit(d);
                }
            }
            self.report_missing_members(def, tr, (self_ty, &trait_args), &members);
            self.check_intrinsic_conflict(def, tr, self_ty);
            self.trait_impls[i].members = members;
        }
        self.report_conflicting_impls();
        self.check_opaque_impls();
        self.check_impl_requirements();
    }

    /// Checks the impl function `f` (in `impl tr[trait_args] for self_ty`) against the trait member of the same
    /// name; returns that member.
    fn check_impl_member(&mut self, tr: DefId, (self_ty, trait_args): (TyId, &[TyId]), f: DefId) -> Option<DefId> {
        let info = &self.fn_items[&f];
        let (item, sig) = (info.item, &info.f.sig);
        let name = sig.name.name.clone();
        if item.is_pub {
            let msg = "`pub` is not allowed on the members of a trait impl (they have the trait's visibility)";
            let d = self
                .err(item.span, msg)
                .hint("remove `pub`");
            self.emit(d);
        }
        let trait_name = self.program.def(tr).name.clone();
        let Some(member) = self.trait_member(tr, &name) else {
            let members: Vec<String> =
                self.program.children(tr).iter().map(|m| self.program.def(*m).name.clone()).collect();
            let label = self.def_label(tr, format!("the trait `{trait_name}` is declared here"));
            let d = self
                .err(sig.name.span, format!("`{}` is not a member of the trait `{}`", name, trait_name))
                .with_label(label)
                .note("an impl of a trait defines the members of the trait only");
            let d = self.suggestion_hint(
                d,
                &name,
                members.iter().map(String::as_str),
                "move helper functions into an inherent impl of the type (`impl T { .. }`)",
            );
            self.emit(d);
            return None;
        };
        if !sig.generics.is_empty() {
            let d = self
                .err(sig.name.span, "the functions of a trait impl cannot have type parameters of their own")
                .note("the signature of a member is given by the trait")
                .hint("remove the type parameters");
            self.emit(d);
        }
        let provided = self.traits[&tr].provided.contains(&member);
        match (provided, sig.is_override) {
            (true, false) => {
                let label = self.def_label(member, format!("`{trait_name}::{name}` is provided here"));
                let d = self
                    .err(sig.name.span, format!("`{name}` redefines the provided function `{trait_name}::{name}`"))
                    .with_label(label)
                    .note("redefining a provided function must be explicit, so that it does not happen by accident")
                    .hint(format!("mark the redefinition `override`: `override .. {}(..)`", name));
                self.emit(d);
            }
            (false, true) => {
                let label = self.def_label(member, format!("`{trait_name}::{name}` is declared here without a body"));
                let msg =
                    format!("`override` on `{name}`, which does not replace a provided function of `{trait_name}`");
                let d = self.err(sig.span, msg).with_label(label).hint("remove `override`");
                self.emit(d);
            }
            _ => {}
        }
        let expected = self.member_sig_for(member, self_ty, trait_args);
        let actual = self.fns[&f].clone();
        let mut problems = Vec::new();
        if expected.receiver != actual.receiver {
            problems.push("it is a different kind of function (method, mutating method or associated function)");
        }
        let (ep, ap): (Vec<TyId>, Vec<TyId>) =
            (expected.params.iter().map(|p| p.ty).collect(), actual.params.iter().map(|p| p.ty).collect());
        if ep != ap {
            problems.push("the parameter types differ");
        }
        if expected.ret != actual.ret {
            problems.push("the return types differ");
        }
        if expected.is_unsafe != actual.is_unsafe {
            problems.push("`unsafe` differs");
        }
        match (actual.error_ty, expected.error_ty) {
            // (a smaller set that the trait's stores in another form is converted by an adapter, `Mono::adapt_error_ty`)
            (Some(a), Some(e)) if !self.error_fits(a, e) && !self.set_subset(a, e) => {
                problems.push("its errors are not a part of the trait's (a single error type that is no enum must be the trait's)");
            }
            (Some(_), None) => problems.push("it has an error clause but the trait's function cannot fail"),
            _ => {}
        }
        if !problems.is_empty() {
            let want = self.sig_display(&name, &expected);
            let d = Diag::error(self.module, sig.span, format!("`{}` does not match its declaration in `{}`", name, trait_name))
                .note(problems.join("; "))
                .note(format!("expected `{}`", want));
            self.diags.push(d);
        }
        Some(member)
    }

    /// The signature of the trait member `member` for the implementing type `self_ty` and the trait arguments
    /// `trait_args` (of a generic trait).
    pub(super) fn member_sig_for(
        &mut self,
        member: DefId,
        self_ty: TyId,
        trait_args: &[TyId],
    ) -> crate::datastructures::types::sigs::FnSig {
        let mut sig = self.fns[&member].clone();
        let mut args = vec![self_ty];
        args.extend_from_slice(trait_args);
        for p in &mut sig.params {
            p.ty = self.types.subst(p.ty, &args);
        }
        sig.ret = self.types.subst(sig.ret, &args);
        sig.error_ty = sig.error_ty.map(|e| self.types.subst(e, &args));
        sig.result = self.types.subst(sig.result, &args);
        sig.self_ty = Some(self_ty);
        sig
    }

    /// `R .name(A a) !E` for diagnostics.
    fn sig_display(&mut self, name: &str, sig: &crate::datastructures::types::sigs::FnSig) -> String {
        let params: Vec<String> = sig.params.iter().map(|p| format!("{} {}", self.ty_str(p.ty), p.name)).collect();
        let prefix = match sig.receiver {
            Some(true) => "mut.",
            Some(false) => ".",
            None => "",
        };
        let error = sig.error_ty.map(|e| format!(" !{}", self.ty_str(e))).unwrap_or_default();
        format!("{} {}{}({}){error}", self.ty_str(sig.ret), prefix, name, params.join(", "))
    }

    /// Every required function of the trait must be defined by the impl.
    fn report_missing_members(
        &mut self,
        def: DefId,
        tr: DefId,
        (self_ty, trait_args): (TyId, &[TyId]),
        members: &HashMap<DefId, DefId>,
    ) {
        let sig = self.traits[&tr].clone();
        let missing: Vec<DefId> =
            sig.members.iter().copied().filter(|m| !sig.provided.contains(m) && !members.contains_key(m)).collect();
        if missing.is_empty() {
            return;
        }
        let (tn, ts) = (self.program.def(tr).name.clone(), self.ty_str(self_ty));
        let msg = format!("the impl of `{}` for `{}` is missing required functions", tn, ts);
        let mut d = Diag::error(self.module, self.program.def(def).span, msg);
        for m in missing {
            let name = self.program.def(m).name.clone();
            let msig = self.member_sig_for(m, self_ty, trait_args);
            let shown = self.sig_display(&name, &msig);
            let label = self.def_label(m, format!("`{shown}` is declared here"));
            d = d.note(format!("missing `{}`", shown)).with_label(label);
        }
        let d = d.hint("define every required function of the trait in the impl");
        self.diags.push(d);
    }

    /// Impls of the intrinsic traits that the language already provides: `Clone` of copy types, `Eq` of types with a
    /// built-in `==`, every trait of the structs and enums declared `@impl(..)` with it, and `Clone`, `Eq` and `Fmt` of
    /// tuples (D153), `Eq` and `Ord` of sequences.
    fn check_intrinsic_conflict(&mut self, def: DefId, tr: DefId, self_ty: TyId) {
        let span = self.program.def(def).span;
        let ts = self.ty_str(self_ty);
        let lang = self.lang;
        if matches!(self.kind_of(self_ty), TyKind::Tuple(_)) && [lang.clone, lang.eq, lang.fmt].contains(&Some(tr)) {
            let tn = self.program.def(tr).name.clone();
            let d = self
                .err(span, format!("tuples cannot implement `{tn}` explicitly"))
                .note(format!("the language implements `{tn}` for every tuple whose elements implement it, element by element"))
                .hint("remove the impl; to format or compare differently, wrap the tuple in a struct of your own");
            self.emit(d);
            return;
        }
        let sequence = matches!(self.kind_of(self_ty), TyKind::Array { .. } | TyKind::Buffer(_) | TyKind::Slice { .. });
        if sequence && [lang.eq, lang.ord].contains(&Some(tr)) {
            let tn = self.program.def(tr).name.clone();
            let d = self
                .err(span, format!("`{ts}` cannot implement `{tn}` explicitly"))
                .note(format!(
                    "the language implements `{tn}` for every array, growable array and slice whose elements implement \
                     it, like the operators: element by element (`==`), lexicographically (`<`)"
                ))
                .hint(format!("remove the impl, and implement `{tn}` for the element type if it lacks it"));
            self.emit(d);
            return;
        }
        if Some(tr) == self.lang.clone && self.is_copy(self_ty) {
            let d = self
                .err(span, format!("`{}` is a copy type and cannot implement `Clone` explicitly", ts))
                .note("copy types are cloned by copying");
            let adt = match self.kind_of(self_ty) {
                TyKind::Struct { def, .. } | TyKind::Enum { def, .. } => Some(def),
                _ => None,
            };
            let inferred = adt.filter(|d| self.type_decl(*d) == Some(TypeDecl::Inferred));
            let d = match inferred {
                Some(ty_def) => {
                    let label = self.def_label(ty_def, "copied, since all its fields can be copied and it has no destructor");
                    d.with_label(label).hint(
                        "remove the impl, or declare the type `@affine` if its values must not be copied without calling `clone`",
                    )
                }
                None => d.hint("remove the impl"),
            };
            self.emit(d);
            return;
        }
        self.check_derived_and_explicit(def, tr, self_ty);
        if Some(tr) == self.lang.eq && self.supports_eq(self_ty) && !self.is_error_or_never(self_ty) {
            let d = self
                .err(span, format!("`{}` implements `Eq` already (`==` is built in)", ts))
                .hint("remove the impl");
            self.emit(d);
        }
    }

    /// Reports the impl `def` of the trait `tr` for a struct or enum `self_ty` that `@impl(tr)` asks the compiler to
    /// implement it for. This holds for every trait that can be derived, and also if the impl covers only some instances:
    /// monomorphization prefers an impl to the derived functions and relies on the bounds that were checked for it here.
    fn check_derived_and_explicit(&mut self, def: DefId, tr: DefId, self_ty: TyId) {
        let (TyKind::Struct { def: ty_def, .. } | TyKind::Enum { def: ty_def, .. }) = self.kind_of(self_ty) else { return };
        if !self.derives(ty_def, tr) {
            return;
        }
        let (ts, tn) = (self.ty_str(self_ty), self.program.def(tr).name.clone());
        let label = self.def_label(ty_def, format!("`{ts}` is declared here"));
        let d = self
            .err(self.program.def(def).span, format!("`{ts}` is declared `@impl({tn})` and cannot implement `{tn}` explicitly too"))
            .with_label(label)
            .hint(format!("remove `{tn}` from `@impl(..)`, or remove this impl"));
        self.emit(d);
    }

    /// At most one impl of a trait for a type and trait arguments (`docs/language-reference/src/items/traits.md#the-orphan-rule`,
    /// rule 4). Impls whose self types could match a common type conflict (type parameters match anything), unless
    /// they implement a generic trait with declared arguments that cannot match (`FromError[FsErr]` and
    /// `FromError[NetErr]` are different traits for a type; the hidden arguments are chosen by the impl).
    fn report_conflicting_impls(&mut self) {
        for j in 0..self.trait_impls.len() {
            for i in 0..j {
                let (a, b) = (&self.trait_impls[i], &self.trait_impls[j]);
                if a.trait_ != b.trait_ || !self.may_overlap(a.self_ty, b.self_ty) {
                    continue;
                }
                let declared = self.traits.get(&a.trait_).map_or(0, |t| t.params);
                let args = a.trait_args.iter().zip(&b.trait_args).take(declared);
                if args.clone().any(|(x, y)| !self.may_overlap(*x, *y)) {
                    continue;
                }
                let (tr, ty, first, second, module) = (b.trait_, b.self_ty, a.def, b.def, b.module);
                let trait_args = b.trait_args.clone();
                let (tn, ts) = (self.trait_str(tr, &trait_args), self.ty_str(ty));
                let first_module = self.program.def(first).module;
                let d = Diag::error(module, self.program.def(second).span, format!("conflicting implementations of `{}` for `{}`", tn, ts))
                    .label(first_module, self.program.def(first).span, "the other implementation");
                self.diags.push(d);
            }
        }
    }

    /// Whether two impl self types may denote a common type: equal up to type parameters, which match anything.
    pub(super) fn may_overlap(&self, a: TyId, b: TyId) -> bool {
        if a == b {
            return true;
        }
        let (ka, kb) = (self.types.kind(a), self.types.kind(b));
        match (ka, kb) {
            (TyKind::Param { .. }, _) | (_, TyKind::Param { .. }) => true,
            (TyKind::Struct { def: d1, args: a1 }, TyKind::Struct { def: d2, args: a2 })
            | (TyKind::Enum { def: d1, args: a1 }, TyKind::Enum { def: d2, args: a2 })
            | (TyKind::Ext { def: d1, args: a1 }, TyKind::Ext { def: d2, args: a2 }) => {
                d1 == d2 && a1.iter().zip(a2).all(|(x, y)| self.may_overlap(*x, *y))
            }
            (TyKind::Optional(x), TyKind::Optional(y))
            | (TyKind::Buffer(x), TyKind::Buffer(y))
            | (TyKind::Future(x), TyKind::Future(y)) => self.may_overlap(*x, *y),
            (TyKind::Array { elem: x, len: lx }, TyKind::Array { elem: y, len: ly }) => {
                self.lengths_may_overlap(*lx, *ly) && self.may_overlap(*x, *y)
            }
            (TyKind::Tuple(xs), TyKind::Tuple(ys)) => {
                xs.same_shape(ys) && xs.iter().zip(ys).all(|(x, y)| self.may_overlap(*x, *y))
            }
            (TyKind::Owner { mutable: mx, target: x }, TyKind::Owner { mutable: my, target: y })
            | (TyKind::Link { mutable: mx, target: x }, TyKind::Link { mutable: my, target: y })
            | (TyKind::Slice { mutable: mx, elem: x }, TyKind::Slice { mutable: my, elem: y }) => {
                mx == my && self.may_overlap(*x, *y)
            }
            (TyKind::Raw { mutable: mx, own: ox, target: x }, TyKind::Raw { mutable: my, own: oy, target: y }) => {
                mx == my && ox == oy && self.may_overlap(*x, *y)
            }
            (TyKind::Sync { writable: wx, inner: x }, TyKind::Sync { writable: wy, inner: y }) => {
                wx == wy && self.may_overlap(*x, *y)
            }
            (TyKind::Result { ok: x, err: e }, TyKind::Result { ok: y, err: f }) => {
                self.may_overlap(*x, *y) && self.may_overlap(*e, *f)
            }
            (TyKind::Fn(f), TyKind::Fn(g)) => {
                let errors = match (f.error_ty, g.error_ty) {
                    (Some(x), Some(y)) => self.may_overlap(x, y),
                    (x, y) => x == y,
                };
                errors
                    && f.is_unsafe == g.is_unsafe
                    && f.caps == g.caps
                    && f.params.len() == g.params.len()
                    && self.may_overlap(f.ret, g.ret)
                    && f.params.iter().zip(&g.params).all(|(x, y)| self.may_overlap(*x, *y))
                    && f.conds.len() == g.conds.len()
                    && f.conds.iter().zip(&g.conds).all(|(x, y)| self.conditions_may_overlap(x.as_ref(), y.as_ref()))
            }
            // the values of two sets with parameters may become the same ones in any order
            (TyKind::EnumSet(_), TyKind::EnumSet(_)) | (TyKind::ConstExpr { .. }, _) | (_, TyKind::ConstExpr { .. }) => {
                self.types.has_params(a) || self.types.has_params(b)
            }
            _ => false,
        }
    }

    /// Whether two preconditions of a parameter of function types may be the same one.
    fn conditions_may_overlap(&self, a: Option<&CondExpr>, b: Option<&CondExpr>) -> bool {
        let (Some(a), Some(b)) = (a, b) else { return a.is_none() && b.is_none() };
        let ((a, of_a), (b, of_b)) = (a.split_types(), b.split_types());
        a == b && of_a.iter().zip(&of_b).all(|(x, y)| self.may_overlap(*x, *y))
    }

    /// Whether two array lengths of impl self types may be the same number.
    fn lengths_may_overlap(&self, a: ArrayLen, b: ArrayLen) -> bool {
        a == b || matches!(a, ArrayLen::Generic(_)) || matches!(b, ArrayLen::Generic(_))
    }

    // --------------------------------------------------------------------------------------------
    // method lookup
    // --------------------------------------------------------------------------------------------

    /// The traits usable for a receiver (or `T::f` path) of type `ty` that have a member named `name`: the bounds of
    /// a type parameter; otherwise the traits in scope and their supertraits that are implemented for the type, slices included
    /// (`impl Hash for []char`). Trait impls of link types are not considered: method syntax looks through links to
    /// their targets.
    pub(super) fn trait_members_named(&mut self, ty: TyId, name: &ast::Ident, methods: bool) -> Vec<DefId> {
        let ty = self.resolve(ty);
        let traits: Vec<DefId> = match self.kind_of(ty) {
            TyKind::Param { index, .. } => {
                let mut bounds = self.generics.params[index as usize].bounds.clone();
                // a `Copy` bound implies `Clone`
                if let (Some(copy), Some(clone)) = (self.lang.copy, self.lang.clone)
                    && bounds.contains(&copy)
                {
                    bounds.push(clone);
                }
                // a numeric marker bound implies `Clone`, `Eq`, `Ord` and `Fmt`
                if self.lang.num.strongest(&bounds).is_some() {
                    bounds.extend([self.lang.clone, self.lang.eq, self.lang.ord, self.lang.fmt].into_iter().flatten());
                }
                bounds
            }
            TyKind::Link { .. } | TyKind::Error => return vec![],
            _ => self.traits_in_scope(name.span),
        };
        let mut out = Vec::new();
        for tr in traits {
            let Some(member) = self.trait_member(tr, &name.name) else { continue };
            let is_method = self.fns.get(&member).is_some_and(|s| s.receiver.is_some());
            if is_method == methods && (matches!(self.kind_of(ty), TyKind::Param { .. }) || self.implements(ty, tr)) {
                out.push(member);
            }
        }
        out
    }

    /// The traits in scope at `at`, in the order of their declaration, and their supertraits: a trait in scope brings them
    /// into scope (D-2026-12-22o).
    pub(super) fn traits_in_scope(&self, at: Span) -> Vec<DefId> {
        let mut traits: Vec<DefId> = self.traits.keys().copied().filter(|t| self.sees_trait(*t, at)).collect();
        traits.sort();
        self.with_supertraits(traits)
    }

    /// Whether the trait `tr` itself is in scope at `at` in the code being checked: in the module where the code was written
    /// (in generated code, the generator's or the user's), or as the trait that the enclosing impl implements, which the
    /// author of the impl named.
    pub(super) fn sees_trait(&self, tr: DefId, at: Span) -> bool {
        let expansions = &self.program.expansions;
        self.trait_impl == Some(tr) && !expansions.is_spliced(self.module, at)
            || self.program.trait_in_scope(expansions.scope_at(self.module, at), tr)
    }

    /// The member `name` of the trait `tr`.
    pub(super) fn trait_member(&self, tr: DefId, name: &str) -> Option<DefId> {
        self.program.children(tr).iter().copied().find(|m| self.program.def(*m).name == name)
    }

    /// The trait of a trait member function.
    pub(super) fn member_trait(&self, f: DefId) -> Option<DefId> {
        self.fn_items.get(&f).and_then(|i| i.trait_decl)
    }
}
