//! Item collection (phase 1), checking the bodies of all items (phases 3 and 4) and the rules for `main`
//! (`docs/language-reference/src/items/index.md`, `docs/language-reference/src/items/functions.md`).

use std::collections::{BTreeMap, HashSet};

use super::body::BodyCx;
use super::consts::{ConstScan, InitDeps};
use super::ctors::CTOR_NAME;
use super::init_order::runtime_inits;
use super::reached_bodies::named_fns;
use super::{Checker, FnInfo, ImplInfo};
use super::expr::is_builtin_receiver;
use crate::passes::resolver::Layer;
use crate::datastructures::const_values::ConstSite;
use crate::datastructures::instrumentation::StaticDecl;
use crate::datastructures::ir::{ast, hir};
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::generics::Generics;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::{Binding, DROP};

impl<'p> Checker<'p> {
    // --------------------------------------------------------------------------------------------
    // collection
    // --------------------------------------------------------------------------------------------

    pub(super) fn collect_items(&mut self) {
        let program = self.program;
        self.collect_helper_names();
        for m in &program.modules {
            self.enter_module(m.id);
            self.check_module_attrs(&m.ast.attrs);
            let module_static = self.static_mode(&m.ast.attrs);
            self.module_static.insert(m.id, module_static);
            // the traits first, so that bounds can tell generic traits
            for item in m.ast.items.iter().filter(|i| matches!(i.kind, ast::ItemKind::Trait(_))) {
                self.collect_item(m.id, item, false);
            }
        }
        self.resolve_supertraits();
        self.trait_member_generics();
        for m in &program.modules {
            self.enter_module(m.id);
            for item in m.ast.items.iter().filter(|i| !matches!(i.kind, ast::ItemKind::Trait(_))) {
                self.collect_item(m.id, item, false);
            }
        }
        self.find_lang_items();
        self.add_implicit_bounds();
        self.collect_generators();
        self.collect_impl_requests();
    }

    fn collect_item(&mut self, module: ModuleId, item: &'p ast::Item, in_extern: bool) {
        self.check_item_attrs(item);
        match &item.kind {
            ast::ItemKind::Use(_) => {}
            ast::ItemKind::Attr(a) => self.helper_decls.push((module, a)),
            ast::ItemKind::Alias(a) | ast::ItemKind::UnionEnum(a) => {
                if let Some(d) = self.def_of(module, item.id) {
                    self.declare_named_type(d, a, "alias");
                    self.alias_items.insert(d, (module, item, a));
                }
            }
            ast::ItemKind::Ext(e) => self.collect_ext(module, item, e),
            ast::ItemKind::Trait(t) => {
                self.reject_primitive_name(&t.name, "a trait");
                self.collect_trait(module, item, t)
            }
            ast::ItemKind::Struct(s) => {
                self.reject_primitive_name(&s.name, "a struct");
                if s.opaque {
                    let d = self
                        .err(s.name.span, format!("the struct `{}` has no field list", s.name.name))
                        .note("a declaration without fields (`struct File`) is only allowed in the SAL interface \
                               modules (`liboof/sal/api/`), where each port supplies the fields")
                        .hint(format!("write `struct {}()` for a struct without fields", s.name.name));
                    self.emit(d);
                }
                if let Some(d) = self.def_of(module, item.id) {
                    self.declare_generics(d, &Generics::default(), &s.generics);
                    if let Some(a) = item.attrs.iter().find(|a| a.name.name == "pub_init") {
                        self.error_because(
                            a.name.span,
                            "`@pub_init` no longer exists",
                            "the field-wise constructor is public if the type and all its fields are `pub`",
                            "remove `@pub_init`; declare the fields `pub`, or a constructor `pub Self init(..)`",
                        );
                    }
                    self.struct_items.insert(d, (module, item, s));
                }
            }
            ast::ItemKind::Enum(e) => {
                self.reject_primitive_name(&e.name, "an enum");
                if let Some(d) = self.def_of(module, item.id) {
                    self.declare_generics(d, &Generics::default(), &e.generics);
                    self.enum_items.insert(d, (module, item, e));
                }
            }
            ast::ItemKind::Static(s) => {
                if let Some(d) = self.def_of(module, item.id) {
                    self.static_items.insert(d, (module, item, s));
                }
            }
            ast::ItemKind::Fn(f) => {
                if let Some(d) = self.def_of(module, item.id) {
                    if in_extern && !f.sig.generics.is_empty() {
                        self.error_because(
                            f.sig.name.span,
                            "functions in an `extern` block cannot be generic",
                            "a C function has one signature",
                            "declare one extern function per type",
                        );
                    }
                    self.declare_generics(d, &Generics::default(), &f.sig.generics);
                    let info = FnInfo {
                        module,
                        item,
                        f,
                        self_def: None,
                        self_ty: None,
                        is_extern: in_extern,
                        impl_static: StaticDecl::default(),
                        trait_decl: None,
                        trait_impl: None,
                        provided: false,
                    };
                    self.fn_items.insert(d, info);
                }
            }
            ast::ItemKind::Extern(ext) => {
                for member in &ext.items {
                    match &member.kind {
                        ast::ItemKind::Fn(_) => self.collect_item(module, member, true),
                        _ => self.error_hint(
                            member.span,
                            "only functions can be declared in an `extern` block",
                            "move the item out of the `extern` block",
                        ),
                    }
                }
            }
            ast::ItemKind::Impl(imp) => {
                if let Some(def) = self.def_of(module, item.id) {
                    let params = self.impl_params(imp);
                    self.declare_generics(def, &Generics::default(), &params);
                    self.impl_items.push(ImplInfo { module, item, imp, def });
                }
            }
        }
    }

    /// Records the type parameters of `def` (if it has any, inherited ones included).
    fn declare_generics(&mut self, def: DefId, inherited: &Generics, params: &[ast::GenericParam]) -> Generics {
        let g = self.lower_generics(inherited, params);
        if !g.is_empty() {
            self.item_generics.insert(def, g.clone());
        }
        g
    }

    /// Collects the self types of all impls (`docs/language-reference/src/items/traits.md`) and their members. Runs after all
    /// items are collected, because a self type may name any struct or enum.
    pub(super) fn collect_impls(&mut self) {
        for i in 0..self.impl_items.len() {
            let ImplInfo { module, item, imp, def } = self.impl_items[i];
            self.imply_bounds(def, module, &[&imp.self_ty]);
            self.enter_generic_item(module, def);
            let self_ty = self.lower_ty(&imp.self_ty);
            let self_def = match self.kind_of(self_ty) {
                TyKind::Struct { def, .. } | TyKind::Enum { def, .. } | TyKind::Ext { def, .. } => Some(def),
                _ => None,
            };
            let trait_ = match &imp.trait_ {
                Some(path) => match self.impl_trait(path) {
                    Some(tr) => Some(tr),
                    None => continue,
                },
                None => None,
            };
            if !self.check_impl_params(imp, self_ty) {
                continue;
            }
            let trait_impl = match trait_ {
                Some(tr) if Some(tr) == self.lang.copy => {
                    self.error_notes(
                        item.span,
                        "`Copy` cannot be implemented explicitly",
                        vec![
                            "the copy types are the primitive types, links, the types declared `@copy`, and arrays \
                             and optionals of copy types"
                                .into(),
                            "hint: declare the type as `@copy struct` or `@copy enum` to make it a copy type".into(),
                        ],
                    );
                    continue;
                }
                Some(tr) if self.lang.num.class_of(tr).is_some() => {
                    let name = self.program.def(tr).name.clone();
                    let note = self.marker_note(tr).unwrap_or_default();
                    let label = self.def_label(tr, format!("`{name}` is a numeric marker trait of `cix.num`"));
                    let d = self
                        .err(item.span, format!("`{name}` cannot be implemented explicitly"))
                        .with_label(label)
                        .note(note)
                        .note("the numeric marker traits future machine numbers: one register, built-in operators")
                        .hint("declare a trait of your own for the operations the type needs");
                    self.emit(d);
                    continue;
                }
                Some(tr) if Some(tr) == self.lang.affine => {
                    self.error_notes(
                        item.span,
                        "`Affine` cannot be implemented explicitly",
                        vec![
                            "a type is affine if its values may be destroyed implicitly everywhere: copy types, \
                             structs and enums declared without `@linear`, and types with an `@implicit pub` destructor"
                                .into(),
                            "hint: remove `@linear` from the type's declaration, or give it an `@implicit pub u0 \
                             drop(Self self)`"
                                .into(),
                        ],
                    );
                    continue;
                }
                Some(tr) => {
                    let trait_args = self.impl_trait_args(imp, tr);
                    self.add_trait_impl(module, def, tr, self_ty, trait_args);
                    Some(tr)
                }
                None => {
                    if !self.check_inherent_impl(module, imp, self_ty, self_def) {
                        continue;
                    }
                    None
                }
            };
            let impl_static = self.static_mode(&item.attrs);
            let impl_generics = self.generics.clone();
            for member in &imp.items {
                self.check_item_attrs(member);
                let ast::ItemKind::Fn(f) = &member.kind else { continue };
                let Some(d) = self.def_of(module, member.id) else { continue };
                self.declare_generics(d, &impl_generics, &f.sig.generics);
                if trait_impl.is_none() {
                    self.imply_fn_bounds(d, module, &f.sig);
                }
                if trait_impl.is_none() && self_def.is_none() {
                    self.builtin_methods.push(d);
                }
                let info = FnInfo {
                    module,
                    item: member,
                    f,
                    self_def,
                    self_ty: Some(self_ty),
                    is_extern: false,
                    impl_static,
                    trait_decl: None,
                    trait_impl,
                    provided: imp.provided,
                };
                self.fn_items.insert(d, info);
            }
        }
    }

    /// An inherent impl must be in the module that declares its struct or enum, or be one of `std` for a type of
    /// `sal` that the impl's module re-exports. Its type may be any instance of a generic one, also a concrete or
    /// partially concrete one (`impl Node[u32]`, `impl Pair[T, u8]`, D131). The built-in types (sequences, numbers,
    /// `char`, `u1`) get methods from the standard library only (D198, D202): `impl []char` in `std.str`,
    /// `impl[T: int] T` in `std.num`.
    fn check_inherent_impl(&mut self, module: ModuleId, imp: &ast::ImplItem, self_ty: TyId, self_def: Option<DefId>) -> bool {
        let Some(self_def) = self_def else {
            if is_builtin_receiver(&self.kind_of(self_ty)) {
                return self.check_builtin_impl(module, imp, self_ty);
            }
            if let Some(union) = self.union_enum_of(self_ty) {
                let name = self.program.def(union).name.clone();
                self.error_because(
                    imp.self_ty.span,
                    format!("the union enum `{name}` cannot have methods yet"),
                    "a union enum takes its variants from its members; methods for it are not supported yet",
                    format!("write a function that takes a `{name}`"),
                );
            } else if !self.is_error_or_never(self_ty) {
                self.error_because(
                    imp.self_ty.span,
                    "the type of an inherent `impl` must be a struct, an enum or an `ext` type",
                    "only traits can be implemented for other types",
                    "implement a trait for the type (`impl Trait for T`), or make a type of it with `ext T as Name`",
                );
            }
            return false;
        };
        if self.program.def(self_def).module != module && !self.extends_reexported_sal_type(module, imp, self_def) {
            let name = self.program.def(self_def).name.clone();
            let label = self.def_label(self_def, format!("`{name}` is declared here, in another module"));
            let d = self
                .err(imp.self_ty.span, "an inherent `impl` must be in the module that declares its type")
                .with_label(label)
                .note("the methods of a type are found in its module")
                .hint("move the impl into the module of the type, or declare a trait for the methods");
            self.emit(d);
        }
        true
    }

    /// Whether the impl is one of the standard library for a type of the platform layer that its module re-exports
    /// (`impl File` in `std.fs`, which re-exports `sal.fs::File`): `std` gives the types of `sal` the functions that
    /// build on its own types (`File::open(Path p)`) where it presents them, so the layer below stays independent of
    /// `std`. Such an impl declares neither a constructor nor a destructor; those stay with the type (reported here).
    fn extends_reexported_sal_type(&mut self, module: ModuleId, imp: &ast::ImplItem, self_def: DefId) -> bool {
        let layer = |m: ModuleId| Layer::of_module(&self.program.module(m).name);
        let def = self.program.def(self_def);
        let (type_module, name) = (def.module, def.name.clone());
        let reexported = self.program.module(module).exports.contains(&name)
            && self.program.module(module).names.get(&name) == Some(&Binding::Def(self_def));
        if layer(module) != Some(Layer::Std) || layer(type_module) != Some(Layer::Sal) || !reexported {
            return false;
        }
        for member in &imp.items {
            let ast::ItemKind::Fn(f) = &member.kind else { continue };
            let fn_name = &f.sig.name;
            if fn_name.name == CTOR_NAME || fn_name.name == DROP {
                let label = self.def_label(self_def, format!("`{name}` is declared here"));
                let msg = format!("`{}` of `{name}` must be declared in the module of the type", fn_name.name);
                let d = self
                    .err(fn_name.span, msg)
                    .with_label(label)
                    .note("an impl of `std` for a type of `sal` adds functions, not constructors or destructors")
                    .hint("declare the function in the type's module, or give it another name");
                self.emit(d);
            }
        }
        true
    }

    /// Whether the module may declare an inherent impl of a built-in type: only the modules of `std` may, so that the
    /// methods of the built-in types are the same in every program (D198). An impl for a type parameter must bound it
    /// by a numeric marker trait (`impl T: int`), so that its methods belong to the numbers only, or by a trait that
    /// declares functions (a blanket impl, `impl T: Ord + Copy`, D208), so that they belong to its implementations.
    fn check_builtin_impl(&mut self, module: ModuleId, imp: &ast::ImplItem, self_ty: TyId) -> bool {
        if Layer::of_module(&self.program.module(module).name) == Some(Layer::Std) {
            if let TyKind::Param { index, .. } = self.kind_of(self_ty)
                && !self.admits_impl_for_param(&self.generics.params[index as usize].bounds.clone())
            {
                self.error_because(
                    imp.self_ty.span,
                    "an impl for a type parameter needs a numeric bound or a trait bound",
                    "the methods of such an impl belong to every type the bound admits",
                    "bound the parameter by `num`, `int`, `signed`, `unsigned`, `float`, or by a trait such as `Ord`",
                );
                return false;
            }
            return true;
        }
        self.error_because(
            imp.self_ty.span,
            "only the standard library declares methods of built-in types",
            "the methods of arrays, growable arrays and slices are the same in every program",
            "make a type of it with `ext T as Name` and declare the methods for that type, or declare a trait for them",
        );
        false
    }

    /// Whether `bounds` restrict an impl for a type parameter enough: a numeric marker, or a trait other than the
    /// intrinsic markers `Copy` and `Affine`, which hold for nearly every type.
    fn admits_impl_for_param(&self, bounds: &[DefId]) -> bool {
        let markers = [self.lang.copy, self.lang.affine];
        self.lang.num.strongest(bounds).is_some() || bounds.iter().any(|b| !markers.contains(&Some(*b)))
    }

    /// Every type parameter of an impl must occur in its self type (otherwise calls could not determine it). The
    /// parameters introduced in the header occur there by definition; those of a list (`impl[T]`) may not.
    fn check_impl_params(&mut self, imp: &ast::ImplItem, self_ty: TyId) -> bool {
        let mut used = vec![false; self.generics.len()];
        self.types.visit_ty(self_ty, &mut |k| {
            if let TyKind::Param { index, .. } = k {
                used[*index as usize] = true;
            }
        });
        let mut ok = true;
        for p in &imp.generics {
            let index = self.generics.params.iter().position(|g| g.name == p.name.name);
            if index.is_some_and(|i| !used[i]) {
                self.error_because(
                    p.name.span,
                    format!("the type parameter `{}` does not occur in the type of the impl", p.name.name),
                    "a call of a method could not determine it",
                    "remove the type parameter, or use it in the type of the impl",
                );
                ok = false;
            }
        }
        ok
    }

    // --------------------------------------------------------------------------------------------
    // bodies
    // --------------------------------------------------------------------------------------------

    /// Keeps only the immutable globals whose initializers are constant expressions, while compile-time evaluation
    /// stages (D238): the evaluated functions read no other global. `reads` are the globals that the constant
    /// initializers read; one that reads a global without a value yet (it is not among them) is dropped too, and one
    /// that calls a function (an implicit conversion by a constructor), as the function may do anything. The types of the
    /// dropped ones stay known (`Typed::unknown_statics`): the checks of the
    /// stage judge the functions that read them as the checks of the program do.
    fn keep_constant_statics(&mut self, reads: &InitDeps) {
        let mut kept = HashSet::new();
        // a global comes after those that its initializer reads
        for d in &self.init_order {
            let (_, item, s) = self.static_items[d];
            let has_value = reads.get(d).is_some_and(|reads| reads.iter().all(|(read, _)| kept.contains(read)));
            if has_value && !Self::is_mutable_static(item, s) && named_fns(&self.statics[d].1).is_empty() {
                kept.insert(*d);
            }
        }
        self.statics.retain(|d, _| kept.contains(d));
        self.unknown_statics = self.static_tys.iter().filter(|(d, _)| !kept.contains(*d)).map(|(d, ty)| (*d, *ty)).collect();
        self.init_order.retain(|d| kept.contains(d));
        self.runtime_inits.clear();
    }

    /// The literal of the value `v` of type `ty` that compile-time evaluation computed for the initializer `e` of a
    /// global (D238): the initializer itself was checked when it was evaluated.
    fn computed_literal(&mut self, v: i128, ty: TyId, e: &ast::Expr) -> hir::ExprId {
        let lit = match self.types.kind(ty) {
            TyKind::Char => hir::Lit::Char(v as u8),
            TyKind::Bool => hir::Lit::Bool(v != 0),
            _ => hir::Lit::Int(v as u128),
        };
        self.add_expr(hir::ExprKind::Lit(lit), ty, e.span, e.id)
    }

    /// Checks the initializers of the global variables (`docs/language-reference/src/items/globals.md`): their
    /// types, which of them are constant expressions and which run at run time (D103), that the constant ones do not
    /// depend on each other cyclically, and that every global can be destroyed implicitly.
    pub(super) fn check_statics(&mut self) {
        // while compile-time evaluation stages, a global whose value a later stage computes is not checked (D238)
        let consts = &self.program.consts;
        let pending = |m: ModuleId, s: &ast::StaticItem| {
            consts.staging && consts.pending_within(&self.program.module(m).name, s.value.span)
        };
        let items = self.static_items.iter().map(|(d, (m, i, s))| (*d, *m, *i, *s));
        let items: Vec<_> = items.filter(|(_, m, _, s)| !pending(*m, s)).collect();
        // (first the conditions of all: an initializer may write a global that is declared after it)
        for (def, module, _, s) in &items {
            self.enter_module(*module);
            if let Some(c) = s.cond.as_ref().and_then(|c| self.variable_condition(c, &s.name, self.static_tys[def])) {
                self.static_conds.insert(*def, c);
            }
        }
        let mut scans = BTreeMap::new();
        for (def, module, item, s) in items {
            self.enter_module(module);
            let ty = self.static_tys[&def];
            let mut scan = ConstScan::default();
            self.scan_const(module, &s.value, &mut scan);
            scans.insert(def, scan);
            self.require_destroyable_global(def, ty, item, s);
            self.b = BodyCx::new(def, self.common.unit);
            let value = match self.computed_const(module, s.value.span) {
                Some(ConstSite::Value(v)) => self.computed_literal(v, ty, &s.value),
                _ => self.check_coerce(&s.value, ty),
            };
            let body = self.finish_checked_body(value);
            self.statics.insert(def, (ty, body));
        }
        let runtime = runtime_inits(&scans);
        let deps: InitDeps =
            scans.into_iter().filter(|(d, _)| !runtime.contains(d)).map(|(d, scan)| (d, scan.reads)).collect();
        self.report_init_cycles(&deps);
        self.fold_static_consts();
        self.init_order = self.init_order(&deps, &runtime);
        self.runtime_inits = runtime;
        if self.program.consts.staging {
            self.keep_constant_statics(&deps);
        }
    }

    /// The finished body with the value `value`, of a function, of the initializer of a global or of a default value,
    /// after the checks that need all of it.
    pub(super) fn finish_checked_body(&mut self, value: hir::ExprId) -> hir::Body {
        let mut body = self.finish_body(value);
        self.check_condition_writes(&mut body);
        self.check_field_condition_links(&body);
        self.check_intrinsic_uses(&body);
        body
    }

    /// Checks the body of the function `def` (which has one and is not `extern`).
    pub(super) fn check_fn_body(&mut self, def: DefId) {
        let info = &self.fn_items[&def];
        let (f, self_ty) = (info.f, info.self_ty);
        let Some(block) = &f.body else { return };
        self.enter_fn(def);
        let sig = self.fns[&def].clone();
        self.b = BodyCx::new(def, sig.ret);
        self.b.error_ty = sig.error_ty;
        // a probe of an inferred error set collects the errors instead (D249)
        if self.probing_errors {
            self.b.error_ty = None;
            self.b.infers_errors = true;
        }
        self.b.push_scope();
        if let (Some(mutable), Some(st)) = (sig.receiver, self_ty) {
            let ty = self.types.link(mutable, st);
            let l = self.b.add_local("this", ty, false, hir::LocalKind::This, f.sig.name.span);
            self.b.params.push(l);
            self.b.this_local = Some(l);
        }
        for (p, ast_p) in sig.params.iter().zip(&f.sig.params) {
            let l = self.b.add_local(&p.name, p.ty, p.mutable, hir::LocalKind::Param, ast_p.name.span);
            self.b.info_mut(l).declared_ty = Some(ast_p.ty.span);
            self.b.params.push(l);
            self.check_not_an_item(&p.name, ast_p.name.span);
            self.declare_name(&p.name, l, ast_p.name.span);
        }
        let value = self.check_fn_block(block, sig.ret, &f.sig);
        let post_check = self.post_check(def, &f.sig, sig.ret);
        self.b.pop_scope();
        let mut body = self.finish_checked_body(value);
        body.post_check = post_check;
        if f.constant {
            self.check_constant_value(&body, f.sig.span);
        }
        self.bodies.insert(def, body);
    }

    // --------------------------------------------------------------------------------------------
    // main
    // --------------------------------------------------------------------------------------------

    /// The function `main` of the root module.
    pub(super) fn find_main(&self) -> Option<DefId> {
        match self.program.lookup(self.program.root, "main") {
            Some(Binding::Fns(fs)) => fs.into_iter().find(|f| self.program.def(*f).module == self.program.root),
            _ => None,
        }
    }

    /// `main` must be declared as `u8 main()`, not `pub`, not `unsafe`, without error clause, and not overloaded.
    pub(super) fn check_main(&mut self) {
        let Some(main) = self.find_main() else { return };
        let Some(info) = self.fn_items.get(&main) else { return };
        let (module, item, f) = (info.module, info.item, info.f);
        self.enter_module(module);
        let sig = &self.fns[&main];
        let ok = sig.params.is_empty()
            && sig.ret == self.common.u8
            && !item.is_pub
            && !f.sig.is_unsafe
            && f.sig.generics.is_empty();
        let fallible = sig.error_ty.is_some();
        if !ok {
            self.error_because(
                f.sig.span,
                "invalid signature of `main`",
                "`main` is called by the runtime, which passes no arguments and takes the exit status",
                "declare it as `u8 main()` (not `pub`, not `unsafe`)",
            );
        }
        if fallible {
            self.error_because(
                f.sig.span,
                "`main` cannot have an error clause",
                "no caller could handle the errors of `main`",
                "handle the errors in `main`, e.g. panic on them with `!!`",
            );
        }
        if let Some(Binding::Fns(fs)) = self.program.lookup(module, "main")
            && fs.len() > 1
        {
            let other = fs.iter().copied().find(|d| self.program.def(*d).span != f.sig.name.span);
            let label = other.map(|o| self.def_label(o, "another `main` is declared here"));
            let d = self
                .err(f.sig.name.span, "`main` cannot be overloaded")
                .with_label_opt(label)
                .note("the program starts at the one function `main`")
                .hint("rename the other functions");
            self.emit(d);
        }
    }
}
