//! Item collection: creates the definitions of a module's items (and of their fields, variants and associated
//! functions), declares them in the module namespace and loads the modules that `use` and `ext` items name.

use std::collections::BTreeSet;
use std::sync::Arc;

use super::{ImplInfo, Loader, TypeTarget, library, parsed};
use crate::datastructures::ir::ast::{self, ItemKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, DefKind, ModuleId};
use crate::utils::diag::Diag;

impl Loader<'_> {
    /// Creates definitions for the items of a module and loads the modules it uses.
    pub(super) fn collect(&mut self, module: ModuleId) {
        // intrinsic functions of embedded std modules
        let module_name = self.program.module(module).name.clone();
        for (name, intrinsic) in library::intrinsics(&module_name) {
            let d = self.new_def(DefKind::Fn, name, module, None, !intrinsic.is_internal(), Span::default());
            self.program.intrinsics.insert(d, *intrinsic);
            let ident = ast::Ident { name: name.to_string(), span: Span::default() };
            self.declare(module, &ident, d);
        }

        let ast = Arc::clone(&self.program.modules[module.0 as usize].ast);
        self.prefetch_imports(module, &ast);
        for item in &ast.items {
            self.collect_item(module, item);
        }
    }

    /// Parses the library modules that the `use` items of `module` (with the syntax tree `ast`) load and that are
    /// not loaded yet, in parallel ([`parsed::prefetch_library_modules`]); loading them then finds them parsed.
    fn prefetch_imports(&self, module: ModuleId, ast: &ast::Module) {
        let targets = ast.items.iter().filter_map(|item| match &item.kind {
            ItemKind::Use(u) => self.module_target(module, u.relative, &u.module),
            _ => None,
        });
        let names: BTreeSet<String> = targets
            .map(|(name, _)| name)
            .filter(|n| !self.by_name.contains_key(n) && !self.defers(module, n))
            .collect();
        let sources: Vec<&str> = names.iter().filter_map(|name| self.library.source(name)).collect();
        parsed::prefetch_library_modules(&sources);
    }

    /// Collects one top-level item (or a member of an `extern` block): items that define something get a
    /// definition recorded for their node; `use`, `ext` entries and `extern` blocks only load modules or recurse.
    fn collect_item(&mut self, module: ModuleId, item: &ast::Item) {
        let def = match &item.kind {
            ItemKind::Use(u) => return self.collect_use(module, u, item.span),
            // checked by the type checker, which looks helper attributes up by name (`helper_attrs.rs`)
            ItemKind::Attr(_) => return,
            ItemKind::Alias(a) => self.declare_named_type(DefKind::TypeAlias, module, item, a),
            ItemKind::UnionEnum(u) => self.declare_named_type(DefKind::UnionEnum, module, item, u),
            ItemKind::Ext(ast::ExtItem::Type(e)) => self.declare_named_type(DefKind::Extension, module, item, e),
            ItemKind::Ext(ast::ExtItem::Entries { relative, module: path, entries }) => {
                return self.collect_ext_entries(module, item, *relative, path, entries);
            }
            ItemKind::Struct(s) => self.collect_struct(module, item, s),
            ItemKind::Enum(e) => self.collect_enum(module, item, e),
            ItemKind::Fn(f) => {
                let d = self.declare_item(DefKind::Fn, module, item, &f.sig.name);
                self.collect_param_defaults(module, d, &f.sig.params);
                d
            }
            ItemKind::Static(s) => self.declare_item(DefKind::Static, module, item, &s.name),
            ItemKind::Trait(t) => self.collect_trait(module, item, t),
            ItemKind::Impl(imp) => self.collect_impl(module, item, imp),
            ItemKind::Extern(ext) => return self.collect_extern(module, ext, item.span),
        };
        self.program.node_defs.insert((module, item.id), def);
    }

    /// Creates the definition of an item without members and declares it in the module namespace.
    fn declare_item(&mut self, kind: DefKind, module: ModuleId, item: &ast::Item, name: &ast::Ident) -> DefId {
        let d = self.new_def(kind, &name.name, module, None, item.is_pub, name.span);
        self.declare(module, name, d);
        d
    }

    /// The definition of the name of `<type> as Name` in a `use` or `ext` item.
    fn declare_named_type(&mut self, kind: DefKind, module: ModuleId, item: &ast::Item, n: &ast::NamedType) -> DefId {
        let d = self.declare_item(kind, module, item, &n.name);
        self.program.type_targets.insert(d, TypeTarget::Written(n.target.clone()));
        d
    }

    /// Loads the module a `use` item names; its names are bound later, by `resolve_imports`.
    fn collect_use(&mut self, module: ModuleId, u: &ast::UseItem, span: Span) {
        if self.reject_dependency_path(module, u.relative, &u.module) {
            return;
        }
        let Some((name, file)) = self.module_target(module, u.relative, &u.module) else {
            self.diags.push(
                Diag::error(module, span, "module paths must start with '.', 'src', 'dep', 'std', 'sal' or 'cix'")
                    .note(
                        "'.' names a module relative to the current file, 'src' the directory of the root \
                         module, 'dep' the dependencies, 'std', 'sal' and 'cix' the layers of the library \
                         shipped with the compiler",
                    )
                    .hint("write `use .name`, `use src.a.b`, `use dep.name` or `use std.io`"),
            );
            return;
        };
        self.check_layer_use(module, &name, span);
        if !self.defers(module, &name) {
            self.load_file(name, file, Some((module, span)));
        }
    }

    /// `ext a.b::{T, U as V}`: loads the module and declares one extension type per entry, each targeting the
    /// entry's type in that module (no target if the path is invalid; the error is reported here or at loading).
    fn collect_ext_entries(
        &mut self,
        module: ModuleId,
        item: &ast::Item,
        relative: bool,
        path: &[ast::Ident],
        entries: &[ast::UseEntry],
    ) {
        let target = match self.reject_dependency_path(module, relative, path) {
            true => None,
            false => self.module_target(module, relative, path),
        };
        if let Some((name, file)) = target.clone() {
            self.check_layer_use(module, &name, item.span);
            self.load_file(name, file, Some((module, item.span)));
        }
        for entry in entries {
            let name = entry.bound();
            let d = self.new_def(DefKind::Extension, &name.name, module, None, item.is_pub, name.span);
            if let Some((target_module, _)) = &target {
                let target = TypeTarget::Entry { module: target_module.clone(), name: entry.item_name() };
                self.program.type_targets.insert(d, target);
            }
            self.program.node_defs.insert((module, item.id), d);
            self.declare(module, name, d);
        }
    }

    /// A struct and its fields; a field name declared twice is reported (both fields still get definitions).
    fn collect_struct(&mut self, module: ModuleId, item: &ast::Item, s: &ast::StructItem) -> DefId {
        let d = self.declare_type(DefKind::Struct, module, item, &s.name);
        let mut fields = Vec::new();
        for f in &s.fields {
            self.reject_duplicate(module, &fields, &f.name, "field");
            let fd = self.new_def(DefKind::Field, &f.name.name, module, Some(d), f.is_pub, f.name.span);
            self.program.node_defs.insert((module, f.id), fd);
            fields.push(fd);
        }
        self.collect_field_defaults(module, d, &s.fields);
        self.program.children.insert(d, fields);
        d
    }

    /// Reports the member `name` of a struct or enum (a `what`) if one of the `earlier` members has the same name.
    fn reject_duplicate(&mut self, module: ModuleId, earlier: &[DefId], name: &ast::Ident, what: &str) {
        let Some(first) = earlier.iter().find(|x| self.program.def(**x).name == name.name) else { return };
        let first = self.program.def(*first).span;
        let d = Diag::error(module, name.span, format!("duplicate {what} '{}'", name.name))
            .label(module, first, "first declared here")
            .note(format!("`{}` would mean both {what}s", name.name))
            .hint(format!("rename one of the {what}s"));
        self.diags.push(d);
    }

    /// The definitions of the default values of `fields`, the fields of the struct or variant `owner`.
    fn collect_field_defaults(&mut self, module: ModuleId, owner: DefId, fields: &[ast::FieldDef]) {
        for f in fields {
            self.collect_default(module, owner, &f.name, f.default.as_deref());
        }
    }

    /// The definitions of the default values of `params`, the parameters of the function `owner`.
    fn collect_param_defaults(&mut self, module: ModuleId, owner: DefId, params: &[ast::Param]) {
        for p in params {
            self.collect_default(module, owner, &p.name, p.default.as_deref());
        }
    }

    /// The definition of the default value `default` of the parameter or field `name` of `owner`, if it has one:
    /// named like it, located at the value and recorded for the node of the value.
    fn collect_default(&mut self, module: ModuleId, owner: DefId, name: &ast::Ident, default: Option<&ast::Expr>) {
        let Some(e) = default else { return };
        let d = self.new_def(DefKind::Default, &name.name, module, Some(owner), false, e.span);
        self.program.node_defs.insert((module, e.id), d);
    }

    /// An enum and its variants, which are public if the enum is; a variant name declared twice is reported.
    fn collect_enum(&mut self, module: ModuleId, item: &ast::Item, e: &ast::EnumItem) -> DefId {
        let d = self.declare_type(DefKind::Enum, module, item, &e.name);
        let is_pub = self.program.def(d).is_pub;
        let mut variants = Vec::new();
        for v in &e.variants {
            self.reject_duplicate(module, &variants, &v.name, "variant");
            let vd = self.new_def(DefKind::Variant, &v.name.name, module, Some(d), is_pub, v.name.span);
            self.program.node_defs.insert((module, v.id), vd);
            if let ast::VariantKind::Record(fields) = &v.kind {
                self.collect_field_defaults(module, vd, fields);
            }
            variants.push(vd);
        }
        self.program.children.insert(d, variants);
        d
    }

    /// A trait and its functions, which are always public; other members are ignored here.
    fn collect_trait(&mut self, module: ModuleId, item: &ast::Item, t: &ast::TraitItem) -> DefId {
        let d = self.new_def(DefKind::Trait, &t.name.name, module, None, item.is_pub, t.name.span);
        let mut fns = Vec::new();
        for member in &t.items {
            if let ItemKind::Fn(f) = &member.kind {
                fns.push(self.declare_assoc_fn(module, d, member, &f.sig, true));
            }
        }
        self.program.children.insert(d, fns);
        self.declare(module, &t.name, d);
        d
    }

    /// An impl block and its functions; any other member is reported. The impl itself has no name.
    fn collect_impl(&mut self, module: ModuleId, item: &ast::Item, imp: &ast::ImplItem) -> DefId {
        let d = self.new_def(DefKind::Impl, "<impl>", module, None, false, item.span);
        let mut fns = Vec::new();
        for member in &imp.items {
            if let ItemKind::Fn(f) = &member.kind {
                fns.push(self.declare_assoc_fn(module, d, member, &f.sig, member.is_pub));
            } else {
                let d = Diag::error(module, member.span, "only functions can be declared in an impl")
                    .note("an impl adds functions to a type; fields belong to the struct declaration")
                    .hint("move the item out of the impl");
                self.diags.push(d);
            }
        }
        let info = ImplInfo { def: d, module, trait_: imp.trait_.clone(), self_ty: imp.self_ty.clone(), fns };
        self.program.impls.push(info);
        d
    }

    /// The definition of the function `member` (declared as `sig`) of a trait or impl `owner`; it is not declared in the
    /// module namespace.
    fn declare_assoc_fn(
        &mut self,
        module: ModuleId,
        owner: DefId,
        member: &ast::Item,
        sig: &ast::FnSig,
        is_pub: bool,
    ) -> DefId {
        let fd = self.new_def(DefKind::AssocFn, &sig.name.name, module, Some(owner), is_pub, sig.name.span);
        self.program.node_defs.insert((module, member.id), fd);
        self.collect_param_defaults(module, fd, &sig.params);
        fd
    }

    /// An `extern "C"` block: checks its ABI and layer and collects its members as top-level items.
    fn collect_extern(&mut self, module: ModuleId, ext: &ast::ExternItem, span: Span) {
        if ext.abi != "C" {
            let msg = format!("unsupported ABI \"{}\"; only \"C\" is supported", ext.abi);
            let d = Diag::error(module, span, msg).hint("write `extern \"C\" { .. }`");
            self.diags.push(d);
        }
        self.check_layer_extern(module, ext, span);
        for member in &ext.items {
            self.collect_item(module, member);
        }
    }
}
