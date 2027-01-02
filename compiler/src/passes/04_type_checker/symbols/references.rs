//! The references of the symbol table: every name in the module ASTs, resolved like the type checker resolved it.
//!
//! Item-level names (types, variants, modules, the items of `use`) are resolved in the module namespaces.
//! Names in function bodies are resolved through the typed HIR: every HIR expression keeps the AST node it was
//! created from, so the expression of a path tells whether it named a local, and the expression of a call, method
//! call or field access tells which overload, method or field was chosen. Conditions have no HIR: the names a
//! condition can use besides those of the module come from its declaration.

use crate::datastructures::builtins::{self, Builtin};
use crate::datastructures::ir::ast::{self, ItemKind, NodeId};
use crate::datastructures::ir::attr_args::{WrittenArg, impl_arg, setting_args};
use crate::datastructures::ir::hir::{self, ExprId};
use crate::datastructures::span::Span;
use crate::datastructures::symbols::{Entity, Reference, SymbolTable};
use crate::datastructures::types::def::{DefId, DefKind, ModuleId};
use crate::datastructures::types::sigs::{FieldSig, Typed};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::{Binding, Program};
use crate::utils::fx_hash::FxHashMap;

use super::bodies;

/// Records the references of every module of `program` in `table`, whose declarations are complete.
pub(super) fn record(program: &Program, typed: &Typed, table: &mut SymbolTable) {
    let bodies: FxHashMap<DefId, &hir::Body> = bodies(typed).collect();
    for module in &program.modules {
        let mut walker = Walker {
            program,
            typed,
            bodies: &bodies,
            table,
            module: module.id,
            self_def: None,
            body: None,
            condition_names: FxHashMap::default(),
            coloured: true,
        };
        walker.items(&module.ast.items);
    }
}

/// The checked body whose AST is being walked.
struct BodyScope<'a> {
    owner: DefId,
    body: &'a hir::Body,
    /// the HIR expressions created from each AST node
    origins: FxHashMap<NodeId, Vec<ExprId>>,
    /// the variant that the HIR pattern created from each AST pattern node matches
    pattern_variants: FxHashMap<NodeId, DefId>,
}

impl<'a> BodyScope<'a> {
    fn new(owner: DefId, body: &'a hir::Body) -> Self {
        let mut origins: FxHashMap<NodeId, Vec<ExprId>> = FxHashMap::default();
        for (i, e) in body.exprs.iter().enumerate() {
            origins.entry(e.origin).or_default().push(ExprId(i as u32));
        }
        let pattern_variants = body
            .pats
            .iter()
            .filter_map(|p| match p.kind {
                hir::PatKind::Const(d) | hir::PatKind::Variant { def: d, .. } => Some((p.origin, d)),
                _ => None,
            })
            .collect();
        BodyScope { owner, body, origins, pattern_variants }
    }

    /// The associated constant whose value the HIR expression created from `node` is (D201).
    fn folded_constant(&self, node: NodeId) -> Option<DefId> {
        let exprs = self.origins.get(&node)?;
        self.body.folded_constants.iter().find(|(e, _)| exprs.contains(e)).map(|(_, c)| *c)
    }

    /// The first HIR expression created from `node` for which `f` yields something.
    fn find<T>(&self, node: NodeId, f: impl Fn(&hir::ExprKind) -> Option<T>) -> Option<T> {
        self.origins.get(&node)?.iter().find_map(|e| f(&self.body.expr(*e).kind))
    }
}

struct Walker<'a, 't> {
    program: &'a Program,
    typed: &'a Typed,
    bodies: &'a FxHashMap<DefId, &'a hir::Body>,
    table: &'t mut SymbolTable,
    module: ModuleId,
    /// `Self` in the code being walked (the struct or enum of an inherent impl)
    self_def: Option<DefId>,
    body: Option<BodyScope<'a>>,
    /// what the names of the declaration denote in the condition being walked: parameters, fields, the variable
    condition_names: FxHashMap<String, Entity>,
    /// whether the semantic tokens classify the names being recorded
    coloured: bool,
}

impl<'a> Walker<'a, '_> {
    fn record(&mut self, span: Span, entity: Entity) {
        if let Some(symbol) = self.table.of(entity) {
            self.table.add_reference(Reference { module: self.module, span, symbol, coloured: self.coloured });
        }
    }

    /// Records with `walk` names that keep the colour of the editor's grammar.
    fn uncoloured(&mut self, walk: impl FnOnce(&mut Self)) {
        let outer = std::mem::replace(&mut self.coloured, false);
        walk(self);
        self.coloured = outer;
    }

    fn record_def(&mut self, span: Span, def: DefId) {
        if let Some(builtin) = builtin_of(self.program, def) {
            self.table.add_builtin_use(self.module, span, builtin);
        }
        self.record(span, Entity::Def(def));
    }

    /// The method or field `name` of the expression `node`, which calls or reads no definition of the program: one
    /// that the compiler provides, unless the expression has an error.
    fn builtin_member(&mut self, node: NodeId, name: &ast::Ident) {
        let is_checked = |kind: &hir::ExprKind| (!matches!(kind, hir::ExprKind::Error)).then_some(());
        if let Some(builtin) = builtins::member(&name.name)
            && self.body.as_ref().is_some_and(|scope| scope.find(node, is_checked).is_some())
        {
            self.table.add_builtin_use(self.module, name.span, builtin);
        }
    }

    // --------------------------------------------------------------------------------------------
    // items
    // --------------------------------------------------------------------------------------------

    fn items(&mut self, items: &'a [ast::Item]) {
        for item in items {
            self.impl_requests(&item.attrs);
            self.item(item);
        }
    }

    /// The traits named by `@impl(..)` among `attrs`.
    fn impl_requests(&mut self, attrs: &[ast::Attribute]) {
        for arg in attrs.iter().filter(|a| a.name.name == "impl").flat_map(|a| &a.args) {
            let Some((path, settings)) = impl_arg(arg) else { continue };
            self.item_path(path);
            self.settings(path, settings.unwrap_or_default());
        }
    }

    /// The names of the settings `args` for the generator of the trait `path`: they are its parameters.
    fn settings(&mut self, path: &ast::Path, args: &[ast::Arg]) {
        let Some(Binding::Def(tr)) = self.program.resolve_path(self.module, path) else { return };
        let Some(generator) = self.typed.annotations.generators.get(&tr) else { return };
        let params = self.param_names(generator.func);
        for arg in setting_args(args) {
            if let WrittenArg::Named { name, .. } | WrittenArg::Flag(name) = arg
                && let Some(param) = params.get(&name.name)
            {
                self.record(name.span, *param);
            }
        }
    }

    fn def_of(&self, node: NodeId) -> Option<DefId> {
        self.program.node_defs.get(&(self.module, node)).copied()
    }

    fn item(&mut self, item: &'a ast::Item) {
        match &item.kind {
            ItemKind::Use(u) => self.use_item(u),
            ItemKind::Alias(a) | ItemKind::UnionEnum(a) | ItemKind::Ext(ast::ExtItem::Type(a)) => {
                self.generic_bounds(&a.generics);
                self.ty(&a.target);
            }
            ItemKind::Ext(_) => {}
            ItemKind::Struct(s) => {
                self.generic_bounds(&s.generics);
                self.fields(&s.fields);
            }
            ItemKind::Enum(e) => {
                self.generic_bounds(&e.generics);
                for v in &e.variants {
                    match &v.kind {
                        ast::VariantKind::Unit { .. } => {}
                        ast::VariantKind::Tuple(values) => values.iter().for_each(|v| self.ty(&v.ty)),
                        ast::VariantKind::Record(fields) => self.fields(fields),
                    }
                }
            }
            ItemKind::Fn(f) => self.fn_item(item, f),
            ItemKind::Static(s) => {
                self.ty(&s.ty);
                self.with_body(self.def_of(item.id), |w| {
                    s.cond.iter().for_each(|c| w.expr(c));
                    w.expr(&s.value)
                });
            }
            ItemKind::Trait(t) => {
                self.generic_bounds(&t.generics);
                for s in &t.supertraits {
                    self.item_path(&s.path);
                    s.args.iter().for_each(|a| self.ty(a));
                }
                self.items(&t.items);
            }
            ItemKind::Impl(imp) if !imp.provided => {
                self.generic_bounds(&imp.generics);
                self.generic_bounds(&imp.header_bounds);
                if let Some(t) = &imp.trait_ {
                    self.item_path(t);
                }
                self.ty(&imp.self_ty);
                let self_def = match &imp.self_ty.kind {
                    ast::TypeKind::Path { path, .. } => match self.program.resolve_path(self.module, path) {
                        Some(Binding::Def(d)) => Some(d),
                        _ => None,
                    },
                    _ => None,
                };
                let outer = std::mem::replace(&mut self.self_def, self_def);
                self.items(&imp.items);
                self.self_def = outer;
            }
            ItemKind::Impl(_) => {}
            ItemKind::Extern(ext) => self.items(&ext.items),
            ItemKind::Attr(a) => {
                a.traits.iter().for_each(|t| self.item_path(t));
                a.params.iter().for_each(|p| self.ty(&p.ty));
            }
        }
    }

    fn fields(&mut self, fields: &'a [ast::FieldDef]) {
        let names: FxHashMap<String, Entity> =
            fields.iter().filter_map(|f| Some((f.name.name.clone(), Entity::Def(self.def_of(f.id)?)))).collect();
        for f in fields {
            if !f.ty.is_declared_here() {
                self.ty(&f.ty);
            }
            self.uncoloured(|w| w.condition(f.cond.as_deref(), &names));
            self.default_value(f.default.as_deref());
        }
    }

    /// The names in the condition `cond`, in which the names of the declaration denote `names`.
    fn condition(&mut self, cond: Option<&ast::Expr>, names: &FxHashMap<String, Entity>) {
        if let Some(e) = cond {
            let outer = std::mem::replace(&mut self.condition_names, names.clone());
            self.expr(e);
            self.condition_names = outer;
        }
    }

    /// The parameters of the function `def` (with `this`) by their names.
    fn param_names(&self, def: DefId) -> FxHashMap<String, Entity> {
        let Some(body) = self.bodies.get(&def) else { return FxHashMap::default() };
        body.params.iter().map(|p| (body.local(*p).name.clone(), Entity::Local { owner: def, local: *p })).collect()
    }

    /// The field that `base.name` names in the condition being walked.
    fn condition_field(&self, base: &ast::Expr, name: &str) -> Option<&'a FieldSig> {
        match self.condition_value(base)? {
            TyKind::Struct { def, .. } => self.typed.structs.get(def)?.fields.iter().find(|f| f.name == name),
            _ => None,
        }
    }

    /// Whether `base.name` is the length of a sequence in the condition being walked.
    fn is_length_in_condition(&self, base: &ast::Expr, name: &str) -> bool {
        let is_sequence = |ty: &TyKind| matches!(ty, TyKind::Array { .. } | TyKind::Slice { .. } | TyKind::Buffer(_));
        name == builtins::LEN.name && self.condition_value(base).is_some_and(is_sequence)
    }

    /// The type of the value that the place `e` in the condition being walked is or leads to.
    fn condition_value(&self, e: &ast::Expr) -> Option<&'a TyKind> {
        let mut ty = self.condition_ty(e)?;
        loop {
            match self.typed.types.kind(ty) {
                TyKind::Link { target, .. } | TyKind::Owner { target, .. } => ty = *target,
                TyKind::Sync { inner, .. } => ty = *inner,
                value => return Some(value),
            }
        }
    }

    /// The type of the place `e` in the condition being walked, as declared (a field of a generic struct has the type
    /// written in the struct).
    fn condition_ty(&self, e: &ast::Expr) -> Option<TyId> {
        let entity = match &e.kind {
            ast::ExprKind::Paren(x) => return self.condition_ty(x),
            ast::ExprKind::Field { base, name } => return Some(self.condition_field(base, &name.name)?.ty),
            ast::ExprKind::This => *self.condition_names.get("this")?,
            ast::ExprKind::Path { path, .. } => match path.segments.as_slice() {
                [name] if self.condition_names.contains_key(&name.name) => self.condition_names[&name.name],
                _ => match self.resolve(path).last()? {
                    Binding::Def(d) => Entity::Def(*d),
                    _ => return None,
                },
            },
            _ => return None,
        };
        match entity {
            Entity::Local { owner, local } => Some(self.bodies.get(&owner)?.local(local).ty),
            Entity::Def(d) => self.def_ty(d),
            Entity::Module(_) => None,
        }
    }

    /// The type of the global variable, the field or the result of the function `def`.
    fn def_ty(&self, def: DefId) -> Option<TyId> {
        let typed = self.typed;
        if let Some((ty, _)) = typed.statics.get(&def) {
            return Some(*ty);
        }
        if let Some(sig) = typed.fns.get(&def).or_else(|| typed.generic.fns.get(&def)) {
            return Some(sig.ret);
        }
        let parent = self.program.def(def).parent?;
        typed.structs.get(&parent)?.fields.iter().find(|f| f.def == def).map(|f| f.ty)
    }

    /// The names in the default value `value` of a parameter or field, which has a checked body of its own.
    fn default_value(&mut self, value: Option<&'a ast::Expr>) {
        if let Some(e) = value {
            self.with_body(self.def_of(e.id), |w| w.expr(e));
        }
    }

    /// The module of a `use` item and the names it imports (with their aliases).
    fn use_item(&mut self, u: &ast::UseItem) {
        if let Some(last) = u.module.last()
            && let Some(Binding::Module(m)) = self.program.lookup(self.module, &last.name)
        {
            self.record(last.span, Entity::Module(m));
        }
        match &u.tree {
            ast::UseTree::Module { alias: Some(alias) } => self.binding(alias.span, self.program.lookup(self.module, &alias.name)),
            ast::UseTree::Module { alias: None } | ast::UseTree::Glob => {}
            ast::UseTree::Items(entries) => {
                for entry in entries {
                    let bound = entry.bound();
                    let binding = self.program.lookup(self.module, &bound.name);
                    if let Some(Binding::Def(d)) = &binding {
                        self.structs_around(*d, &entry.outer);
                    }
                    self.binding(entry.name.span, binding.clone());
                    if let Some(alias) = &entry.alias {
                        self.binding(alias.span, binding);
                    }
                }
            }
        }
    }

    /// The structs `outer` around the nested type `def`, as a `use` item names them.
    fn structs_around(&mut self, def: DefId, outer: &[ast::Ident]) {
        let types = &self.program.nested_types;
        let around = std::iter::successors(types.outer(def), |d| types.outer(*d));
        let named: Vec<(Span, DefId)> = outer.iter().rev().map(|s| s.span).zip(around).collect();
        named.into_iter().for_each(|(span, d)| self.record_def(span, d));
    }

    /// A use of what `binding` denotes; for overloaded functions, of the first overload.
    fn binding(&mut self, span: Span, binding: Option<Binding>) {
        match binding {
            Some(Binding::Def(d)) => self.record_def(span, d),
            Some(Binding::Fns(fs)) => fs.first().into_iter().for_each(|f| self.record_def(span, *f)),
            Some(Binding::Module(m)) => self.record(span, Entity::Module(m)),
            None => {}
        }
    }

    fn fn_item(&mut self, item: &ast::Item, f: &'a ast::FnItem) {
        self.generic_bounds(&f.sig.generics);
        self.ty(&f.sig.ret);
        let def = self.def_of(item.id);
        let mut names = def.map(|d| self.param_names(d)).unwrap_or_default();
        for p in &f.sig.params {
            self.ty(&p.ty);
            self.condition(p.cond.as_deref(), &names);
            self.default_value(p.default.as_deref());
        }
        f.sig.error_ty.iter().for_each(|t| self.ty(t));
        self.uncoloured(|w| w.condition(f.sig.decreases.as_deref(), &names));
        // in the postcondition, the name of the function denotes its result
        names.extend(def.map(|d| (f.sig.name.name.clone(), Entity::Def(d))));
        self.uncoloured(|w| w.condition(f.sig.ensure.as_deref(), &names));
        // a library function that the program does not reach has no checked body: its names are not recorded
        let checked = def.is_some_and(|d| self.bodies.contains_key(&d));
        if let Some(block) = &f.body
            && (checked || !self.program.module(self.module).is_library())
        {
            self.with_body(def, |w| w.block(block));
        }
    }

    /// Runs `f` with the checked body of `owner` as the scope of the names (if it has one).
    fn with_body(&mut self, owner: Option<DefId>, f: impl FnOnce(&mut Self)) {
        let body = owner.and_then(|d| Some(BodyScope::new(d, self.bodies.get(&d)?)));
        let outer = std::mem::replace(&mut self.body, body);
        f(self);
        self.body = outer;
    }

    fn generic_bounds(&mut self, params: &[ast::GenericParam]) {
        params.iter().flat_map(|p| &p.bounds).for_each(|b| self.item_path(b));
        params.iter().filter_map(|p| p.kind.as_ref()).for_each(|k| self.ty(k));
    }

    fn ty(&mut self, ty: &ast::Type) {
        match &ty.kind {
            ast::TypeKind::Path { path, args } => {
                self.item_path(path);
                args.iter().for_each(|a| self.ty(a));
            }
            ast::TypeKind::SelfType | ast::TypeKind::InferredErrors => {}
            ast::TypeKind::Array { elem, len } => {
                self.ty(elem);
                self.expr(len);
            }
            ast::TypeKind::Optional(t)
            | ast::TypeKind::Owner { target: t, .. }
            | ast::TypeKind::Buffer(t)
            | ast::TypeKind::Sync(t)
            | ast::TypeKind::Link { target: t, .. }
            | ast::TypeKind::Slice { elem: t, .. }
            | ast::TypeKind::Raw { target: t, .. } => self.ty(t),
            ast::TypeKind::Tuple { elems, .. } => elems.iter().for_each(|t| self.ty(t)),
            ast::TypeKind::Fn { ret, params, error_ty, .. } => {
                self.ty(ret);
                for p in params {
                    self.ty(&p.ty);
                    p.cond.iter().for_each(|c| self.expr(c));
                }
                error_ty.iter().for_each(|t| self.ty(t));
            }
            ast::TypeKind::SetOp { lhs, rhs, .. } => {
                self.ty(lhs);
                self.ty(rhs);
            }
            ast::TypeKind::Const(e) => self.expr(e),
        }
    }

    // --------------------------------------------------------------------------------------------
    // paths
    // --------------------------------------------------------------------------------------------

    /// What each segment of `path` resolves to in the module namespaces (`Self::x` in impls and nested types named
    /// where they are expected included).
    fn resolve(&self, path: &ast::Path) -> Vec<Binding> {
        if let Some(nested) = self.typed.expected_names.get(&(self.module, path.span.lo)) {
            return self.program.resolve_members(self.module, Binding::Def(*nested), &path.segments[1..]);
        }
        match (path.segments[0].name.as_str(), self.self_def) {
            ("Self", Some(sd)) => self.program.resolve_members(self.module, Binding::Def(sd), &path.segments[1..]),
            _ => self.program.resolve_path_prefixes(self.module, path),
        }
    }

    /// The path of a variant pattern: a single name is resolved by the type checker (D116).
    fn pattern_path(&mut self, node: NodeId, path: &ast::Path) {
        let variant = self.body.as_ref().and_then(|scope| scope.pattern_variants.get(&node)).copied();
        let bare = self.pattern_constant(node).or(variant);
        match (path.segments.as_slice(), bare) {
            ([segment], Some(v)) => self.record_def(segment.span, v),
            _ => {
                self.item_path(path);
                // a constant of a built-in type (`u32::MAX`) is not in the namespaces
                if let Some(constant) = self.pattern_constant(node)
                    && let Some(name) = path.segments.last()
                    && self.resolve(path).len() < path.segments.len()
                {
                    self.record_def(name.span, constant);
                }
            }
        }
    }

    /// The constant that the type checker found for the pattern `node`.
    fn pattern_constant(&self, node: NodeId) -> Option<DefId> {
        let constants = &self.body.as_ref()?.body.pattern_constants;
        constants.iter().find(|c| c.node == node).map(|c| c.def)
    }

    /// A path naming a type, trait or variant.
    fn item_path(&mut self, path: &ast::Path) {
        for (segment, binding) in path.segments.iter().zip(self.resolve(path)) {
            self.binding(segment.span, Some(binding));
        }
    }

    /// A path in an expression, created from the AST node `node`; `call` is the node of the call whose callee it
    /// is. Returns the definition the last segment names, if any.
    fn value_path(&mut self, node: NodeId, path: &ast::Path, call: Option<NodeId>) -> Option<DefId> {
        if let [segment] = path.segments.as_slice() {
            if let Some(local) = self.local_at(node) {
                self.record(segment.span, local);
                return None;
            }
            if let Some(entity) = self.condition_names.get(&segment.name).copied() {
                self.uncoloured(|w| w.record(segment.span, entity));
                return None;
            }
        }
        // a variant named without its enum (D120): the type checker resolved it by the expected type
        if let [segment] = path.segments.as_slice()
            && let Some(v) = self.variant_at(node, call)
        {
            self.record_def(segment.span, v);
            return Some(v);
        }
        let bindings = self.resolve(path);
        if bindings.len() < path.segments.len() {
            // not in the namespaces: a variant looked up in the error type of the function (`oof::E`), or a function or
            // constant of a built-in type (`u32::parse(..)`, `u32::MAX`), found through the call it makes
            let scope = self.body.as_ref()?;
            let def = scope.find(node, named_def).or_else(|| scope.find(call.unwrap_or(node), called));
            let def = def.or_else(|| scope.folded_constant(node))?;
            self.record_def(path.segments.last()?.span, def);
            return Some(def);
        }
        let mut last = None;
        for (segment, binding) in path.segments.iter().zip(bindings) {
            last = match binding {
                Binding::Fns(fs) => self.chosen_fn(node, call, &fs),
                Binding::Def(d) => Some(d),
                Binding::Module(m) => {
                    self.record(segment.span, Entity::Module(m));
                    None
                }
            };
            if let Some(d) = last {
                self.record_def(segment.span, d);
            }
        }
        last
    }

    /// The path `path` of the variant that `oof::B(3)`, the expression `node`, builds. A variant found through the
    /// value it makes keeps the colour of the grammar.
    fn oof_variant(&mut self, node: NodeId, path: &ast::Path) {
        if self.value_path(node, path, None).is_none() {
            self.uncoloured(|w| {
                w.value_path(node, path, Some(node));
            });
        }
    }

    /// The variant that the HIR made of the path `node` (or of the call `call` whose callee it is) names.
    fn variant_at(&self, node: NodeId, call: Option<NodeId>) -> Option<DefId> {
        let scope = self.body.as_ref()?;
        let program = self.program;
        let is_variant = |d: &DefId| program.def(*d).kind == DefKind::Variant;
        let as_value = scope.find(node, named_def).filter(is_variant);
        as_value.or_else(|| {
            scope.find(call?, |k| match k {
                hir::ExprKind::VariantInit { variant, .. } => Some(*variant),
                _ => None,
            })
        })
    }

    /// The local named by the HIR expression created from `node` (not one of the compiler, which holds an argument that
    /// is evaluated before the call, for example).
    fn local_at(&self, node: NodeId) -> Option<Entity> {
        let scope = self.body.as_ref()?;
        let local = scope.find(node, |k| match k {
            hir::ExprKind::Local(l) if scope.body.local(*l).has_source_name() => Some(*l),
            _ => None,
        })?;
        Some(Entity::Local { owner: scope.owner, local })
    }

    /// The variable of the body whose name is declared at `span`.
    fn declared_at(&self, span: Span) -> Option<Entity> {
        let scope = self.body.as_ref()?;
        let index = scope.body.locals.iter().position(|l| l.span == span && l.has_source_name())?;
        Some(Entity::Local { owner: scope.owner, local: hir::LocalId(index as u32) })
    }

    /// The overload among `fns` that the type checker chose for the path `node` (a function used as a value) or for
    /// the call `call`; the first one if the choice is unknown (e.g. after an error).
    fn chosen_fn(&self, node: NodeId, call: Option<NodeId>, fns: &[DefId]) -> Option<DefId> {
        let chosen = self.body.as_ref().and_then(|scope| {
            let as_value = scope.find(node, |k| match k {
                hir::ExprKind::FnRef { def, .. } => Some(*def),
                _ => None,
            });
            as_value.or_else(|| scope.find(call?, called))
        });
        chosen.filter(|d| fns.contains(d)).or(fns.first().copied())
    }

    // --------------------------------------------------------------------------------------------
    // bodies
    // --------------------------------------------------------------------------------------------

    fn block(&mut self, block: &ast::Block) {
        for stmt in &block.stmts {
            match &stmt.kind {
                ast::StmtKind::Local { ty, name, cond, init, .. } => {
                    ty.iter().for_each(|t| self.ty(t));
                    let variable = self.declared_at(name.span).map(|v| (name.name.clone(), v));
                    self.condition(cond.as_deref(), &variable.into_iter().collect());
                    init.iter().for_each(|e| self.expr(e));
                }
                ast::StmtKind::Unpack { value, .. } => self.expr(value),
                ast::StmtKind::JointAssign { places, values } => places.iter().chain(values).for_each(|e| self.expr(e)),
                ast::StmtKind::Expr { expr, .. } => self.expr(expr),
            }
        }
        block.tail.iter().for_each(|e| self.expr(e));
    }

    fn exprs<'e>(&mut self, exprs: impl IntoIterator<Item = &'e ast::Expr>) {
        exprs.into_iter().for_each(|e| self.expr(e));
    }

    fn expr(&mut self, e: &ast::Expr) {
        use ast::ExprKind as K;
        match &e.kind {
            K::Lit(_) | K::None | K::Continue | K::Unreachable { .. } => {}
            K::FStr(parts) => {
                for part in parts {
                    if let ast::FStrPart::Hole { expr, .. } = part {
                        self.expr(expr);
                    }
                }
            }
            // the names of the template's own code resolve where it is expanded
            K::Template { content, holes } => {
                ast::template_parts(*content, holes).for_each(|part| self.table.add_template_code(self.module, part));
                holes.iter().for_each(|h| self.expr(&h.expr));
            }
            K::Path { path, type_args } => {
                self.value_path(e.id, path, None);
                type_args.iter().for_each(|t| self.ty(t));
            }
            K::This => {
                if let Some(local) = self.local_at(e.id) {
                    self.record(e.span, local);
                } else if let Some(entity) = self.condition_names.get("this").copied() {
                    self.uncoloured(|w| w.record(e.span, entity));
                }
            }
            K::Call { callee, args } => self.call(e.id, callee, args),
            K::MethodCall { receiver, name, type_args, args, .. } => {
                self.expr(receiver);
                match self.body.as_ref().and_then(|s| s.find(e.id, called)) {
                    Some(callee) => self.record_def(name.span, callee),
                    None => self.builtin_member(e.id, name),
                }
                type_args.iter().for_each(|t| self.ty(t));
                self.exprs(args.iter().map(|a| &a.value));
            }
            K::Field { base, name } => {
                self.expr(base);
                let field = self.body.as_ref().and_then(|s| {
                    s.find(e.id, |k| match k {
                        hir::ExprKind::Field { field, .. } => *field,
                        _ => None,
                    })
                });
                if let Some(field) = field {
                    self.record_def(name.span, field);
                } else if let Some(field) = self.condition_field(base, &name.name) {
                    self.uncoloured(|w| w.record_def(name.span, field.def));
                } else if self.is_length_in_condition(base, &name.name) {
                    self.table.add_builtin_use(self.module, name.span, builtins::LEN);
                } else {
                    self.builtin_member(e.id, name);
                }
            }
            K::Some(x)
            | K::Paren(x)
            | K::Unsafe(x)
            | K::Unary { operand: x, .. }
            | K::Link { operand: x, .. }
            | K::New(x)
            | K::Discard(x)
            | K::Assume(x)
            | K::Ensure(x)
            | K::Unwrap(x)
            | K::Abort(x)
            | K::Forward(x)
            | K::OptChain(x)
            | K::OptBind(x)
            | K::Typeof(x) => self.expr(x),
            K::List(xs) | K::Tuple { elems: xs, .. } => self.exprs(xs),
            K::Repeat { elem, count } => self.exprs([&**elem, &**count]),
            K::Block(b) => self.block(b),
            K::Loop { body, invariant, measure } => {
                invariant.iter().chain(measure).for_each(|x| self.expr(x));
                self.block(body);
            }
            K::Spawn { executor, body, .. } => {
                match executor {
                    Some(e) => self.expr(e),
                    // `thread::spawn` names the module `thread`
                    None => {
                        let thread = Span::new(e.span.lo, e.span.lo + "thread".len());
                        self.binding(thread, self.program.lookup(self.module, "thread"))
                    }
                }
                self.block(body)
            }
            K::NewBuffer(t) | K::Sizeof(t) => self.ty(t),
            K::Binary { lhs, rhs, .. }
            | K::In { elem: lhs, seq: rhs, .. }
            | K::Assign { place: lhs, value: rhs, .. }
            | K::Index { base: lhs, index: rhs } => {
                self.exprs([&**lhs, &**rhs])
            }
            K::Cast { expr, ty } => {
                self.expr(expr);
                self.ty(ty);
            }
            K::Range { lo, hi, .. } => self.exprs(lo.iter().chain(hi).map(|x| &**x)),
            K::Catch { expr, handler } => {
                self.expr(expr);
                match handler {
                    ast::CatchHandler::Block { block, .. } => self.block(block),
                    ast::CatchHandler::Value(value) => self.expr(value),
                }
            }
            K::If { cond, then, else_ } => {
                self.cond(cond);
                self.block(then);
                else_.iter().for_each(|x| self.expr(x));
            }
            K::While { cond, body, invariant, measure } => {
                self.cond(cond);
                invariant.iter().chain(measure).for_each(|x| self.expr(x));
                self.block(body);
            }
            K::For { ty, iter, body, invariant, .. } => {
                ty.iter().for_each(|t| self.ty(t));
                self.expr(iter);
                invariant.iter().for_each(|x| self.expr(x));
                self.block(body);
            }
            K::Match { scrutinee, arms } => {
                self.expr(scrutinee);
                for arm in arms {
                    self.pat(&arm.pat);
                    arm.guard.iter().for_each(|g| self.expr(g));
                    self.expr(&arm.body);
                }
            }
            K::Lock { targets, body } => {
                self.exprs(targets.iter().map(|t| &t.place));
                self.block(body);
            }
            K::Return(x) | K::Break { value: x } => x.iter().for_each(|x| self.expr(x)),
            K::Oof { error: ast::OofTarget::Id(path), .. } => {
                self.value_path(e.id, path, None);
            }
            K::Oof { error: ast::OofTarget::Value(x), .. } => self.expr(x),
            K::Oof { error: ast::OofTarget::Construct { path, args }, .. } => {
                self.oof_variant(e.id, path);
                args.iter().for_each(|a| self.expr(&a.value));
            }
            K::Lambda { params, body } => {
                params.iter().flat_map(|p| &p.ty).for_each(|t| self.ty(t));
                self.expr(body);
            }
        }
    }

    /// A call: the callee (a function, constructor or variant named by a path, possibly with type arguments in
    /// brackets, or any other expression) and the arguments, whose names refer to the fields of a constructed struct
    /// or to the parameters of a called function.
    fn call(&mut self, node: NodeId, callee: &ast::Expr, args: &[ast::Arg]) {
        let named = self.callee(node, callee);
        for arg in args {
            if let (Some(name), Some(def)) = (&arg.name, named) {
                self.argument_name(name, def);
            }
            self.expr(&arg.value);
        }
    }

    /// The callee of the call `call`; returns the definition it names (a function, struct or variant).
    fn callee(&mut self, call: NodeId, callee: &ast::Expr) -> Option<DefId> {
        match &callee.kind {
            ast::ExprKind::Path { path, type_args } => {
                type_args.iter().for_each(|t| self.ty(t));
                self.value_path(callee.id, path, Some(call))
            }
            // `max[u32](..)`, `Pair[u8](..)`: type arguments in brackets
            ast::ExprKind::Index { base, index } if let ast::ExprKind::Path { path, .. } = &base.kind => {
                let def = self.value_path(base.id, path, Some(call));
                self.expr(index);
                def
            }
            _ => {
                self.expr(callee);
                None
            }
        }
    }

    /// The name of a named argument `name: value` of a call of `callee`.
    fn argument_name(&mut self, name: &ast::Ident, callee: DefId) {
        match self.program.def(callee).kind {
            DefKind::Struct => {
                let field = self.program.children(callee).iter().copied().find(|f| self.program.def(*f).name == name.name);
                if let Some(field) = field {
                    self.record_def(name.span, field);
                }
            }
            DefKind::Fn | DefKind::AssocFn => {
                let Some(body) = self.bodies.get(&callee) else { return };
                let param = body.params.iter().copied().find(|p| body.local(*p).name == name.name);
                if let Some(local) = param {
                    self.record(name.span, Entity::Local { owner: callee, local });
                }
            }
            _ => {}
        }
    }

    fn cond(&mut self, cond: &ast::Cond) {
        match cond {
            ast::Cond::Expr(e) => self.expr(e),
            ast::Cond::Pattern { pat, expr } => {
                self.pat(pat);
                self.expr(expr);
            }
        }
    }

    fn pat(&mut self, pat: &ast::Pat) {
        match &pat.kind {
            // a bare name of a variant (D116) or constant is a binding in the AST
            ast::PatKind::Binding { name, .. } => {
                let variant = self.body.as_ref().and_then(|scope| scope.pattern_variants.get(&pat.id)).copied();
                if let Some(def) = self.pattern_constant(pat.id).or(variant) {
                    self.record_def(name.span, def);
                }
            }
            ast::PatKind::Wild | ast::PatKind::Lit { .. } | ast::PatKind::None => {}
            ast::PatKind::Range { lo, hi, .. } => {
                self.pat(lo);
                self.pat(hi);
            }
            ast::PatKind::Some(p) => self.pat(p),
            ast::PatKind::Typed { ty, binding } => {
                self.ty(ty);
                self.pat(binding);
            }
            ast::PatKind::Path(path) => self.pattern_path(pat.id, path),
            ast::PatKind::Variant { path, fields } => {
                self.pattern_path(pat.id, path);
                fields.iter().for_each(|p| self.pat(p));
            }
            ast::PatKind::Or(ps) | ast::PatKind::Tuple(ps) => ps.iter().for_each(|p| self.pat(p)),
        }
    }
}

/// What the compiler provides under the definition `def`: a function without a declaration, or one of the library that
/// carries out a method of the compiler.
fn builtin_of(program: &Program, def: DefId) -> Option<&'static Builtin> {
    let d = program.def(def);
    if program.intrinsics.contains_key(&def) {
        return builtins::function(&program.module(d.module).name, &d.name);
    }
    if !program.module(d.module).is_library() {
        return None;
    }
    match d.name.as_str() {
        "buffer_swap_remove" => builtins::member("swap_remove"),
        "error_trace" => builtins::member("trace"),
        _ => None,
    }
}

/// The definition a HIR expression names as a value (a constant, a global or a function).
fn named_def(kind: &hir::ExprKind) -> Option<DefId> {
    match kind {
        hir::ExprKind::Const(d) | hir::ExprKind::Static(d) | hir::ExprKind::FnRef { def: d, .. } => Some(*d),
        _ => None,
    }
}

/// The function a HIR call expression calls directly.
fn called(kind: &hir::ExprKind) -> Option<DefId> {
    match kind {
        hir::ExprKind::Call { callee, .. } => Some(*callee),
        _ => None,
    }
}
