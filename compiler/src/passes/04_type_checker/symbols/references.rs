//! The references of the symbol table: every name in the module ASTs, resolved like the type checker resolved it.
//!
//! Item-level names (types, variants, modules, the items of `use`) are resolved in the module namespaces.
//! Names in function bodies are resolved through the typed HIR: every HIR expression keeps the AST node it was
//! created from, so the expression of a path tells whether it named a local, and the expression of a call, method
//! call or field access tells which overload, method or field was chosen.

use crate::datastructures::ir::ast::{self, ItemKind, NodeId};
use crate::datastructures::ir::hir::{self, ExprId};
use crate::datastructures::span::Span;
use crate::datastructures::symbols::{Entity, SymbolTable};
use crate::datastructures::types::def::{DefId, DefKind, ModuleId};
use crate::datastructures::types::sigs::Typed;
use crate::passes::resolver::{Binding, Program};
use crate::utils::fx_hash::FxHashMap;

use super::bodies;

/// Records the references of every module of `program` in `table`, whose declarations are complete.
pub(super) fn record(program: &Program, typed: &Typed, table: &mut SymbolTable) {
    let bodies: FxHashMap<DefId, &hir::Body> = bodies(typed).collect();
    for module in &program.modules {
        let mut walker = Walker { program, bodies: &bodies, table, module: module.id, self_def: None, body: None };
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
    bodies: &'a FxHashMap<DefId, &'a hir::Body>,
    table: &'t mut SymbolTable,
    module: ModuleId,
    /// `Self` in the code being walked (the struct or enum of an inherent impl)
    self_def: Option<DefId>,
    body: Option<BodyScope<'a>>,
}

impl<'a> Walker<'a, '_> {
    fn record(&mut self, span: Span, entity: Entity) {
        if let Some(symbol) = self.table.of(entity) {
            self.table.add_reference(self.module, span, symbol);
        }
    }

    fn record_def(&mut self, span: Span, def: DefId) {
        self.record(span, Entity::Def(def));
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
            if let ast::ExprKind::Path { path, .. } = &arg.kind {
                self.item_path(path);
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
                        ast::VariantKind::Tuple(tys) => tys.iter().for_each(|t| self.ty(t)),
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
                self.item_path(&a.trait_);
                a.params.iter().for_each(|p| self.ty(&p.ty));
            }
        }
    }

    fn fields(&mut self, fields: &'a [ast::FieldDef]) {
        for f in fields {
            self.ty(&f.ty);
            self.default_value(f.default.as_deref());
        }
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
                    let bound = entry.alias.as_ref().unwrap_or(&entry.name);
                    let binding = self.program.lookup(self.module, &bound.name);
                    self.binding(entry.name.span, binding.clone());
                    if let Some(alias) = &entry.alias {
                        self.binding(alias.span, binding);
                    }
                }
            }
        }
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
        for p in &f.sig.params {
            self.ty(&p.ty);
            p.cond.iter().for_each(|c| self.expr(c));
            self.default_value(p.default.as_deref());
        }
        f.sig.error_ty.iter().for_each(|t| self.ty(t));
        // a library function that the program does not reach has no checked body: its names are not recorded
        let def = self.def_of(item.id);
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
            ast::TypeKind::Tuple(elems) => elems.iter().for_each(|t| self.ty(t)),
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

    /// What each segment of `path` resolves to in the module namespaces (`Self::x` in impls included).
    fn resolve(&self, path: &ast::Path) -> Vec<Binding> {
        match (path.segments[0].name.as_str(), self.self_def) {
            ("Self", Some(sd)) => self.program.resolve_members(self.module, Binding::Def(sd), &path.segments[1..]),
            _ => self.program.resolve_path_prefixes(self.module, path),
        }
    }

    /// The path of a variant pattern: a single name is resolved by the type checker (D116).
    fn pattern_path(&mut self, node: NodeId, path: &ast::Path) {
        let bare = self.body.as_ref().and_then(|scope| scope.pattern_variants.get(&node)).copied();
        match (path.segments.as_slice(), bare) {
            ([segment], Some(v)) => self.record_def(segment.span, v),
            _ => self.item_path(path),
        }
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
        if let [segment] = path.segments.as_slice()
            && let Some((owner, local)) = self.local_at(node)
        {
            self.record(segment.span, Entity::Local { owner, local });
            return None;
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
    fn local_at(&self, node: NodeId) -> Option<(DefId, hir::LocalId)> {
        let scope = self.body.as_ref()?;
        let local = scope.find(node, |k| match k {
            hir::ExprKind::Local(l) if scope.body.local(*l).has_source_name() => Some(*l),
            _ => None,
        })?;
        Some((scope.owner, local))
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
                ast::StmtKind::Local { ty, cond, init, .. } => {
                    ty.iter().for_each(|t| self.ty(t));
                    cond.iter().for_each(|c| self.expr(c));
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
            K::Template { holes, .. } => holes.iter().for_each(|h| self.expr(&h.expr)),
            K::Path { path, type_args } => {
                self.value_path(e.id, path, None);
                type_args.iter().for_each(|t| self.ty(t));
            }
            K::This => {
                if let Some((owner, local)) = self.local_at(e.id) {
                    self.record(e.span, Entity::Local { owner, local });
                }
            }
            K::Call { callee, args } => self.call(e.id, callee, args),
            K::MethodCall { receiver, name, type_args, args, .. } => {
                self.expr(receiver);
                if let Some(callee) = self.body.as_ref().and_then(|s| s.find(e.id, called)) {
                    self.record_def(name.span, callee);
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
            K::List(xs) | K::Tuple(xs) => self.exprs(xs),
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
                self.value_path(e.id, path, None);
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
            // a bare variant name (D116) is a binding in the AST
            ast::PatKind::Binding { name, .. } => {
                if let Some(v) = self.body.as_ref().and_then(|scope| scope.pattern_variants.get(&pat.id)) {
                    self.record_def(name.span, *v);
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
