//! Assigns `NodeId`s in pre-order: a node gets its id before its children, children are visited in source order
//! (attributes of an item after the item itself, the static assertions of a module after its items), and the
//! counter starts at 0.

use crate::datastructures::ir::ast::*;

/// Assigns the node ids of a whole module (again, after the compiler added items to it).
pub fn renumber_module(module: &mut Module) {
    Renumber { next: 0, found: None }.module(module);
}

/// Where an expression that must be a constant is written.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConstPosition {
    /// the length of an array type (`[T; n]`)
    ArrayLen,
    /// the count of a repetition (`[x; n]`)
    RepeatCount,
    /// a value given for a const parameter (`Matrix[f64, 3]`)
    ConstArg,
}

/// The expressions of `module` that must be constants (array lengths, repetition counts, values given for const
/// parameters), in source order, with where each is written. The expressions are copies (`passes::const_stages`
/// looks for the calls among them, which compile-time evaluation computes, D238).
pub fn const_exprs(module: &Module) -> Vec<(ConstPosition, Expr)> {
    let mut found = Vec::new();
    Renumber { next: 0, found: Some(&mut found) }.module(&mut module.clone());
    found
}

pub(super) fn renumber_expr(expr: &mut Expr) {
    Renumber { next: 0, found: None }.expr(expr);
}

pub(super) fn renumber_type(ty: &mut Type) {
    Renumber { next: 0, found: None }.ty(ty);
}

/// The walk that numbers the nodes; it also collects the constant expressions if `found` is given.
struct Renumber<'f> {
    next: u32,
    found: Option<&'f mut Vec<(ConstPosition, Expr)>>,
}

impl Renumber<'_> {
    fn module(&mut self, module: &mut Module) {
        for attr in &mut module.attrs {
            self.attr(attr);
        }
        for item in &mut module.items {
            self.item(item);
        }
        for a in &mut module.asserts {
            self.expr(&mut a.cond);
        }
    }

    /// Records the constant expression `e` written at `position`, if constant expressions are collected.
    fn found(&mut self, position: ConstPosition, e: &Expr) {
        if let Some(found) = &mut self.found {
            found.push((position, e.clone()));
        }
    }


    fn id(&mut self) -> NodeId {
        let id = NodeId(self.next);
        self.next += 1;
        id
    }

    fn attr(&mut self, attr: &mut Attribute) {
        for arg in &mut attr.args {
            self.expr(arg);
        }
    }

    fn item(&mut self, item: &mut Item) {
        item.id = self.id();
        for attr in &mut item.attrs {
            self.attr(attr);
        }
        match &mut item.kind {
            ItemKind::Use(u) => self.use_entries(match &mut u.tree {
                UseTree::Items(entries) => entries,
                _ => return,
            }),
            ItemKind::Alias(a) | ItemKind::UnionEnum(a) | ItemKind::Ext(ExtItem::Type(a)) => self.ty(&mut a.target),
            ItemKind::Ext(ExtItem::Entries { entries, .. }) => self.use_entries(entries),
            ItemKind::Struct(s) => self.fields(&mut s.fields),
            ItemKind::Enum(e) => {
                for v in &mut e.variants {
                    v.id = self.id();
                    v.attrs.iter_mut().for_each(|a| self.attr(a));
                    match &mut v.kind {
                        VariantKind::Unit { discriminant } => {
                            if let Some(d) = discriminant {
                                self.expr(d);
                            }
                        }
                        VariantKind::Tuple(values) => {
                            for v in values {
                                v.attrs.iter_mut().for_each(|a| self.attr(a));
                                self.ty(&mut v.ty);
                            }
                        }
                        VariantKind::Record(fields) => self.fields(fields),
                    }
                }
            }
            ItemKind::Fn(f) => {
                self.ty(&mut f.sig.ret);
                self.params(&mut f.sig.params);
                for c in f.sig.ensure.iter_mut().chain(&mut f.sig.decreases) {
                    self.expr(c);
                }
                if let Some(body) = &mut f.body {
                    self.block(body);
                }
            }
            ItemKind::Static(s) => {
                self.ty(&mut s.ty);
                if let Some(c) = &mut s.cond {
                    self.expr(c);
                }
                self.expr(&mut s.value);
            }
            ItemKind::Trait(t) => self.items(&mut t.items),
            ItemKind::Impl(i) => {
                self.ty(&mut i.self_ty);
                self.items(&mut i.items);
            }
            ItemKind::Extern(e) => self.items(&mut e.items),
            ItemKind::Attr(a) => {
                for p in &mut a.params {
                    self.ty(&mut p.ty);
                    p.default.iter_mut().for_each(|e| self.expr(e));
                }
            }
        }
    }

    fn items(&mut self, items: &mut [Item]) {
        for item in items {
            self.item(item);
        }
    }

    fn use_entries(&mut self, entries: &mut [UseEntry]) {
        for entry in entries {
            for attr in &mut entry.attrs {
                self.attr(attr);
            }
        }
    }

    fn fields(&mut self, fields: &mut [FieldDef]) {
        for f in fields {
            f.id = self.id();
            f.attrs.iter_mut().for_each(|a| self.attr(a));
            self.ty(&mut f.ty);
            for e in f.cond.iter_mut().chain(&mut f.default) {
                self.expr(e);
            }
        }
    }

    fn params(&mut self, params: &mut [Param]) {
        for p in params {
            p.id = self.id();
            p.attrs.iter_mut().for_each(|a| self.attr(a));
            self.ty(&mut p.ty);
            for e in p.cond.iter_mut().chain(&mut p.default) {
                self.expr(e);
            }
        }
    }

    fn types(&mut self, types: &mut [Type]) {
        for t in types {
            self.ty(t);
        }
    }

    /// Types have no ids, but array lengths are expressions.
    fn ty(&mut self, ty: &mut Type) {
        match &mut ty.kind {
            TypeKind::Path { args, .. } => self.types(args),
            TypeKind::SelfType | TypeKind::InferredErrors => {}
            TypeKind::Array { elem, len } => {
                self.ty(elem);
                self.found(ConstPosition::ArrayLen, len);
                self.expr(len);
            }
            TypeKind::Optional(t)
            | TypeKind::Owner { target: t, .. }
            | TypeKind::Buffer(t)
            | TypeKind::Sync(t) => self.ty(t),
            TypeKind::Link { target, .. } | TypeKind::Raw { target, .. } => self.ty(target),
            TypeKind::Slice { elem, .. } => self.ty(elem),
            TypeKind::Tuple { elems, .. } => self.types(elems),
            TypeKind::Fn { ret, params, error_ty, .. } => {
                self.ty(ret);
                for p in params {
                    self.ty(&mut p.ty);
                    if let Some(c) = &mut p.cond {
                        self.expr(c);
                    }
                }
                if let Some(e) = error_ty {
                    self.ty(e);
                }
            }
            TypeKind::SetOp { lhs, rhs, .. } => {
                self.ty(lhs);
                self.ty(rhs);
            }
            TypeKind::Const(e) => {
                self.found(ConstPosition::ConstArg, e);
                self.expr(e)
            }
        }
    }

    fn block(&mut self, block: &mut Block) {
        block.id = self.id();
        for stmt in &mut block.stmts {
            self.stmt(stmt);
        }
        if let Some(tail) = &mut block.tail {
            self.expr(tail);
        }
    }

    fn stmt(&mut self, stmt: &mut Stmt) {
        stmt.id = self.id();
        match &mut stmt.kind {
            StmtKind::Local { ty, cond, init, .. } => {
                if let Some(ty) = ty {
                    self.ty(ty);
                }
                if let Some(c) = cond {
                    self.expr(c);
                }
                if let Some(init) = init {
                    self.expr(init);
                }
            }
            StmtKind::Unpack { value, .. } => self.expr(value),
            StmtKind::JointAssign { places, values } => places.iter_mut().chain(values).for_each(|e| self.expr(e)),
            StmtKind::Expr { expr, .. } => self.expr(expr),
        }
    }

    fn opt_expr(&mut self, e: &mut Option<Box<Expr>>) {
        if let Some(e) = e {
            self.expr(e);
        }
    }

    fn args(&mut self, args: &mut [Arg]) {
        for arg in args {
            self.expr(&mut arg.value);
        }
    }

    fn cond(&mut self, cond: &mut Cond) {
        match cond {
            Cond::Expr(e) => self.expr(e),
            Cond::Pattern { pat, expr } => {
                self.pat(pat);
                self.expr(expr);
            }
        }
    }

    fn expr(&mut self, expr: &mut Expr) {
        expr.id = self.id();
        // `f[size(2)](..)`, `Ring[size(2)](..)`: the index of a callee is a type argument
        if let ExprKind::Call { callee, .. } = &expr.kind
            && let ExprKind::Index { base, index } = &callee.kind
            && matches!(base.kind, ExprKind::Path { .. })
        {
            self.found(ConstPosition::ConstArg, index);
        }
        match &mut expr.kind {
            ExprKind::Lit(_) | ExprKind::This | ExprKind::None | ExprKind::Continue | ExprKind::Unreachable { .. } => {}
            ExprKind::FStr(parts) => {
                for part in parts {
                    if let FStrPart::Hole { expr, .. } = part {
                        self.expr(expr);
                    }
                }
            }
            ExprKind::Path { type_args, .. } => self.types(type_args),
            ExprKind::Template { holes, .. } => holes.iter_mut().for_each(|h| self.expr(&mut h.expr)),
            ExprKind::Some(e)
            | ExprKind::Paren(e)
            | ExprKind::Unsafe(e)
            | ExprKind::Unary { operand: e, .. }
            | ExprKind::Link { operand: e, .. }
            | ExprKind::New(e)
            | ExprKind::Discard(e)
            | ExprKind::Assume(e)
            | ExprKind::Ensure(e)
            | ExprKind::Unwrap(e)
            | ExprKind::Abort(e)
            | ExprKind::Forward(e)
            | ExprKind::OptChain(e)
            | ExprKind::OptBind(e)
            | ExprKind::Typeof(e) => self.expr(e),
            ExprKind::List(elems) | ExprKind::Tuple { elems, .. } => {
                for e in elems {
                    self.expr(e);
                }
            }
            ExprKind::Repeat { elem, count } => {
                self.expr(elem);
                self.found(ConstPosition::RepeatCount, count);
                self.expr(count);
            }
            ExprKind::Block(b) => self.block(b),
            ExprKind::NewBuffer(t) | ExprKind::Sizeof(t) => self.ty(t),
            ExprKind::Binary { lhs, rhs, .. } | ExprKind::In { elem: lhs, seq: rhs, .. } => {
                self.expr(lhs);
                self.expr(rhs);
            }
            ExprKind::Assign { place, value, .. } => {
                self.expr(place);
                self.expr(value);
            }
            ExprKind::Cast { expr, ty } => {
                self.expr(expr);
                self.ty(ty);
            }
            ExprKind::Range { lo, hi, .. } => {
                self.opt_expr(lo);
                self.opt_expr(hi);
            }
            ExprKind::Call { callee, args } => {
                self.expr(callee);
                self.args(args);
            }
            ExprKind::MethodCall { receiver, type_args, args, .. } => {
                self.expr(receiver);
                self.types(type_args);
                self.args(args);
            }
            ExprKind::Field { base, .. } => self.expr(base),
            ExprKind::Index { base, index } => {
                self.expr(base);
                self.expr(index);
            }
            ExprKind::Catch { expr, handler } => {
                self.expr(expr);
                match handler {
                    CatchHandler::Block { block, .. } => self.block(block),
                    CatchHandler::Value(value) => self.expr(value),
                }
            }
            ExprKind::If { cond, then, else_ } => {
                self.cond(cond);
                self.block(then);
                self.opt_expr(else_);
            }
            ExprKind::While { cond, body, invariant, measure } => {
                self.cond(cond);
                self.opt_expr(invariant);
                self.opt_expr(measure);
                self.block(body);
            }
            ExprKind::Loop { body, invariant, measure } => {
                self.opt_expr(invariant);
                self.opt_expr(measure);
                self.block(body);
            }
            ExprKind::For { ty, iter, body, invariant, .. } => {
                if let Some(ty) = ty {
                    self.ty(ty);
                }
                self.expr(iter);
                self.opt_expr(invariant);
                self.block(body);
            }
            ExprKind::Match { scrutinee, arms } => {
                self.expr(scrutinee);
                for arm in arms {
                    arm.id = self.id();
                    self.pat(&mut arm.pat);
                    if let Some(guard) = &mut arm.guard {
                        self.expr(guard);
                    }
                    self.expr(&mut arm.body);
                }
            }
            ExprKind::Lock { targets, body } => {
                for target in targets {
                    self.expr(&mut target.place);
                }
                self.block(body);
            }
            ExprKind::Spawn { executor, body, .. } => {
                if let Some(e) = executor {
                    self.expr(e);
                }
                self.block(body);
            }
            ExprKind::Return(e) => self.opt_expr(e),
            ExprKind::Break { value, .. } => self.opt_expr(value),
            ExprKind::Oof { error, .. } => match error {
                OofTarget::Value(e) => self.expr(e),
                OofTarget::Construct { args, .. } => self.args(args),
                OofTarget::Id(_) => {}
            },
            ExprKind::Lambda { params, body } => {
                for p in params {
                    p.id = self.id();
                    if let Some(ty) = &mut p.ty {
                        self.ty(ty);
                    }
                }
                self.expr(body);
            }
        }
    }

    fn pat(&mut self, pat: &mut Pat) {
        pat.id = self.id();
        match &mut pat.kind {
            PatKind::Wild | PatKind::Binding { .. } | PatKind::Lit { .. } | PatKind::None | PatKind::Path(_) => {}
            PatKind::Range { lo, hi, .. } => {
                self.pat(lo);
                self.pat(hi);
            }
            PatKind::Some(p) => self.pat(p),
            PatKind::Typed { ty, binding } => {
                self.ty(ty);
                self.pat(binding);
            }
            PatKind::Variant { fields, .. } | PatKind::Tuple(fields) => {
                for p in fields {
                    self.pat(p);
                }
            }
            PatKind::Or(alts) => {
                for p in alts {
                    self.pat(p);
                }
            }
        }
    }
}
