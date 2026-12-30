//! The variables that the bodies of a module declare, as written: their names, the types written for them and how
//! they are declared. The type hints ([`super::type_hints`]) need what the source says (whether a type is written,
//! and where one could be), which the typed bodies no longer tell. Pattern bindings (`if some(x) = ..`, match arms),
//! `catch e` and `lock .. as v` are left out: they get no type hints.

use crate::datastructures::ir::ast::{
    Block, CatchHandler, Cond, Expr, ExprKind, FStrPart, FieldDef, ForBinder, ForTarget, Ident, ItemKind, LambdaParam,
    Module, OofTarget, StmtKind, Type, UnpackTarget, VariantKind,
};

/// How a variable is declared, which decides where its type can be written.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum DeclarationKind {
    /// `[mut] [T] x := e`, `T x = e`: the type goes before the name
    Variable,
    /// a target of `a, b := e` or `for (a, b) in ..`: no type can be written for it
    Unpacked,
    /// `for [mut] [T] x in ..`: the type goes before the name
    ForValue,
    /// `for &x in ..` / `for &mut x in ..`: the variable links to the elements; `for &T x` (with the linked type
    /// before the name) declares the same variable
    ForLink,
    /// `([mut] [T] x) => ..`: the type goes before the name
    LambdaParam,
}

/// A variable declared in a body.
pub(super) struct Declaration<'a> {
    pub name: &'a Ident,
    pub kind: DeclarationKind,
    /// the type written for the variable, if any
    pub ty: Option<&'a Type>,
    /// the initializer of a [`DeclarationKind::Variable`]
    pub init: Option<&'a Expr>,
}

/// The variables declared in the bodies of the functions and globals of `module` and in default
/// values, in source order.
pub(super) fn declarations(module: &Module) -> Vec<Declaration<'_>> {
    let mut walk = Walk { found: Vec::new() };
    walk.items(&module.items);
    walk.found.sort_by_key(|d| d.name.span.lo);
    walk.found
}

struct Walk<'a> {
    found: Vec<Declaration<'a>>,
}

impl<'a> Walk<'a> {
    fn items(&mut self, items: &'a [crate::datastructures::ir::ast::Item]) {
        for item in items {
            match &item.kind {
                ItemKind::Fn(f) => {
                    self.exprs(f.sig.params.iter().filter_map(|p| p.default.as_deref()));
                    f.body.iter().for_each(|b| self.block(b));
                }
                ItemKind::Struct(s) => self.field_defaults(&s.fields),
                ItemKind::Enum(e) => {
                    for v in &e.variants {
                        if let VariantKind::Record(fields) = &v.kind {
                            self.field_defaults(fields);
                        }
                    }
                }
                ItemKind::Static(s) => self.expr(&s.value),
                ItemKind::Impl(i) => self.items(&i.items),
                ItemKind::Trait(t) => self.items(&t.items),
                ItemKind::Extern(e) => self.items(&e.items),
                _ => {}
            }
        }
    }

    fn field_defaults(&mut self, fields: &'a [FieldDef]) {
        self.exprs(fields.iter().filter_map(|f| f.default.as_deref()));
    }

    fn declare(&mut self, name: &'a Ident, kind: DeclarationKind, ty: Option<&'a Type>, init: Option<&'a Expr>) {
        if name.name != "_" {
            self.found.push(Declaration { name, kind, ty, init });
        }
    }

    fn unpacked(&mut self, targets: &'a [UnpackTarget]) {
        for target in targets {
            if let UnpackTarget::Binding { name, .. } = target {
                self.declare(name, DeclarationKind::Unpacked, None, None);
            }
        }
    }

    fn block(&mut self, block: &'a Block) {
        for stmt in &block.stmts {
            match &stmt.kind {
                StmtKind::Local { ty, name, cond, init, .. } => {
                    self.declare(name, DeclarationKind::Variable, ty.as_ref(), init.as_ref());
                    self.exprs(cond.iter().map(|c| &**c).chain(init));
                }
                StmtKind::Unpack { targets, value } => {
                    self.unpacked(targets);
                    self.expr(value);
                }
                StmtKind::JointAssign { places, values } => self.exprs(places.iter().chain(values)),
                StmtKind::Expr { expr, .. } => self.expr(expr),
            }
        }
        self.exprs(block.tail.as_deref());
    }

    fn exprs(&mut self, exprs: impl IntoIterator<Item = &'a Expr>) {
        for e in exprs {
            self.expr(e);
        }
    }

    fn cond(&mut self, cond: &'a Cond) {
        match cond {
            Cond::Expr(e) | Cond::Pattern { expr: e, .. } => self.expr(e),
        }
    }

    fn lambda_params(&mut self, params: &'a [LambdaParam]) {
        for p in params {
            self.declare(&p.name, DeclarationKind::LambdaParam, p.ty.as_ref(), None);
        }
    }

    fn expr(&mut self, expr: &'a Expr) {
        match &expr.kind {
            ExprKind::Lit(_)
            | ExprKind::Path { .. }
            | ExprKind::This
            | ExprKind::None
            | ExprKind::Continue
            | ExprKind::Unreachable { .. }
            | ExprKind::NewBuffer(_)
            | ExprKind::Sizeof(_) => {}
            ExprKind::Template { holes, .. } => self.exprs(holes.iter().map(|h| &h.expr)),
            ExprKind::FStr(parts) => self.exprs(parts.iter().filter_map(|p| match p {
                FStrPart::Hole { expr, .. } => Some(&**expr),
                FStrPart::Text(_) => None,
            })),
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
            | ExprKind::Typeof(e)
            | ExprKind::Cast { expr: e, .. }
            | ExprKind::Field { base: e, .. } => self.expr(e),
            ExprKind::List(elems) | ExprKind::Tuple { elems, .. } => self.exprs(elems),
            ExprKind::Repeat { elem: a, count: b }
            | ExprKind::Binary { lhs: a, rhs: b, .. }
            | ExprKind::In { elem: a, seq: b, .. }
            | ExprKind::Assign { place: a, value: b, .. }
            | ExprKind::Index { base: a, index: b } => self.exprs([&**a, &**b]),
            ExprKind::Block(b) => self.block(b),
            ExprKind::Loop { body, invariant, measure } => {
                self.exprs(invariant.iter().chain(measure).map(|x| &**x));
                self.block(body);
            }
            ExprKind::Spawn { executor, body, .. } => {
                if let Some(e) = executor {
                    self.expr(e);
                }
                self.block(body)
            }
            ExprKind::Range { lo, hi, .. } => self.exprs(lo.iter().chain(hi).map(|e| &**e)),
            ExprKind::Call { callee, args } => {
                self.expr(callee);
                self.exprs(args.iter().map(|a| &a.value));
            }
            ExprKind::MethodCall { receiver, args, .. } => {
                self.expr(receiver);
                self.exprs(args.iter().map(|a| &a.value));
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
                self.exprs(else_.as_deref());
            }
            ExprKind::While { cond, body, invariant, measure } => {
                self.cond(cond);
                self.exprs(invariant.iter().chain(measure).map(|x| &**x));
                self.block(body);
            }
            ExprKind::For { binder, ty, binding, iter, body, invariant } => {
                match binding {
                    ForTarget::Name(name) => {
                        let kind = match binder {
                            ForBinder::Value { .. } => DeclarationKind::ForValue,
                            ForBinder::Link { .. } => DeclarationKind::ForLink,
                        };
                        self.declare(name, kind, ty.as_ref(), None);
                    }
                    ForTarget::Unpack { targets, .. } => self.unpacked(targets),
                }
                self.expr(iter);
                self.exprs(invariant.as_deref());
                self.block(body);
            }
            ExprKind::Match { scrutinee, arms } => {
                self.expr(scrutinee);
                for arm in arms {
                    self.exprs(arm.guard.iter().chain([&arm.body]));
                }
            }
            ExprKind::Lock { targets, body } => {
                self.exprs(targets.iter().map(|t| &t.place));
                self.block(body);
            }
            ExprKind::Return(e) | ExprKind::Break { value: e } => self.exprs(e.as_deref()),
            ExprKind::Oof { error, .. } => match error {
                OofTarget::Value(e) => self.expr(e),
                OofTarget::Construct { args, .. } => self.exprs(args.iter().map(|a| &a.value)),
                OofTarget::Id(_) => {}
            },
            ExprKind::Lambda { params, body } => {
                self.lambda_params(params);
                self.expr(body);
            }
        }
    }
}
