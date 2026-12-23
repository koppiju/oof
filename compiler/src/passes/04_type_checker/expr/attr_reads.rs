//! Reading a helper attribute in a generator (D239, `docs/language-reference/src/items/annotations.md#helper-attributes`):
//! `f.attr[arg]` on a description of `std.meta` (a `Struct`, `Enum`, `Field` or `Variant`) is the record of the
//! helper attribute `arg` written on the described item, of type `?arg` (`none` if it is not written there).
//!
//! The declaration `attr(..) for T arg(?char short, [char] help)` declares the record struct `arg` (the parser adds
//! it next to the declaration). A read is checked as the expression
//! `if f.attrs.has("arg") { some(arg(f.attrs.arg[?char]("arg", 0), f.attrs.arg[[char]]("arg", 1))) } else { none }`:
//! the description carries the arguments as `std.meta::Value`s, decoded by the parameter types.

use super::Expect;
use crate::datastructures::ir::ast::{self, ExprKind, ItemKind};
use crate::datastructures::ir::hir::ExprId;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefKind;
use crate::passes::resolver::Binding;
use crate::passes::type_checker::Checker;

/// The field of the descriptions that holds the helper attributes.
const ATTRS: &str = "attrs";

impl Checker<'_> {
    /// `base[index]` if it reads a helper attribute, `base` being `x.attr` and `index` the name of the attribute
    /// (see the module documentation); `None` for any other index expression.
    pub(super) fn check_attr_read(
        &mut self,
        base: &ast::Expr,
        index: &ast::Expr,
        ex: Expect,
        span: Span,
        origin: ast::NodeId,
    ) -> Option<ExprId> {
        let ExprKind::Field { base: described, name } = &base.kind else { return None };
        let ExprKind::Path { path, type_args } = &index.kind else { return None };
        if name.name != "attr" || !type_args.is_empty() {
            return None;
        }
        let decl = self.helper_record(path)?;
        let expr = |kind| ast::Expr { id: origin, kind, span };
        let ident = |name: &str| ast::Ident { name: name.to_string(), span };
        let text = || expr(ExprKind::Lit(ast::Lit::Str(decl.name.name.clone().into_bytes())));
        let attrs = || expr(ExprKind::Field { base: described.clone(), name: ident(ATTRS) });
        let arg = |value| ast::Arg { name: None, value };
        let call = |method: &str, type_args: Vec<ast::Type>, args: Vec<ast::Arg>| {
            let op = ast::CallOp { moves: false, span };
            expr(ExprKind::MethodCall { receiver: Box::new(attrs()), op, name: ident(method), type_args, args })
        };
        let values = decl.params.iter().enumerate().map(|(i, p)| {
            let i = expr(ExprKind::Lit(ast::Lit::Int { value: i as u64, suffix: None }));
            arg(call("arg", vec![p.ty.clone()], vec![arg(text()), arg(i)]))
        });
        let callee = expr(ExprKind::Path { path: path.clone(), type_args: Vec::new() });
        let record = expr(ExprKind::Call { callee: Box::new(callee), args: values.collect() });
        let then = ast::Block {
            id: origin,
            stmts: Vec::new(),
            tail: Some(Box::new(expr(ExprKind::Some(Box::new(record))))),
            span,
            arrow: false,
        };
        let cond = ast::Cond::Expr(call("has", Vec::new(), vec![arg(text())]));
        let read = expr(ExprKind::If { cond: Box::new(cond), then, else_: Some(Box::new(expr(ExprKind::None))) });
        Some(self.check_expr(&read, ex))
    }

    /// The declaration of the helper attribute whose record struct `path` names.
    fn helper_record(&self, path: &ast::Path) -> Option<ast::AttrDecl> {
        let Some(Binding::Def(def)) = self.program.resolve_path(self.module, path) else { return None };
        let d = self.program.def(def);
        if d.kind != DefKind::Struct {
            return None;
        }
        self.program.module(d.module).ast.items.iter().find_map(|item| match &item.kind {
            ItemKind::Attr(decl) if decl.name.name == d.name => Some(decl.clone()),
            _ => None,
        })
    }
}
