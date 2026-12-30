//! The elements of tuples, `t.0` and `t.x` (hover, go to definition). The names of elements belong to a tuple type
//! rather than to a declaration, so the symbol table does not have them: they are found in the typed body, and their
//! definition is the place where the type of the tuple was written.

use super::FileView;
use super::context::{BodyAt, flatten_items};
use super::declarations::declarations;
use crate::datastructures::ir::ast::{self, Ident, ItemKind, TypeKind};
use crate::datastructures::ir::hir::{ExprId, ExprKind, LocalId, Stmt};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::ty::{TyId, TyKind};

/// A use of a tuple element.
struct TupleElement<'a> {
    body: BodyAt<'a>,
    /// the tuple
    tuple: ExprId,
    index: usize,
    ty: TyId,
    /// where the index or the name is written
    span: Span,
}

/// Where the type of a value was written.
#[derive(Clone, Copy)]
enum Written<'a> {
    Type(ModuleId, &'a ast::Type),
    /// the names in a tuple value `(x: 1, y: 2)`
    Names(ModuleId, &'a [Ident]),
}

impl<'a> FileView<'a> {
    fn tuple_element_at(&self, offset: usize) -> Option<TupleElement<'a>> {
        let body = self.body_at(offset)?;
        let source = &self.analysis.program.module(self.module).source;
        let (tuple, index, ty, span) = body.body.written_exprs().find_map(|(_, e)| {
            let ExprKind::Field { base, field: None, index } = e.kind else { return None };
            let start = source.get(..e.span.hi)?.trim_end_matches(|c: char| c.is_alphanumeric() || c == '_').len();
            let span = Span::new(start, e.span.hi);
            (span.lo <= offset && offset <= span.hi).then_some((base, index as usize, e.ty, span))
        })?;
        Some(TupleElement { body, tuple, index, ty, span })
    }

    /// The hover text of the tuple element whose index or name is at `offset`, with the span of the index or name.
    pub(super) fn tuple_element_text(&self, offset: usize) -> Option<(String, Span)> {
        let element = self.tuple_element_at(offset)?;
        let tuple = element.body.body.expr(element.tuple).ty;
        let TyKind::Tuple(elems) = self.analysis.typed.as_ref()?.types.kind(tuple) else { return None };
        let (ty, name) = (self.ty_text(element.ty), elems.shown_name(element.index));
        let what = if elems.names().is_empty() { "element".into() } else { format!("element {}", element.index) };
        let text = format!("```oof\n{ty} {name}\n```\n\n*{what}* of `{}`", self.ty_text(tuple));
        Some((text, element.span))
    }

    /// Where the name of the tuple element used at `offset` was written: in the type of the variable, field or
    /// function that the tuple comes from.
    pub(super) fn tuple_element_definition(&self, offset: usize) -> Option<(ModuleId, Span)> {
        let element = self.tuple_element_at(offset)?;
        match self.written_type(&element.body, element.tuple)? {
            Written::Type(module, ty) => {
                let TypeKind::Tuple { names, .. } = &without_pointers(ty).kind else { return None };
                Some((module, names.get(element.index)?.span))
            }
            Written::Names(module, names) => Some((module, names.get(element.index)?.span)),
        }
    }

    /// Where the type of the expression `e` was written, as far as it can be traced back.
    fn written_type(&self, body: &BodyAt<'a>, e: ExprId) -> Option<Written<'a>> {
        match &body.body.expr(e).kind {
            ExprKind::Local(local) => self.written_local_type(body, *local),
            ExprKind::Call { callee: def, .. } | ExprKind::Field { field: Some(def), .. } => self.declared_type(*def),
            ExprKind::Field { base, field: None, index } => match self.written_type(body, *base)? {
                Written::Type(module, ty) => {
                    let TypeKind::Tuple { elems, .. } = &without_pointers(ty).kind else { return None };
                    Some(Written::Type(module, elems.get(*index as usize)?))
                }
                Written::Names(..) => None,
            },
            ExprKind::Deref(e) | ExprKind::Unwrap(e) => self.written_type(body, *e),
            ExprKind::Tuple(_) => {
                let span = body.body.expr(e).span;
                let ast = &self.analysis.program.module(self.module).ast;
                let names = declarations(ast).into_iter().filter_map(|d| d.init).find_map(|init| match &init.kind {
                    ast::ExprKind::Tuple { names, .. } if init.span == span => Some(names),
                    _ => None,
                })?;
                Some(Written::Names(self.module, names))
            }
            _ => None,
        }
    }

    /// The type written for the variable or parameter `local`, or where that of its initial value was written.
    fn written_local_type(&self, body: &BodyAt<'a>, local: LocalId) -> Option<Written<'a>> {
        let name = body.body.local(local).span;
        let ast = &self.analysis.program.module(self.module).ast;
        if let Some(ty) = declarations(ast).into_iter().find(|d| d.name.span == name).and_then(|d| d.ty) {
            return Some(Written::Type(self.module, ty));
        }
        let mut items = Vec::new();
        flatten_items(&ast.items, &mut items);
        let param = items.into_iter().find_map(|item| match &item.kind {
            ItemKind::Fn(f) => f.sig.params.iter().find(|p| p.name.span == name),
            _ => None,
        });
        if let Some(param) = param {
            return Some(Written::Type(self.module, &param.ty));
        }
        let init = body.body.exprs.iter().find_map(|e| {
            let ExprKind::Block(block) = &e.kind else { return None };
            block.stmts.iter().find_map(|s| match s {
                Stmt::Local { local: l, init } if *l == local => *init,
                _ => None,
            })
        })?;
        self.written_type(body, init)
    }

    /// The type written in the declaration of `def`: the result of a function, the type of a field.
    fn declared_type(&self, def: DefId) -> Option<Written<'a>> {
        let program = &self.analysis.program;
        let (module, name) = (program.def(def).module, program.def(def).span);
        let mut items = Vec::new();
        flatten_items(&program.module(module).ast.items, &mut items);
        let ty = items.into_iter().find_map(|item| match &item.kind {
            ItemKind::Fn(f) if f.sig.name.span == name => Some(&f.sig.ret),
            ItemKind::Struct(s) => s.fields.iter().find(|f| f.name.span == name).map(|f| &f.ty),
            _ => None,
        })?;
        Some(Written::Type(module, ty))
    }
}

/// The type behind the links, owners and optionals of `ty`.
fn without_pointers(ty: &ast::Type) -> &ast::Type {
    match &ty.kind {
        TypeKind::Link { target: t, .. } | TypeKind::Owner { target: t, .. } | TypeKind::Optional(t) => {
            without_pointers(t)
        }
        _ => ty,
    }
}
