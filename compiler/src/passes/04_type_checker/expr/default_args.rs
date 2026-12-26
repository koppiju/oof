//! The arguments that a call leaves out: a copy of the default value of the parameter stands in the call as if it were
//! written there (`docs/language-reference/src/expr/calls.md#default-values`), so that it is evaluated at every such
//! call, and the later passes see an ordinary argument.
//!
//! The copy keeps the names and types of the checked declaration (`defaults.rs`); the type parameters become the type
//! arguments of the call. It is located at the call, since locations are relative to the module of the body, and its
//! nodes are marked as not written there ([`NodeId::is_inserted`]).

use std::collections::HashMap;

use crate::datastructures::ir::ast::NodeId;
use crate::datastructures::ir::hir::{self, ExprId, LocalId, PatId};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::defaults::DefaultUse;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::type_checker::Checker;
use crate::passes::type_checker::body::LocalInfo;

impl<'p> Checker<'p> {
    /// The default value `d` as the argument for the parameter `param` of the call at `span` with the type arguments
    /// `ty_args`.
    pub(super) fn insert_default(&mut self, d: DefId, param: &str, ty_args: &[TyId], span: Span) -> ExprId {
        if self.is_checking_default(d) {
            return self.reject_recursive_default(d, param, span);
        }
        let Some(value) = self.checked_default(d).cloned() else {
            let node = self.inserted_node();
            return self.error_expr(span, node);
        };
        if !self.is_constant_expr(&value, value.value) {
            self.defaults.values.uses.push(DefaultUse { module: self.module, call: span, def: d });
        }
        let copy = self.insert_copy(value, ty_args, span);
        let node = self.b.exprs[copy.0 as usize].origin;
        self.defaults.values.copies.insert(node, d);
        copy
    }

    /// Appends the expressions, patterns and locals of `value` to the body being checked, located at `span`, with
    /// `ty_args` for the type parameters. Returns the copy of the expression that `value` consists of.
    fn insert_copy(&mut self, value: hir::Body, ty_args: &[TyId], span: Span) -> ExprId {
        let first_expr = self.b.exprs.len() as u32;
        let first_pat = self.b.pats.len() as u32;
        let first_local = self.b.locals.len() as u32;
        let mut expr_id = |e: &mut ExprId| e.0 += first_expr;
        let mut pat_id = |p: &mut PatId| p.0 += first_pat;
        let mut local_id = |l: &mut LocalId| l.0 += first_local;
        let mut nodes: HashMap<NodeId, NodeId> = HashMap::new();
        for mut l in value.locals {
            l.ty = self.types.subst(l.ty, ty_args);
            if let Some(c) = &mut l.cond {
                c.cond.expr.map_types(&mut |t| self.types.subst(t, ty_args));
            }
            // not a name of this body: the debugger and the editors do not show it
            if l.has_source_name() {
                l.name = format!("<{}>", l.name);
            }
            l.span = span;
            self.b.locals.push(l);
            self.b.local_info.push(LocalInfo::default());
        }
        for mut p in value.pats {
            p.kind.visit_ids_mut(&mut pat_id);
            p.kind.visit_locals_mut(&mut local_id);
            if let hir::PatKind::Member { member, .. } = &mut p.kind {
                *member = self.types.subst(*member, ty_args);
            }
            p.ty = self.types.subst(p.ty, ty_args);
            p.span = span;
            p.origin = *nodes.entry(p.origin).or_insert_with_key(|node| self.copied_node(*node));
            self.b.pats.push(p);
        }
        for mut e in value.exprs {
            e.kind.visit_ids_mut(&mut expr_id, &mut pat_id);
            e.kind.visit_locals_mut(&mut local_id);
            e.kind.visit_types_mut(&mut |t| *t = self.types.subst(*t, ty_args));
            e.ty = self.types.subst(e.ty, ty_args);
            if let hir::ExprKind::Repeat { count, .. } = &mut e.kind
                && let TyKind::Array { len, .. } = self.types.kind(e.ty)
            {
                *count = *len;
            }
            e.span = span;
            e.origin = *nodes.entry(e.origin).or_insert_with_key(|node| self.copied_node(*node));
            self.b.exprs.push(e);
        }
        ExprId(value.value.0 + first_expr)
    }

    /// The id of the copy of the node `node` of a default value; it may be a copy itself, of a default value that a call
    /// in this one uses.
    fn copied_node(&mut self, node: NodeId) -> NodeId {
        let copy = self.inserted_node();
        if let Some(d) = self.defaults.values.copies.get(&node).copied() {
            self.defaults.values.copies.insert(copy, d);
        }
        copy
    }

    /// The id of a new node of a copied default value.
    fn inserted_node(&mut self) -> NodeId {
        self.defaults.inserted_nodes += 1;
        NodeId::inserted(self.defaults.inserted_nodes)
    }

    /// Reports the call at `span`, which is part of the default value `d` of the parameter `param` and leaves out this
    /// very argument.
    fn reject_recursive_default(&mut self, d: DefId, param: &str, span: Span) -> ExprId {
        let label = self.def_label(d, format!("the default value of `{param}` is declared here"));
        let error = self
            .err(span, format!("the default value of `{param}` contains itself"))
            .with_label(label)
            .note(format!(
                "this call leaves out `{param}`, so the default value stands here again: evaluating it would never end"
            ))
            .hint(format!("pass the argument in this call: `{param}: ..`"));
        let node = self.inserted_node();
        self.reject(error, node)
    }

    /// The default value `d` as written, on one line.
    pub(in crate::passes::type_checker) fn default_text(&self, d: DefId) -> String {
        let def = self.program.def(d);
        let source = &self.program.module(def.module).source;
        source.get(def.span.lo..def.span.hi).unwrap_or_default().split_whitespace().collect::<Vec<_>>().join(" ")
    }
}
