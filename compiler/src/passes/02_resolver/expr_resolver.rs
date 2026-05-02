use crate::datastructures::context::context::{
    Binding, Context, ModuleId, ScopeId, SymbolKind, SymbolKindState, Ty,
};
use crate::datastructures::ir::ast::*;
use crate::utils::diagnostics::{Diagnostic, DiagnosticKind, ErrorKind};

pub fn resolve_expression(
    expr: &LocatedExpression,
    ctx: &mut Context,
    current_module: ModuleId,
    parent_scope: ScopeId,
) {
    // TODO: reconsider whether scope_of_node of node is required!
    ctx.name_resolution_data.scope_of_node.insert(expr.node_id, parent_scope);

    match &*expr.node {
        Expression::Literal(literal) => resolve_literal(literal, expr.node_id, ctx),
        Expression::Identifier(id) => resolve_identifier(id, expr, parent_scope, current_module, ctx),
    }
}

fn resolve_literal(literal: &Literal, node_id: NodeId, ctx: &mut Context) {
    match literal {
        Literal::Int(_) => {
            let typed_id = ctx
                .type_ids
                .get(&Ty::Primitive(PrimitiveDatatype::Int))
                .unwrap();
            ctx.type_of.insert(node_id, *typed_id);
        }
        Literal::Float(_) => {
            let typed_id = ctx
                .type_ids
                .get(&Ty::Primitive(PrimitiveDatatype::Float))
                .unwrap();
            ctx.type_of.insert(node_id, *typed_id);
        }
        Literal::Bool(_) => {
            let typed_id = ctx
                .type_ids
                .get(&Ty::Primitive(PrimitiveDatatype::Bool))
                .unwrap();
            ctx.type_of.insert(node_id, *typed_id);
        }
        Literal::Char(_) => {
            let typed_id = ctx
                .type_ids
                .get(&Ty::Primitive(PrimitiveDatatype::Char))
                .unwrap();
            ctx.type_of.insert(node_id, *typed_id);
        }
        Literal::String(str_lit) => {
            let ty = Ty::Array(
                Box::new(Ty::Primitive(PrimitiveDatatype::Char)),
                str_lit.len(),
            );
            let typed_id = ctx.type_ids.get(&ty).unwrap();
            ctx.type_of.insert(node_id, *typed_id);
        }
    }
}

fn resolve_identifier(
    id: &String,
    expr: &LocatedExpression,
    parent_scope: ScopeId,
    current_module: ModuleId,
    ctx: &mut Context,
) {
    match ctx.lookup_symbol_visible_from_scope(parent_scope, id) {
        None => {
            let mod_path = ctx.modules[current_module.0].source_path.clone();
            ctx.modules[current_module.0].diagnostics.push(Diagnostic {
                msg: format!("Undefined identifier '{}'", id),
                loc: expr.location,
                mod_path: mod_path,
                kind: DiagnosticKind::Error(ErrorKind::UndefinedIdentifier(id.clone())),
            });
            return;
        }
        Some(symbol_id) => match &ctx.symbols[symbol_id.0].symbol_kind {
            SymbolKindState::Declared(decl) => match decl {
                SymbolKind::Variable { ty, .. } => {
                    ctx.type_of.insert(expr.node_id, *ty);
                    ctx.name_resolution_data
                        .binding_of_use
                        .insert(expr.node_id, Binding::Symbol(symbol_id));
                }
                _ => {
                    unreachable!("only variables should be used as identifiers in expressions")
                }
            },
            _ => unreachable!("a declared symbol should have been declared at this stage"),
        },
    };
}
