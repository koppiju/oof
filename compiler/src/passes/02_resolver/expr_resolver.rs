use crate::datastructures::context::context::{Binding, Context, ModuleId, ScopeId};
use crate::datastructures::ir::ast::*;
use crate::utils::diagnostics::{Diagnostic, DiagnosticKind, ErrorKind};

pub fn resolve_expression(
    expr: &LocatedExpression,
    ctx: &mut Context,
    current_module: ModuleId,
    parent_scope: ScopeId,
) {
    match &*expr.node {
        Expression::Literal(_) => (),
        Expression::Identifier(id) => {
            resolve_identifier(id, expr, parent_scope, current_module, ctx)
        }
        Expression::Unsafe(unsafe_expr) => {
            resolve_expression(unsafe_expr, ctx, current_module, parent_scope);
        }
        Expression::List(elements) => {
            resolve_list(elements, ctx, current_module, parent_scope);
        }
        _ => todo!("not implemented yet"),
    }
}

fn resolve_identifier(
    id: &str,
    expr: &LocatedExpression,
    parent_scope: ScopeId,
    current_module: ModuleId,
    ctx: &mut Context,
) {
    let binding = ctx
        .lookup_symbol_visible_from_scope(parent_scope, id)
        .map(Binding::Symbol)
        .or_else(|| {
            ctx.modules[current_module.0]
                .module_bindings
                .get(id)
                .copied()
                .map(Binding::Module)
        });

    let Some(binding) = binding else {
        let mod_path = ctx.modules[current_module.0].source_path.clone();
        ctx.modules[current_module.0].diagnostics.push(Diagnostic {
            msg: format!("Undefined identifier '{}'", id),
            loc: expr.location,
            mod_path,
            kind: DiagnosticKind::Error(ErrorKind::UndefinedIdentifier(id.to_string())),
        });
        return;
    };

    ctx.name_resolution_data
        .node_bindings
        .insert(expr.node_id, binding);
}

fn resolve_list(
    elements: &[LocatedExpression],
    ctx: &mut Context,
    current_module: ModuleId,
    parent_scope: ScopeId,
) {
    for element in elements {
        resolve_expression(element, ctx, current_module, parent_scope);
    }
}
