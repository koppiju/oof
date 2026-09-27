use super::{lookup_binding_segment, type_resolver};
use crate::datastructures::context::context::{
    Binding, Context, ModuleId, ScopeId, ScopeKind, SymbolData, SymbolOrigin,
};
use crate::datastructures::ir::ast::*;
use crate::utils::diagnostics::{Diagnostic, DiagnosticKind, ErrorKind, ResolverError};
use ariadne::{Color, Fmt};

pub fn resolve_expression(
    expr: &LocatedExpression,
    ctx: &mut Context,
    current_module: ModuleId,
    parent_scope: ScopeId,
) {
    match &*expr.node {
        Expression::Literal(_) => (),
        Expression::Identifier(id) => {
            resolve_identifier(id, expr, parent_scope, current_module, ctx);
        }
        Expression::Unsafe(unsafe_expr) => {
            resolve_expression(unsafe_expr, ctx, current_module, parent_scope);
        }
        Expression::List(elements) => {
            for element in elements {
                resolve_expression(element, ctx, current_module, parent_scope);
            }
        }
        Expression::ListInitializer {
            init_elem,
            n_elements: _,
        } => {
            resolve_expression(init_elem, ctx, current_module, parent_scope);
        }
        Expression::Block(expressions, _last_terminated) => {
            let scope_id = ctx.alloc_scope(current_module, Some(parent_scope), ScopeKind::Block);
            ctx.scope_map.insert(expr.node_id, scope_id.clone());
            for expr in expressions {
                resolve_expression(expr, ctx, current_module, scope_id);
            }
        }
        Expression::Unary { operator, operand } => {
            resolve_unary(operator, operand, ctx, current_module, parent_scope);
        }
        Expression::Binary {
            left,
            operator,
            right,
        } => {
            resolve_binary(
                expr.node_id,
                left,
                operator,
                right,
                ctx,
                current_module,
                parent_scope,
            );
        }
        Expression::LocalVariable(variable) => {
            resolve_variable_definition(variable, ctx, current_module, parent_scope, expr.node_id);
        }
        Expression::Conditional {
            conditional_branches,
            else_branch,
        } => {
            for branch in conditional_branches {
                resolve_expression(&branch.node.condition, ctx, current_module, parent_scope);
                resolve_expression(&branch.node.expression, ctx, current_module, parent_scope);
            }

            if let Some(else_branch) = else_branch {
                resolve_expression(else_branch, ctx, current_module, parent_scope);
            }
        }
        Expression::Loop { condition, body } => {
            resolve_expression(condition, ctx, current_module, parent_scope);
            resolve_expression(body, ctx, current_module, parent_scope);
        }
        Expression::Return(opt_expr) => {
            if let Some(expr) = opt_expr {
                resolve_expression(expr, ctx, current_module, parent_scope);
            }
        }
    }
}

fn resolve_identifier(
    id: &str,
    expr: &LocatedExpression,
    parent_scope: ScopeId,
    current_module: ModuleId,
    ctx: &mut Context,
) {
    resolve_identifier_name(
        id,
        expr.node_id,
        expr.location,
        parent_scope,
        current_module,
        ctx,
    );
}

pub fn resolve_variable_definition(
    variable_def: &VariableDefinition,
    ctx: &mut Context,
    current_module: ModuleId,
    parent_scope: ScopeId,
    node_id: NodeId,
) {
    if let Some(value) = &variable_def.value {
        resolve_expression(value, ctx, current_module, parent_scope);
    }

    let ty =
        type_resolver::syntactic_type_to_semantic_type(&variable_def.dtype, ctx, current_module);
    let type_id = ctx.get_or_alloc_type(ty);

    let symbol = SymbolData::new_variable(
        variable_def.name.node.clone(),
        current_module,
        parent_scope,
        SymbolOrigin::Ast(node_id),
        variable_def.is_pub,
        type_id,
        variable_def.is_mut,
        variable_def.name.location,
    );

    match ctx.declare_symbol(symbol) {
        Ok(_) => {}
        Err(existing_symbol) => {
            let mod_path = ctx.modules[current_module.0].source_path.clone();
            let existing_sym_loc = ctx.symbols[existing_symbol.0].location;
            ctx.modules[current_module.0].diagnostics.push(Diagnostic {
                msg: format!(
                    "Symbol '{}' is already declared in this scope",
                    variable_def.name.node.clone().fg(Color::Fixed(3))
                ),
                loc: variable_def.name.location,
                mod_path,
                kind: DiagnosticKind::Error(ErrorKind::ResolverError(
                    ResolverError::SymbolAlreadyDeclared {
                        existing_symbol_location: existing_sym_loc,
                    },
                )),
            });
        }
    }
}

fn resolve_unary(
    operator: &LocatedOperator,
    operand: &LocatedExpression,
    ctx: &mut Context,
    current_module: ModuleId,
    parent_scope: ScopeId,
) {
    resolve_expression(operand, ctx, current_module, parent_scope);

    match &operator.node {
        Operator::Call(arguments) => {
            for arg in arguments {
                resolve_expression(arg, ctx, current_module, parent_scope);
            }
        }
        Operator::Subscript(subscript) => {
            resolve_expression(subscript, ctx, current_module, parent_scope);
        }
        _ => (),
    }
}

fn resolve_binary(
    node_id: NodeId,
    left: &LocatedExpression,
    operator: &LocatedOperator,
    right: &LocatedExpression,
    ctx: &mut Context,
    current_module: ModuleId,
    parent_scope: ScopeId,
) {
    match operator.node {
        Operator::NamespaceResolution => {
            resolve_namespace_resolution(node_id, left, right, ctx, current_module, parent_scope);
        }
        _ => {
            resolve_expression(left, ctx, current_module, parent_scope);
            resolve_expression(right, ctx, current_module, parent_scope);
        }
    }
}

fn resolve_namespace_resolution(
    node_id: NodeId,
    left: &LocatedExpression,
    right: &LocatedExpression,
    ctx: &mut Context,
    current_module: ModuleId,
    parent_scope: ScopeId,
) {
    let Some(left_binding) = resolve_binding_expression(left, ctx, current_module, parent_scope)
    else {
        return;
    };

    let Expression::Identifier(segment_name) = &*right.node else {
        unreachable!("namespace resolution rhs must be an identifier");
    };

    match lookup_binding_segment(
        ctx,
        current_module,
        left_binding,
        segment_name,
        right.location,
    ) {
        Ok(binding) => {
            ctx.name_resolution_data
                .node_bindings
                .insert(right.node_id, binding.clone());
            ctx.name_resolution_data
                .node_bindings
                .insert(node_id, binding);
        }
        Err(diagnostic) => ctx.modules[current_module.0].diagnostics.push(diagnostic),
    }
}

fn resolve_binding_expression(
    expr: &LocatedExpression,
    ctx: &mut Context,
    current_module: ModuleId,
    parent_scope: ScopeId,
) -> Option<Binding> {
    match &*expr.node {
        Expression::Identifier(name) => resolve_identifier_name(
            name,
            expr.node_id,
            expr.location,
            parent_scope,
            current_module,
            ctx,
        ),
        Expression::Binary {
            left,
            operator,
            right,
        } if matches!(operator.node, Operator::NamespaceResolution) => {
            resolve_namespace_resolution(
                expr.node_id,
                left,
                right,
                ctx,
                current_module,
                parent_scope,
            );

            ctx.name_resolution_data
                .node_bindings
                .get(&expr.node_id)
                .cloned()
        }
        _ => {
            resolve_expression(expr, ctx, current_module, parent_scope);
            None
        }
    }
}

fn lookup_unqualified_binding(
    ctx: &Context,
    current_module: ModuleId,
    scope_id: ScopeId,
    name: &str,
) -> Option<Binding> {
    if let Some(symbol_id) = ctx.lookup_symbol_visible_from_scope(scope_id, name) {
        return Some(Binding::Symbol(symbol_id));
    }

    ctx.modules[current_module.0]
        .module_bindings
        .get(name)
        .copied()
        .map(Binding::Module)
}

fn resolve_identifier_name(
    id: &str,
    node_id: NodeId,
    location: Location,
    parent_scope: ScopeId,
    current_module: ModuleId,
    ctx: &mut Context,
) -> Option<Binding> {
    let binding = lookup_unqualified_binding(ctx, current_module, parent_scope, id);

    let Some(binding) = binding else {
        let mod_path = ctx.modules[current_module.0].source_path.clone();
        ctx.modules[current_module.0].diagnostics.push(Diagnostic {
            msg: format!("Undefined identifier '{}'", id.fg(Color::Fixed(3))),
            loc: location,
            mod_path,
            kind: DiagnosticKind::Error(ErrorKind::ResolverError(
                ResolverError::UndefinedIdentifier(id.to_string()),
            )),
        });
        return None;
    };

    ctx.name_resolution_data
        .node_bindings
        .insert(node_id, binding.clone());
    Some(binding)
}
