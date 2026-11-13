use crate::datastructures::context::{Context, ModuleId, Ty};
use crate::datastructures::ir::legacy::ast::{Expression, LocatedExpression, Operator};
use crate::utils::diagnostics::{Diagnostic, DiagnosticKind, ErrorKind, TypeError};

pub fn check(
    ctx: &mut Context,
    expression: &LocatedExpression,
    module: ModuleId,
    in_unsafe: bool,
) {
    match &*expression.node {
        Expression::Literal(_) | Expression::Identifier(_) => (),
        Expression::Unsafe(inner) => check(ctx, inner, module, true),
        Expression::List(elements) | Expression::Block(elements, _) => {
            for element in elements {
                check(ctx, element, module, in_unsafe);
            }
        }
        Expression::ListInitializer { init_elem, .. } => check(ctx, init_elem, module, in_unsafe),
        Expression::LocalVariable(variable) => {
            if let Some(value) = &variable.value {
                check(ctx, value, module, in_unsafe);
            }
        }
        Expression::Unary { operator, operand } => {
            if matches!(operator.node, Operator::Call(_)) && !in_unsafe {
                let unsafe_callee = ctx.type_of.get(&operand.node_id).is_some_and(
                    |ty| matches!(&ctx.types[ty.0], Ty::Function(signature) if signature.is_unsafe),
                );

                if unsafe_callee {
                    let mod_path = ctx.modules[module.0].source_path.clone();
                    ctx.modules[module.0].diagnostics.push(Diagnostic {
                        msg: "unsafe function calls require an unsafe context".into(),
                        loc: expression.location,
                        mod_path,
                        kind: DiagnosticKind::Error(ErrorKind::TypeError(
                            TypeError::UnsafeFunctionCall,
                        )),
                    });
                }
            }

            if matches!(operator.node, Operator::Deref) {
                if !in_unsafe
                && matches!(operator.node, Operator::Deref)
                && ctx.type_of.get(&operand.node_id).is_some_and(
                    |ty| matches!(&ctx.types[ty.0], Ty::RawPointer { .. }),
                ){
                    let mod_path = ctx.modules[module.0].source_path.clone();
                    ctx.modules[module.0].diagnostics.push(Diagnostic {
                        msg: "raw pointer dereferences require an unsafe context".into(),
                        loc: expression.location,
                        mod_path,
                        kind: DiagnosticKind::Error(ErrorKind::TypeError(
                            TypeError::UnsafeFunctionCall,
                        )),
                    });
                }
            }

            check(ctx, operand, module, in_unsafe);
            match &operator.node {
                Operator::Call(arguments) => {
                    for argument in arguments {
                        check(ctx, argument, module, in_unsafe);
                    }
                }
                Operator::Subscript(index) => check(ctx, index, module, in_unsafe),
                _ => (),
            }
        }
        Expression::Binary { left, right, .. } => {
            check(ctx, left, module, in_unsafe);
            check(ctx, right, module, in_unsafe);
        }
        Expression::Conditional {
            conditional_branches,
            else_branch,
        } => {
            for branch in conditional_branches {
                check(ctx, &branch.node.condition, module, in_unsafe);
                check(ctx, &branch.node.expression, module, in_unsafe);
            }
            
            if let Some(branch) = else_branch {
                check(ctx, branch, module, in_unsafe);
            }
        }
        Expression::Loop { condition, body } => {
            check(ctx, condition, module, in_unsafe);
            check(ctx, body, module, in_unsafe);
        }
        Expression::Return(value) => {
            if let Some(value) = value {
                check(ctx, value, module, in_unsafe);
            }
        }
    }
}
