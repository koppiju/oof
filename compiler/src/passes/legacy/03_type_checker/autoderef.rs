use std::collections::HashMap;

use crate::datastructures::context::{Context, Ty, TypeId};
use crate::datastructures::ir::legacy::ast::{
    Expression, Item, Located, LocatedExpression, ModuleAst, NodeId, Operator,
};

/**
 *  if we have a program, e.g.: 
 * 
 *    1: int main() 
 *    2: {
 *    3:     Point p = get_point_ref();
 *    4:     int   y = p.x;
 *    5:     ...
 *    8:     return 0;
 *    9: }
 * 
 *  for line 6, the ast (in parsed form) contains `p.x` even if interpreted as `(*p).x`
 *  during type checking (through `resolve_operand`).
 *  however further passes require `(*p).x` for the ast to be correct 
 *      & correctly translate into further irs. 
 *  this translation happens through `apply` directly after type checking.
 *  
 *  - `resolve_operand` auto derefs during type checking
 *  - `apply` performs the according ast transformations directly after type checking
 *      such that further passes can continue with the desugared ast
 */

pub fn resolve_operand(
    ctx: &mut Context,
    access: &LocatedExpression,
    operand: &LocatedExpression,
    mut ty: TypeId,
) -> (LocatedExpression, TypeId) {
    let mut resolved = operand.clone();

    while let Ty::Pointer { base, .. } | Ty::Reference { base, .. } = ctx.types[ty.0].clone() {
        let location = resolved.location;
        resolved = LocatedExpression::new_boxed(
            location.lo,
            location.hi,
            Expression::Unary {
                operator: Located::new(location.lo, location.hi, Operator::Deref),
                operand: resolved,
            },
        );

        ty = ctx.get_or_alloc_type(*base);
        ctx.type_of.insert(resolved.node_id, ty);
    }

    if resolved.node_id != operand.node_id {
        ctx.autoderef_operands
            .insert(access.node_id, resolved.clone());
    }

    (resolved, ty)
}

pub fn apply(module: &mut ModuleAst, operands: &mut HashMap<NodeId, LocatedExpression>) {
    for item in &mut module.items {
        match &mut item.node {
            Item::GlobalVariable(variable) => {
                if let Some(value) = &mut variable.node.value {
                    expression(value, operands);
                }
            }
            Item::GlobalFunction(function) => {
                if let Some(body) = &mut function.node.body {
                    expression(body, operands);
                }
            }
            Item::Extern(functions) => {
                for function in functions {
                    if let Some(body) = &mut function.node.body {
                        expression(body, operands);
                    }
                }
            }
            Item::Use { .. } | Item::ProductType { .. } => (),
        }
    }
}

fn expression(expr: &mut LocatedExpression, operands: &mut HashMap<NodeId, LocatedExpression>) {
    match &mut *expr.node {
        Expression::Literal(_) | Expression::Identifier(_) => (),
        Expression::Unsafe(inner) => expression(inner, operands),
        Expression::List(elements) | Expression::Block(elements, _) => {
            for element in elements {
                expression(element, operands);
            }
        }
        Expression::ListInitializer { init_elem, .. } => expression(init_elem, operands),
        Expression::Unary { operator, operand } => {
            if let Some(resolved) = operands.remove(&expr.node_id) {
                *operand = resolved;
            }

            expression(operand, operands);
            match &mut operator.node {
                Operator::Call(arguments) => {
                    for argument in arguments {
                        expression(argument, operands);
                    }
                }
                Operator::Subscript(index) => expression(index, operands),
                _ => (),
            }
        }
        Expression::Binary { left, right, .. } => {
            expression(left, operands);
            expression(right, operands);
        }
        Expression::LocalVariable(variable) => {
            if let Some(value) = &mut variable.value {
                expression(value, operands);
            }
        }
        Expression::Conditional {
            conditional_branches,
            else_branch,
        } => {
            for branch in conditional_branches {
                expression(&mut branch.node.condition, operands);
                expression(&mut branch.node.expression, operands);
            }
            
            if let Some(otherwise) = else_branch {
                expression(otherwise, operands);
            }
        }
        Expression::Loop { condition, body } => {
            expression(condition, operands);
            expression(body, operands);
        }
        Expression::Return(value) => {
            if let Some(value) = value {
                expression(value, operands);
            }
        }
    }
}
