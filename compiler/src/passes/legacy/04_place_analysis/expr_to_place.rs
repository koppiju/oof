use crate::datastructures::context::{Binding, Context, Ty};
use crate::datastructures::ir::legacy::ast::{Expression, Literal, LocatedExpression, Operator};
use crate::datastructures::ir::legacy::oir::place_tree::place::{Index, PlacePath, Projection};
use crate::datastructures::ir::legacy::oir::place_tree::place_tree::PlaceTreeBuilder;

pub fn expr_to_place(
    expr: &LocatedExpression,
    ctx: &mut Context,
    ptb: &PlaceTreeBuilder,
) -> Option<PlacePath> {
    if ctx.place_path_of.contains_key(&expr.node_id) {
        return Some(ctx.place_path_of[&expr.node_id].clone());
    }

    let place_path = match &*expr.node {
        Expression::Literal(_) => None,
        Expression::Identifier(_) => {
            let Binding::Symbol(symbol) = ctx.name_resolution_data.node_bindings.get(&expr.node_id)? else {
                return None;
            };
            
            Some(PlacePath {
                base: ptb.lookup_symbol(*symbol)?,
                projections: vec![],
            })
        }
        Expression::Unsafe(u) => expr_to_place(&u, ctx, ptb),
        Expression::List(_) => None,
        Expression::ListInitializer {
            init_elem: _,
            n_elements: _,
        } => None,
        Expression::Block(expressions, last_terminated) => {
            if !last_terminated && expressions.len() > 0 {
                expr_to_place(&expressions.last().unwrap(), ctx, ptb)
            } else {
                None
            }
        }
        Expression::Unary { operator, operand } => {
            if matches!(&operator.node, Operator::Call(_)) {
                return None;
            }

            let base = expr_to_place(&operand, ctx, ptb);
            match &operator.node {
                Operator::Subscript(args) => {
                    indexed_place(operand, args, ctx, ptb)
                }
                Operator::MemberAccess(id) => {
                    let mut base_place_path = base.expect("base is a place [type error otherwise]");
                    base_place_path
                        .projections
                        .push(Projection::Field(id.node.clone()));
                    
                    Some(base_place_path)
                }
                Operator::Deref => dereferenced_place(operand, ctx, ptb),
                Operator::AddressOf => {
                    // TODO: diagnostic!
                    assert!(base.is_some(), "base is a place");
                    None
                }
                _ => None,
            }
        }
        Expression::Binary { operator, .. }
            if matches!(operator.node, Operator::NamespaceResolution) =>
        {
            let Binding::Symbol(symbol) = ctx.name_resolution_data.node_bindings.get(&expr.node_id)? else {
                return None;
            };
            
            Some(PlacePath {
                base: ptb.lookup_symbol(*symbol)?,
                projections: vec![],
            })
        }
        Expression::Binary {
            left,
            operator,
            right,
        } => {
            expr_to_place(left, ctx, ptb);
            expr_to_place(right, ctx, ptb);
            None
        }
        Expression::LocalVariable(v) => {
            if let Some(val) = &v.value {
                expr_to_place(val, ctx, ptb);
            }

            None
        }
        Expression::Conditional {
            conditional_branches,
            else_branch,
        } => {
            for cb in conditional_branches {
                expr_to_place(&cb.node.condition, ctx, ptb);
                expr_to_place(&cb.node.expression, ctx, ptb);
            }

            if let Some(eb) = else_branch {
                expr_to_place(eb, ctx, ptb);
            }

            None
        }
        Expression::Loop { condition, body } => {
            expr_to_place(&condition, ctx, ptb);
            expr_to_place(&body, ctx, ptb);

            None
        }
        Expression::Return(v) => {
            if let Some(val) = v {
                expr_to_place(val, ctx, ptb);
            }

            None
        }
    };

    if let Some(ppath) = &place_path {
        ctx.place_path_of.insert(expr.node_id, ppath.clone());
    }

    place_path
}

pub fn indexed_place(
    operand: &LocatedExpression,
    index: &LocatedExpression,
    ctx: &mut Context,
    ptb: &PlaceTreeBuilder,
) -> Option<PlacePath> {
    let mut path = expr_to_place(operand, ctx, ptb)?;
    if matches!(ctx.types[ctx.type_of[&operand.node_id].0], Ty::Slice { .. }) {
        path.projections.push(Projection::Deref);
    }
    
    path.projections.push(index_projection(index));
    Some(path)
}

pub fn index_projection(index: &LocatedExpression) -> Projection {
    let index = match &*index.node {
        Expression::Literal(Literal::Int(value)) => usize::try_from(*value)
            .map(Index::Constant)
            .unwrap_or(Index::Dynamic),
        _ => Index::Dynamic,
    };
    
    Projection::Index(index)
}

pub fn dereferenced_place(
    operand: &LocatedExpression,
    ctx: &mut Context,
    ptb: &PlaceTreeBuilder,
) -> Option<PlacePath> {
    if let Expression::Unsafe(inner) = &*operand.node {
        return dereferenced_place(inner, ctx, ptb);
    }

    let mut path = expr_to_place(operand, ctx, ptb)?;
    if !matches!(&*operand.node, Expression::Unary { operator, .. }
        if matches!(operator.node, Operator::Subscript(_)))
    {
        path.projections.push(Projection::Deref);
    }

    Some(path)
}
