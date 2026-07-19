use crate::datastructures::context::context::Context;
use crate::datastructures::ir::ast::{Expression, Literal, LocatedExpression, Operator};
use crate::datastructures::place_tree::place::{Index, PlaceId, PlacePath, Projection};
use crate::datastructures::place_tree::place_tree::PlaceTreeBuilder;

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
        Expression::Identifier(i) => Some(PlacePath {
            base: {
                println!("!! id = {}", i);
                ptb.lookup(i).unwrap()
            },
            projections: vec![],
        }),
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
                    // TODO: constant indices require const-expr analysis
                    let mut base_place_path = base.expect("base is a place [type error otherwise]");
                    base_place_path
                        .projections
                        .push(Projection::Index(Index::Dynamic));
                    Some(base_place_path)
                }
                Operator::MemberAccess(id) => {
                    let mut base_place_path = base.expect("base is a place [type error otherwise]");
                    base_place_path
                        .projections
                        .push(Projection::Field(id.node.clone()));
                    Some(base_place_path)
                }
                Operator::Deref => {
                    let mut base_place_path = base.expect("base is a place [type error otherwise]");
                    base_place_path.projections.push(Projection::Deref);
                    Some(base_place_path)
                }
                Operator::AddressOf => {
                    // TODO: diagnostic!
                    assert!(base.is_some(), "base is a place");
                    None
                }
                _ => None,
            }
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
