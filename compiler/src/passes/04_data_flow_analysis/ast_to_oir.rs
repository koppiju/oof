use crate::datastructures::ir::oir;
use crate::datastructures::context::context::{
    Binding, Context, ModuleState, ScopeId, SymbolKind, SymbolKindState, Ty, TypeId,
};
use crate::datastructures::ir::ast::{
    Expression, FunctionDefinition, Item, LocatedExpression, Operator,
};
use crate::datastructures::ir::oir::{
    CallArgument, CallResult, CallResultEffect, ControlFlowPrimitive, FunctionOir,
    FunctionReference, ModuleOir, Operation,
};
use crate::datastructures::place_tree::place::{Lifetime, NodeOrEos, PlaceId, PlacePath, PointInTime, Projection};
use crate::datastructures::place_tree::place_tree::{PlaceTree, PlaceTreeBuilder};
use crate::passes::data_flow_analysis::expr_to_place::expr_to_place;
use crate::passes::resolver::{FLOAT_TY_ID, VOID_TY_ID};

use super::function_summary::summarize_return;

pub fn ast_to_oir(ctx: &mut Context) {
    for mod_id in 0..ctx.modules.len() {
        let mut module = ctx.modules.remove(mod_id);
        let ModuleState::Parsed(ast) = module.state else {
            panic!("");
        };

        let mut functions: Vec<FunctionOir> = Vec::new();
        for item in &ast.items {
            match &item.node {
                Item::GlobalFunction(f) => {
                    functions.push(fn_to_oir(&f.node, ctx, module.root_scope));
                }
                Item::Extern(e) => {
                    for f in e {
                        functions.push(fn_to_oir(&f.node, ctx, module.root_scope));
                    }
                }
                _ => {}
            }
        }

        module.state = ModuleState::AstAndOir(ast, ModuleOir { functions });         
        ctx.modules.push(module);
    }
}

pub fn fn_to_oir(fn_def: &FunctionDefinition, ctx: &mut Context, root_scope: ScopeId) -> FunctionOir {
    let mut control_flow_graph: Vec<ControlFlowPrimitive> = Vec::new();
    let mut ptb: PlaceTreeBuilder = PlaceTreeBuilder::new(ctx, root_scope);
    let symbol = ctx
        .lookup_symbol_in_scope(root_scope, &fn_def.name.node)
        .expect("function must have been declared");
    let SymbolKindState::Declared(SymbolKind::Function(signature)) =
        &ctx.symbols[symbol.0].symbol_kind
    else {
        panic!("function signature must have been resolved");
    };
    let return_type = signature.return_type;
    let parameter_types = signature.parameters.clone();
    let mut parameter_places = Vec::with_capacity(fn_def.parameters.len());

    for param in &fn_def.parameters {
        let (internal, external) = ptb.declare_parameter(&param.node, root_scope, ctx);
        parameter_places.push(internal.clone());
        if let Some(external) = external {
            control_flow_graph.push(ControlFlowPrimitive::Operation(Operation::Borrow {
                from: Some(external),
                to: Some(internal),
                is_mut: false,
            }));
        }
    }

    let return_place = if return_type.0 == VOID_TY_ID {
        None
    } else {
        Some(ptb.declare_return_place(return_type, root_scope, ctx))
    };

    if let Some(body) = &fn_def.body {
        control_flow_graph.extend(function_body_to_oir(
            body,
            return_place.clone(),
            &mut ptb,
            ctx,
            root_scope,
        ));
    }

    let summary = summarize_return(
        return_type,
        return_place.as_ref(),
        &parameter_places,
        &parameter_types,
        &control_flow_graph,
        ctx,
    );

    return FunctionOir {
        symbol,
        name: fn_def.name.node.clone(),
        parameters: fn_def
            .parameters
            .iter()
            .map(|parameter| parameter.node.name.node.clone())
            .collect(),
        parameter_places,
        return_type,
        return_place,
        summary,
        control_flow_graph,
        place_tree: ptb.build(),
    };
}

fn function_body_to_oir(
    body: &LocatedExpression,
    return_place: Option<PlacePath>,
    ptb: &mut PlaceTreeBuilder,
    ctx: &mut Context,
    parent_scope: ScopeId,
) -> Vec<ControlFlowPrimitive> {
    let Expression::Block(expressions, last_terminated) = &*body.node else {
        let mut primitives = if let Some(return_place) = return_place {
            return_expression_to_oir(body, return_place, ptb, ctx, parent_scope)
        } else {
            expression_to_oir(&body.node, ptb, ctx, parent_scope)
        };
        primitives.push(ControlFlowPrimitive::Return);
        return primitives;
    };

    let Some((last, preceding)) = expressions.split_last() else {
        return vec![ControlFlowPrimitive::Return];
    };

    if *last_terminated {
        let mut primitives = expression_to_oir(&body.node, ptb, ctx, parent_scope);
        if !matches!(primitives.last(), Some(ControlFlowPrimitive::Return)) {
            primitives.push(ControlFlowPrimitive::Return);
        }
        return primitives;
    }

    let mut primitives = preceding
        .iter()
        .flat_map(|expr| expression_to_oir(&expr.node, ptb, ctx, parent_scope))
        .collect::<Vec<_>>();

    if let Some(return_place) = return_place {
        primitives.extend(return_expression_to_oir(
            last,
            return_place,
            ptb,
            ctx,
            parent_scope,
        ));
    } else {
        primitives.extend(expression_to_oir(&last.node, ptb, ctx, parent_scope));
    }

    primitives.push(ControlFlowPrimitive::Return);
    primitives
}

pub fn expression_to_oir(expr: &Expression, ptb: &mut PlaceTreeBuilder, ctx: &mut Context, parent_scope: ScopeId) -> Vec<ControlFlowPrimitive> {
    match expr {
        Expression::Literal(l) => vec![],
        Expression::Identifier(i) => {
            let place_id = ptb.lookup(i);
            vec![
                ControlFlowPrimitive::Operation( Operation::Read { from: Some(PlacePath{
                    base: place_id.expect("identifier must eval to place"),
                    projections: vec![]
                })})
            ]
        },
        Expression::Unsafe(e) => expression_to_oir(expr, ptb, ctx, parent_scope),
        Expression::List(l) => {
            let mut cfps = vec![];

            for elem in l {
                cfps.extend(expression_to_oir(&elem.node, ptb, ctx, parent_scope));
            }

            cfps
        },
        Expression::ListInitializer { init_elem, n_elements } => {
            expression_to_oir(&*init_elem.node, ptb, ctx, parent_scope)
        },
        Expression::Block(exprs, last_terminated) => {
            let mut cfps = vec![];

            // FIXME pass block scope instead parent_scope!

            for elem in exprs {
                cfps.extend(expression_to_oir(&elem.node, ptb, ctx, parent_scope));
            }

            cfps
        },
        Expression::Unary { operator, operand } => {
            match &operator.node {
                Operator::Call (args) => {
                    call_to_oir(operand, args, None, ptb, ctx, parent_scope).0
                },
                Operator::Subscript ( subscript ) => {
                    let mut v= vec![];
                    v.extend(expression_to_oir(&operand.node, ptb, ctx, parent_scope));
                    v.extend(expression_to_oir(&subscript.node, ptb, ctx, parent_scope));
                    v
                },
                Operator::Deref => {
                    let from = expr_to_place(operand, ctx, ptb).map(|mut path| {
                        path.projections.push(Projection::Deref);
                        path
                    });
                    vec![ControlFlowPrimitive::Operation(Operation::Read { from })]
                },
                _ => {
                    expression_to_oir(&operand.node, ptb, ctx, parent_scope)
                }
            }
        },
        Expression::Binary { left, operator, right } => {
            let mut v= vec![];
            let is_assignment = matches!(operator.node, Operator::Assignment);

            if !is_assignment {
                v.extend(expression_to_oir(&left.node, ptb, ctx, parent_scope));
            }

            let type_is_primitive = ctx.type_of[&right.node_id].0 <= FLOAT_TY_ID;
            if is_assignment {
                let to = expr_to_place(left, ctx, ptb);

                if let Expression::Unary { operator, operand } = &*right.node {
                    if let Operator::Call(args) = &operator.node {
                        v.extend(call_to_oir(operand, args, to, ptb, ctx, parent_scope).0);
                        return v;
                    }
                }

                v.extend(expression_to_oir(&right.node, ptb, ctx, parent_scope));

                if type_is_primitive {
                    let from = expr_to_place(right, ctx, ptb);
                    if from.is_some() {
                        v.push(ControlFlowPrimitive::Operation(Operation::Read { from }));
                    }

                    if to.is_some() {
                        v.push(ControlFlowPrimitive::Operation(Operation::Write{ to }));
                    }
                } else if matches!(
                    &*right.node,
                    Expression::Unary { operator, .. }
                        if matches!(operator.node, Operator::AddressOf)
                ) {
                    let from = match &*right.node {
                        Expression::Unary { operator, operand }
                            if matches!(&operator.node, Operator::AddressOf) =>
                        {
                            expr_to_place(operand, ctx, ptb)
                        }
                        _ => expr_to_place(right, ctx, ptb),
                    };
                    v.push(ControlFlowPrimitive::Operation(Operation::Borrow{ from, to, is_mut: false }));
                }                
                else {
                    let from = expr_to_place(right, ctx, ptb);
                    v.push(ControlFlowPrimitive::Operation(Operation::Move{ from, to }));
                }
            } else {
                v.extend(expression_to_oir(&right.node, ptb, ctx, parent_scope));
            }

            v
        },
        Expression::LocalVariable(v) => {
            let mut stmts= vec![];
            let var_place = ptb.declare_variable(v, parent_scope, ctx);
            
            if let Some(val) = &v.value {
                if let Expression::Unary { operator, operand } = &*val.node {
                    if let Operator::Call(args) = &operator.node {
                        stmts.extend(
                            call_to_oir(
                                operand,
                                args,
                                Some(var_place),
                                ptb,
                                ctx,
                                parent_scope,
                            )
                            .0,
                        );
                        return stmts;
                    }
                }

                let expr_place = match &*val.node {
                    Expression::Unary { operator, operand }
                        if matches!(&operator.node, Operator::AddressOf) =>
                    {
                        expr_to_place(operand, ctx, ptb)
                    }
                    _ => expr_to_place(val, ctx, ptb),
                };

                if matches!(
                    &*val.node,
                    Expression::Unary { operator, .. }
                        if matches!(operator.node, Operator::AddressOf)
                ) {
                    stmts.push(ControlFlowPrimitive::Operation(Operation::Borrow { 
                        from: expr_place, 
                        to: Some(var_place), 
                        is_mut: false
                    }));
                } else if matches!(ctx.types[ctx.type_of[&val.node_id].0], Ty::Primitive(_)) {
                    stmts.extend(expression_to_oir(&val.node, ptb, ctx, parent_scope));
                    stmts.push(ControlFlowPrimitive::Operation(Operation::Write {
                        to: Some(var_place),
                    }));
                } else {
                    stmts.push(ControlFlowPrimitive::Operation(Operation::Move {
                        from: expr_place,
                        to: Some(var_place),
                    }));
                }
            }

            // here + in call -> create borrow, move, ...
            
           
            stmts
        },
        Expression::Conditional { conditional_branches, else_branch } => {
            let mut v= vec![];

            for branch in conditional_branches {
                let mut b= vec![];
                b.extend(expression_to_oir(&branch.node.condition.node, ptb, ctx, parent_scope));
                b.extend(expression_to_oir(&branch.node.expression.node, ptb, ctx, parent_scope));
                v.push(ControlFlowPrimitive::Block { facts: b });
            }

            if let Some(eb) = else_branch {
                let block = ControlFlowPrimitive::Block { 
                    facts: expression_to_oir(&eb.node, ptb, ctx, parent_scope) 
                };
                v.push(block);
            } else {
                v.push(ControlFlowPrimitive::Block { facts: vec![] });
            }

            vec![ControlFlowPrimitive::Condition { branches: v }]
        },
        Expression::Loop { condition, body } => {
            let mut v = vec![];
            v.extend(expression_to_oir(&condition.node, ptb, ctx, parent_scope));
            v.extend(expression_to_oir(&body.node, ptb, ctx, parent_scope));

            vec![ControlFlowPrimitive::Loop{ body: Box::new(ControlFlowPrimitive::Block { facts: v }) }]
        }
        Expression::Return(v) => {
            let mut primitives = vec![];

            if let (Some(val), Some(return_place)) = (v, ptb.return_place()) {
                primitives.extend(return_expression_to_oir(
                    val,
                    return_place,
                    ptb,
                    ctx,
                    parent_scope,
                ));
            }

            primitives.push(ControlFlowPrimitive::Return);
            primitives
        }
    }
}

fn return_expression_to_oir(
    value: &LocatedExpression,
    return_place: PlacePath,
    ptb: &mut PlaceTreeBuilder,
    ctx: &mut Context,
    parent_scope: ScopeId,
) -> Vec<ControlFlowPrimitive> {
    match &*value.node {
        Expression::Unsafe(inner) => {
            return_expression_to_oir(inner, return_place, ptb, ctx, parent_scope)
        }
        Expression::Block(expressions, last_terminated) if !last_terminated => {
            let Some((last, preceding)) = expressions.split_last() else {
                return vec![];
            };

            let mut primitives = preceding
                .iter()
                .flat_map(|expr| expression_to_oir(&expr.node, ptb, ctx, parent_scope))
                .collect::<Vec<_>>();

            primitives.extend(return_expression_to_oir(
                last,
                return_place,
                ptb,
                ctx,
                parent_scope,
            ));

            primitives
        }
        Expression::Conditional {
            conditional_branches,
            else_branch,
        } => {
            let mut branches = conditional_branches
                .iter()
                .map(|branch| {
                    let mut facts = expression_to_oir(
                        &branch.node.condition.node,
                        ptb,
                        ctx,
                        parent_scope,
                    );
                    facts.extend(return_expression_to_oir(
                        &branch.node.expression,
                        return_place.clone(),
                        ptb,
                        ctx,
                        parent_scope,
                    ));
                    ControlFlowPrimitive::Block { facts }
                })
                .collect::<Vec<_>>();

            if let Some(else_branch) = else_branch {
                branches.push(ControlFlowPrimitive::Block {
                    facts: return_expression_to_oir(
                        else_branch,
                        return_place,
                        ptb,
                        ctx,
                        parent_scope,
                    ),
                });
            } else {
                branches.push(ControlFlowPrimitive::Block { facts: vec![] });
            }
            
            vec![ControlFlowPrimitive::Condition { branches }]
        }
        Expression::Unary { operator, operand } if matches!(operator.node, Operator::AddressOf) => {
            vec![ControlFlowPrimitive::Operation(Operation::Borrow {
                from: expr_to_place(operand, ctx, ptb),
                to: Some(return_place),
                is_mut: false,
            })]
        }
        Expression::Unary { operator, operand } => {
            if let Operator::Call(arguments) = &operator.node {
                call_to_oir(
                    operand,
                    arguments,
                    Some(return_place),
                    ptb,
                    ctx,
                    parent_scope,
                )
                .0
            } else {
                return_value_to_oir(value, return_place, ptb, ctx, parent_scope)
            }
        }
        _ => return_value_to_oir(value, return_place, ptb, ctx, parent_scope),
    }
}

fn return_value_to_oir(
    value: &LocatedExpression,
    return_place: PlacePath,
    ptb: &mut PlaceTreeBuilder,
    ctx: &mut Context,
    parent_scope: ScopeId,
) -> Vec<ControlFlowPrimitive> {
    if matches!(ctx.types[ctx.type_of[&value.node_id].0], Ty::Primitive(_)) {
        let mut primitives = expression_to_oir(&value.node, ptb, ctx, parent_scope);
        primitives.push(ControlFlowPrimitive::Operation(Operation::Write {
            to: Some(return_place),
        }));
        primitives
    } else {
        vec![ControlFlowPrimitive::Operation(Operation::Move {
            from: expr_to_place(value, ctx, ptb),
            to: Some(return_place),
        })]
    }
}

fn call_to_oir(
    callee: &LocatedExpression,
    args: &[LocatedExpression],
    destination: Option<PlacePath>,
    ptb: &mut PlaceTreeBuilder,
    ctx: &mut Context,
    parent_scope: ScopeId,
) -> (Vec<ControlFlowPrimitive>, Option<PlacePath>) {
    let mut primitives = vec![];
    let mut arguments = Vec::with_capacity(args.len());
    let callee = callee_reference(callee, ctx);
    let SymbolKindState::Declared(SymbolKind::Function(signature)) =
        &ctx.symbols[callee.symbol.0].symbol_kind
    else {
        panic!("call target must have a function signature");
    };
    let return_type = signature.return_type;

    for arg in args {
        match &*arg.node {
            Expression::Unary { operator, operand }
                if matches!(operator.node, Operator::AddressOf) =>
            {
                arguments.push(CallArgument::Borrow {
                    from: expr_to_place(operand, ctx, ptb)
                        .expect("borrow argument must originate from a place"),
                    is_mut: false,
                });
            }
            Expression::Unary { operator, operand } => {
                if let Operator::Call(args) = &operator.node {
                    let (nested_call, nested_result) =
                        call_to_oir(operand, args, None, ptb, ctx, parent_scope);
                    primitives.extend(nested_call);
                    arguments.push(CallArgument::Value(nested_result));
                } else {
                    let from = expr_to_place(arg, ctx, ptb);
                    if from.is_none() {
                        primitives.extend(expression_to_oir(&arg.node, ptb, ctx, parent_scope));
                    }
                    arguments.push(CallArgument::Value(from));
                }
            }
            _ => {
                let from = expr_to_place(arg, ctx, ptb);
                if from.is_none() {
                    primitives.extend(expression_to_oir(&arg.node, ptb, ctx, parent_scope));
                }
                arguments.push(CallArgument::Value(from));
            }
        }
    }

    let result_place = if return_type.0 == VOID_TY_ID {
        None
    } else {
        Some(ptb.declare_call_result(return_type, parent_scope, ctx))
    };
    let result = result_place.clone().map(|place| CallResult {
        place,
        effect: CallResultEffect::Unresolved,
    });

    primitives.push(ControlFlowPrimitive::Call {
        callee,
        arguments,
        result,
    });

    if let (Some(from), Some(to)) = (result_place.clone(), destination) {
        if matches!(ctx.types[return_type.0], Ty::Primitive(_)) {
            primitives.push(ControlFlowPrimitive::Operation(Operation::Read {
                from: Some(from),
            }));
            primitives.push(ControlFlowPrimitive::Operation(Operation::Write {
                to: Some(to),
            }));
        } else {
            primitives.push(ControlFlowPrimitive::Operation(Operation::Move {
                from: Some(from),
                to: Some(to),
            }));
        }
    }

    (primitives, result_place)
}

fn callee_reference(callee: &LocatedExpression, ctx: &Context) -> FunctionReference {
    if let Some(Binding::Symbol(symbol_id)) =
        ctx.name_resolution_data.node_bindings.get(&callee.node_id)
    {
        return FunctionReference {
            symbol: *symbol_id,
            name: ctx.symbols[symbol_id.0].name.clone(),
        };
    }

    panic!("call target must resolve to a function symbol")
}
