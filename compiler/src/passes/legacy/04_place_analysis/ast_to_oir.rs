use crate::datastructures::context::{
    Binding, Context, ModuleState, ScopeId, ScopeKind, SymbolKind, SymbolKindState, Ty, TypeId,
};
use crate::datastructures::ir::legacy::ast::{
    Expression, FunctionDefinition, Item, Literal, LocatedExpression, NodeId, Operator,
};
use crate::datastructures::ir::legacy::oir::{
    CallArgument, CallResult, CallResultEffect, ControlFlowPrimitive, FunctionOir,
    FunctionReference, ModuleOir, Operation,
};
use crate::datastructures::ir::legacy::oir::place_tree::place::{PlacePath, Projection};
use crate::datastructures::ir::legacy::oir::place_tree::place_tree::PlaceTreeBuilder;
use crate::passes::legacy::place_analysis::expr_to_place::{
    dereferenced_place, expr_to_place, indexed_place,
};
use crate::passes::legacy::resolver::{FLOAT_TY_ID, VOID_TY_ID};

use super::function_summary::summarize_return_from_oir;

pub fn ast_to_oir(ctx: &mut Context) {
    let module_count = ctx.modules.len();
    for _ in 0..module_count {
        let mut module = ctx.modules.remove(0);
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

pub fn fn_to_oir(
    fn_def: &FunctionDefinition,
    ctx: &mut Context,
    root_scope: ScopeId,
) -> FunctionOir {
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
    let function_scope = fn_def
        .body
        .as_ref()
        .and_then(|body| ctx.scope_map.get(&body.node_id))
        .and_then(|scope| ctx.scopes[scope.0].parent)
        .unwrap_or(root_scope);

    for param in &fn_def.parameters {
        let (internal, external) = ptb.declare_parameter(&param.node, function_scope, ctx);
        
        // bodyless declarations have no resolved parameter bindings.
        if let Some(symbol) = ctx.name_resolution_data.declared_symbol_of.get(&param.node_id) {
            ptb.bind_symbol(*symbol, internal.base);
        }

        parameter_places.push(internal.clone());
        if let Some(external) = external {
            control_flow_graph.push(ptb.operation(
                param.node.dtype.node_id,
                Operation::Borrow {
                    from: Some(external),
                    to: Some(internal),
                    is_mut: matches!(
                        ctx.types[ctx.type_of[&param.node.dtype.node_id].0],
                        Ty::Reference { is_mut: true, .. }
                    ),
                },
            ));
        }
    }

    let return_place = if return_type.0 == VOID_TY_ID {
        None
    } else {
        Some(ptb.declare_return_place(return_type, function_scope, ctx))
    };

    if let Some(body) = &fn_def.body {
        control_flow_graph.extend(function_body_to_oir(
            body,
            return_place.clone().map(|place| (place, return_type)),
            &mut ptb,
            ctx,
            function_scope,
        ));
    }

    let summary = summarize_return_from_oir(
        return_type,
        return_place.as_ref(),
        &parameter_places,
        &parameter_types,
        &control_flow_graph,
        &ctx.types,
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
    return_place: Option<(PlacePath, TypeId)>,
    ptb: &mut PlaceTreeBuilder,
    ctx: &mut Context,
    parent_scope: ScopeId,
) -> Vec<ControlFlowPrimitive> {
    let Expression::Block(expressions, last_terminated) = &*body.node else {
        let mut primitives = if let Some(return_place) = return_place {
            return_expression_to_oir(body, return_place, ptb, ctx, parent_scope)
        } else {
            expression_to_oir(&body.node, body.node_id, ptb, ctx, parent_scope)
        };

        primitives.push(ptb.return_from(body.node_id, ctx));
        return primitives;
    };

    let Some((last, preceding)) = expressions.split_last() else {
        return vec![ptb.return_from(body.node_id, ctx)];
    };

    if *last_terminated {
        let mut primitives = expression_to_oir(&body.node, body.node_id, ptb, ctx, parent_scope);
        if !matches!(primitives.last(), Some(ControlFlowPrimitive::Return { .. })) {
            primitives.push(ptb.return_from(body.node_id, ctx));
        }
        return primitives;
    }

    let block_scope = ctx.scope_map[&body.node_id];
    let mut primitives = preceding
        .iter()
        .flat_map(|expr| expression_to_oir(&expr.node, expr.node_id, ptb, ctx, block_scope))
        .collect::<Vec<_>>();

    if let Some(return_place) = return_place {
        primitives.extend(return_expression_to_oir(
            last,
            return_place,
            ptb,
            ctx,
            block_scope,
        ));
    } else {
        primitives.extend(expression_to_oir(
            &last.node,
            last.node_id,
            ptb,
            ctx,
            block_scope,
        ));
    }

    primitives.push(ptb.return_from(last.node_id, ctx));
    primitives
}

fn constructor_to_oir(
    arguments: &[LocatedExpression],
    ptb: &mut PlaceTreeBuilder,
    ctx: &mut Context,
    parent_scope: ScopeId,
) -> Vec<ControlFlowPrimitive> {
    let mut facts = vec![];
    for argument in arguments {
        facts.extend(expression_to_oir(
            &argument.node,
            argument.node_id,
            ptb,
            ctx,
            parent_scope,
        ));

        if matches!(
            ctx.types[ctx.type_of[&argument.node_id].0],
            Ty::Pointer{..} | Ty::Vector{..} | Ty::ProductType(_)
        ) {
            let from = expr_to_place(argument, ctx, ptb);
            facts.push(ptb.operation(argument.node_id, Operation::Move { from, to: None }));
        }
    }

    facts
}

fn integer_index(index: &LocatedExpression) -> Option<i128> {
    match &*index.node {
        Expression::Literal(Literal::Int(value)) => Some(*value),
        Expression::Unary { operator, operand }
            if matches!(operator.node, Operator::UnaryMinus) =>
        {
            match &*operand.node {
                Expression::Literal(Literal::Int(value)) => value.checked_neg(),
                _ => None,
            }
        }
        _ => None,
    }
}

// evaluate indices along a place expression without adding another read of the place.
fn indexed_place_to_oir(
    expression: &LocatedExpression,
    ptb: &mut PlaceTreeBuilder,
    ctx: &mut Context,
    parent_scope: ScopeId,
) -> Vec<ControlFlowPrimitive> {
    let Expression::Unary { operator, operand } = &*expression.node else {
        return vec![];
    };

    let mut facts = indexed_place_to_oir(operand, ptb, ctx, parent_scope);
    if let Operator::Subscript(index) = &operator.node {
        facts.extend(index_to_oir(operand, index, ptb, ctx, parent_scope));
    }

    facts
}

fn index_to_oir(
    operand: &LocatedExpression,
    index: &LocatedExpression,
    ptb: &mut PlaceTreeBuilder,
    ctx: &mut Context,
    parent_scope: ScopeId,
) -> Vec<ControlFlowPrimitive> {
    let mut facts = expression_to_oir(&index.node, index.node_id, ptb, ctx, parent_scope);
    if let Ty::Array(_, length) = ctx.types[ctx.type_of[&operand.node_id].0] {
        if let Some(array) = expr_to_place(operand, ctx, ptb) {
            facts.push(ptb.operation(
                index.node_id,
                Operation::BoundsCheck {
                    array,
                    index: index.node_id,
                    length,
                    constant: integer_index(index),
                },
            ));
        }
    }

    facts
}

fn implicit_borrow_to_oir(
    value: &LocatedExpression,
    destination: PlacePath,
    destination_type: TypeId,
    ptb: &mut PlaceTreeBuilder,
    ctx: &mut Context,
    parent_scope: ScopeId,
) -> Option<Vec<ControlFlowPrimitive>> {
    let source_type = ctx.type_of[&value.node_id];
    let (dereference, is_mut) = match (
        &ctx.types[source_type.0],
        &ctx.types[destination_type.0],
    ) {
        (Ty::Pointer { .. }, Ty::Reference { is_mut, .. }) => (true, *is_mut),
        (Ty::Array(..) | Ty::Vector { .. }, Ty::Slice { is_mut, .. }) => (false, *is_mut),
        _ => return None,
    };

    let (mut facts, from) =
        implicit_borrow_source_to_oir(value, dereference, ptb, ctx, parent_scope);
        
    facts.push(ptb.operation(
        value.node_id,
        Operation::Borrow {
            from,
            to: Some(destination),
            is_mut,
        },
    ));

    Some(facts)
}

fn implicit_borrow_source_to_oir(
    value: &LocatedExpression,
    dereference: bool,
    ptb: &mut PlaceTreeBuilder,
    ctx: &mut Context,
    parent_scope: ScopeId,
) -> (Vec<ControlFlowPrimitive>, Option<PlacePath>) {
    let source_type = ctx.type_of[&value.node_id];
    let source_place = expr_to_place(value, ctx, ptb);
    let (facts, source_place) = if source_place.is_none() {
        let temporary = ptb.declare_call_result(source_type, parent_scope, ctx);
        let facts = return_expression_to_oir(
            value, (temporary.clone(), source_type), ptb, ctx, parent_scope,
        );
        (facts, Some(temporary))
    } else {
        let facts = expression_to_oir(&value.node, value.node_id, ptb, ctx, parent_scope);
        (facts, source_place)
    };

    let from = source_place.map(|mut place| {
        if dereference {
            place.projections.push(Projection::Deref);
        }
        place
    });

    (facts, from)
}

fn symbol_read_to_oir(
    source: NodeId,
    ptb: &mut PlaceTreeBuilder,
    ctx: &Context,
) -> Vec<ControlFlowPrimitive> {
    let Some(Binding::Symbol(symbol)) = ctx.name_resolution_data.node_bindings.get(&source) else {
        panic!("expression must resolve to a variable symbol");
    };
    
    vec![ptb.operation(
        source,
        Operation::Read {
            from: Some(PlacePath {
                base: ptb.lookup_symbol(*symbol).expect("variable must eval to place"),
                projections: vec![],
            }),
        },
    )]
}

pub fn expression_to_oir(
    expr: &Expression,
    source: crate::datastructures::ir::legacy::ast::NodeId,
    ptb: &mut PlaceTreeBuilder,
    ctx: &mut Context,
    parent_scope: ScopeId,
) -> Vec<ControlFlowPrimitive> {
    match expr {
        Expression::Literal(l) => vec![],
        Expression::Identifier(_) => symbol_read_to_oir(source, ptb, ctx),
        Expression::Unsafe(e) => expression_to_oir(&e.node, e.node_id, ptb, ctx, parent_scope),
        Expression::List(l) => {
            let mut cfps = vec![];

            for elem in l {
                cfps.extend(expression_to_oir(
                    &elem.node,
                    elem.node_id,
                    ptb,
                    ctx,
                    parent_scope,
                ));
            }

            cfps
        }
        Expression::ListInitializer {
            init_elem,
            n_elements,
        } => expression_to_oir(&init_elem.node, init_elem.node_id, ptb, ctx, parent_scope),
        Expression::Block(exprs, _) => {
            let mut cfps = vec![];
            let block_scope = ctx.scope_map[&source];

            for elem in exprs {
                cfps.extend(expression_to_oir(
                    &elem.node,
                    elem.node_id,
                    ptb,
                    ctx,
                    block_scope,
                ));
            }

            cfps.push(ptb.operation(source, Operation::EndScope { scope: block_scope }));
            cfps
        }
        Expression::Unary { operator, operand } => match &operator.node {
            Operator::Call(args) => {
                call_to_oir(source, operand, args, None, ptb, ctx, parent_scope).0
            }
            Operator::Subscript(subscript) => {
                let mut v = indexed_place_to_oir(operand, ptb, ctx, parent_scope);
                v.extend(index_to_oir(operand, subscript, ptb, ctx, parent_scope));
                
                let from = indexed_place(operand, subscript, ctx, ptb);

                v.push(ptb.operation(source, Operation::Read { from }));
                v
            }
            Operator::New => {
                expression_to_oir(&operand.node, operand.node_id, ptb, ctx, parent_scope)
            }
            Operator::Deref => {
                let from = dereferenced_place(operand, ctx, ptb);
                let mut facts = indexed_place_to_oir(operand, ptb, ctx, parent_scope);
                facts.push(ptb.operation(operand.node_id, Operation::Read { from }));

                facts
            }
            _ => expression_to_oir(&operand.node, operand.node_id, ptb, ctx, parent_scope),
        },
        Expression::Binary { operator, .. }
            if matches!(operator.node, Operator::NamespaceResolution) =>
        {
            symbol_read_to_oir(source, ptb, ctx)
        }
        Expression::Binary {
            left,
            operator,
            right,
        } => {
            let mut v = vec![];
            let is_assignment = matches!(operator.node, Operator::Assignment);

            if !is_assignment {
                v.extend(expression_to_oir(
                    &left.node,
                    left.node_id,
                    ptb,
                    ctx,
                    parent_scope,
                ));
            }

            let type_is_primitive = ctx.type_of[&right.node_id].0 <= FLOAT_TY_ID;
            let type_is_reference =
                matches!(ctx.types[ctx.type_of[&right.node_id].0], Ty::Reference{..});
                
            if is_assignment {
                v.extend(indexed_place_to_oir(left, ptb, ctx, parent_scope));
                let to = expr_to_place(left, ctx, ptb);

                if let Some(destination) = to.clone() {
                    if matches!(
                        ctx.types[ctx.type_of[&right.node_id].0],
                        Ty::Reference { is_mut: true, .. }
                    ) && matches!(
                        ctx.types[ctx.type_of[&left.node_id].0],
                        Ty::Reference { .. }
                    )
                    {
                        v.extend(return_expression_to_oir(
                            right,
                            (destination, ctx.type_of[&left.node_id]),
                            ptb,
                            ctx,
                            parent_scope,
                        ));

                        return v;
                    }

                    if let Some(borrow) = implicit_borrow_to_oir(
                        right,
                        destination,
                        ctx.type_of[&left.node_id],
                        ptb,
                        ctx,
                        parent_scope,
                    ) {
                        v.extend(borrow);
                        return v;
                    }
                }

                if matches!(&*right.node, Expression::Unary { operator, .. }
                    if matches!(operator.node, Operator::New))
                    && matches!(ctx.types[ctx.type_of[&right.node_id].0], Ty::Pointer{..})
                {
                    v.extend(expression_to_oir(
                        &right.node, right.node_id, ptb, ctx, parent_scope,
                    ));

                    v.push(ptb.operation(right.node_id, Operation::Allocate { to }));
                    return v;
                }

                if let Expression::Unary { operator, operand } = &*right.node {
                    if let Operator::Call(args) = &operator.node {
                        v.extend(
                            call_to_oir(
                                right.node_id,
                                operand,
                                args,
                                to.map(|place| (place, ctx.type_of[&left.node_id])),
                                ptb,
                                ctx,
                                parent_scope,
                            ).0,
                        );

                        return v;
                    }
                }

                v.extend(expression_to_oir(
                    &right.node,
                    right.node_id,
                    ptb,
                    ctx,
                    parent_scope,
                ));

                if type_is_primitive {
                    let from = expr_to_place(right, ctx, ptb);
                    if from.is_some() {
                        v.push(ptb.operation(right.node_id, Operation::Read { from }));
                    }

                    if to.is_some() {
                        v.push(ptb.operation(left.node_id, Operation::Write { to }));
                    }
                } else if matches!(
                    &*right.node,
                    Expression::Unary { operator, .. }
                        if matches!(operator.node, Operator::AddressOf | Operator::MutableBorrow | Operator::Subscript(_))
                ) {
                    let from = match &*right.node {
                        Expression::Unary { operator, operand }
                            if matches!(&operator.node, Operator::AddressOf | Operator::MutableBorrow) =>
                        {
                            expr_to_place(operand, ctx, ptb)
                        }
                        _ => expr_to_place(right, ctx, ptb),
                    };

                    v.push(ptb.operation(
                        right.node_id,
                        Operation::Borrow {
                            from,
                            to,
                            is_mut: matches!(
                                ctx.types[ctx.type_of[&right.node_id].0],
                                Ty::Reference { is_mut: true, .. }
                            ),
                        },
                    ));
                } else if type_is_reference {
                    let from = expr_to_place(right, ctx, ptb);
                    v.push(ptb.operation(right.node_id, Operation::Copy { from, to }));
                } else {
                    let from = expr_to_place(right, ctx, ptb);
                    v.push(ptb.operation(right.node_id, Operation::Move { from, to }));
                }
            } else {
                v.extend(expression_to_oir(
                    &right.node,
                    right.node_id,
                    ptb,
                    ctx,
                    parent_scope,
                ));
            }

            v
        }
        Expression::LocalVariable(v) => {
            let mut stmts = vec![];
            let var_place = ptb.declare_variable(v, parent_scope, ctx);
            let symbol = ctx.name_resolution_data.declared_symbol_of[&source];
            ptb.bind_symbol(symbol, var_place.base);

            if let Some(val) = &v.value {
                if matches!(
                    ctx.types[ctx.type_of[&val.node_id].0],
                    Ty::Reference { is_mut: true, .. }
                ) && matches!(
                    ctx.types[ctx.type_of[&v.dtype.node_id].0],
                    Ty::Reference { .. }
                )
                {
                    stmts.extend(return_expression_to_oir(
                        val,
                        (var_place, ctx.type_of[&v.dtype.node_id]),
                        ptb,
                        ctx,
                        parent_scope,
                    ));

                    return stmts;
                }

                if let Some(borrow) = implicit_borrow_to_oir(
                    val,
                    var_place.clone(),
                    ctx.type_of[&v.dtype.node_id],
                    ptb,
                    ctx,
                    parent_scope,
                ) {
                    stmts.extend(borrow);
                    return stmts;
                }

                if matches!(&*val.node, Expression::Unary { operator, .. }
                    if matches!(operator.node, Operator::New))
                    && matches!(ctx.types[ctx.type_of[&val.node_id].0], Ty::Pointer{..})
                {
                    stmts.extend(expression_to_oir(
                        &val.node, val.node_id, ptb, ctx, parent_scope,
                    ));

                    stmts.push(ptb.operation(
                        val.node_id,
                        Operation::Allocate { to: Some(var_place) },
                    ));

                    return stmts;
                }

                if let Expression::Unary { operator, operand } = &*val.node {
                    if let Operator::Call(args) = &operator.node {
                        stmts.extend(
                            call_to_oir(
                                val.node_id,
                                operand,
                                args,
                                Some((var_place, ctx.type_of[&v.dtype.node_id])),
                                ptb,
                                ctx,
                                parent_scope,
                            ).0,
                        );
                        
                        return stmts;
                    }
                }

                let expr_place = match &*val.node {
                    Expression::Unary { operator, operand }
                        if matches!(&operator.node, Operator::AddressOf | Operator::MutableBorrow) =>
                    {
                        expr_to_place(operand, ctx, ptb)
                    }
                    _ => expr_to_place(val, ctx, ptb),
                };

                if matches!(
                    &*val.node,
                    Expression::Unary { operator, .. }
                        if matches!(operator.node, Operator::AddressOf | Operator::MutableBorrow | Operator::Subscript(_))
                ) {
                    if let Expression::Unary { operator, .. } = &*val.node {
                        if matches!(operator.node, Operator::Subscript(_)) {
                            stmts.extend(expression_to_oir(
                                &val.node,
                                val.node_id,
                                ptb,
                                ctx,
                                parent_scope,
                            ));
                        } else {
                            stmts.extend(indexed_place_to_oir(val, ptb, ctx, parent_scope));
                        }
                    }
                    stmts.push(ptb.operation(
                        val.node_id,
                        Operation::Borrow {
                            from: expr_place,
                            to: Some(var_place),
                            is_mut: matches!(
                                ctx.types[ctx.type_of[&val.node_id].0],
                                Ty::Reference { is_mut: true, .. }
                            ),
                        },
                    ));
                } else if matches!(ctx.types[ctx.type_of[&val.node_id].0], Ty::Primitive(_)) {
                    stmts.extend(expression_to_oir(
                        &val.node,
                        val.node_id,
                        ptb,
                        ctx,
                        parent_scope,
                    ));
                    stmts.push(ptb.operation(
                        val.node_id,
                        Operation::Write {
                            to: Some(var_place),
                        },
                    ));
                } else if matches!(ctx.types[ctx.type_of[&val.node_id].0], Ty::Reference{..}) {
                    stmts.push(ptb.operation(
                        val.node_id,
                        Operation::Copy {
                            from: expr_place,
                            to: Some(var_place),
                        },
                    ));
                } else {
                    stmts.push(ptb.operation(
                        val.node_id,
                        Operation::Move {
                            from: expr_place,
                            to: Some(var_place),
                        },
                    ));
                }
            }

            stmts
        }
        Expression::Conditional {
            conditional_branches,
            else_branch,
        } => {
            let mut v = vec![];

            for branch in conditional_branches {
                let mut b = vec![];
                b.extend(expression_to_oir(
                    &branch.node.condition.node,
                    branch.node.condition.node_id,
                    ptb,
                    ctx,
                    parent_scope,
                ));
                b.extend(expression_to_oir(
                    &branch.node.expression.node,
                    branch.node.expression.node_id,
                    ptb,
                    ctx,
                    parent_scope,
                ));
                v.push(ControlFlowPrimitive::Block { facts: b });
            }

            if let Some(eb) = else_branch {
                let block = ControlFlowPrimitive::Block {
                    facts: expression_to_oir(&eb.node, eb.node_id, ptb, ctx, parent_scope),
                };

                v.push(block);
            } else {
                v.push(ControlFlowPrimitive::Block { facts: vec![] });
            }

            vec![ControlFlowPrimitive::Condition { branches: v }]
        }
        Expression::Loop { condition, body } => {
            let mut v = vec![];
            v.extend(expression_to_oir(
                &condition.node,
                condition.node_id,
                ptb,
                ctx,
                parent_scope,
            ));
            v.extend(expression_to_oir(
                &body.node,
                body.node_id,
                ptb,
                ctx,
                parent_scope,
            ));

            vec![ControlFlowPrimitive::Loop {
                body: Box::new(ControlFlowPrimitive::Block { facts: v }),
            }]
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

            primitives.push(ptb.return_from(source, ctx));
            primitives
        }
    }
}

fn return_expression_to_oir(
    value: &LocatedExpression,
    (return_place, destination_type): (PlacePath, TypeId),
    ptb: &mut PlaceTreeBuilder,
    ctx: &mut Context,
    parent_scope: ScopeId,
) -> Vec<ControlFlowPrimitive> {
    match &*value.node {
        Expression::Unsafe(inner) => {
            return_expression_to_oir(
                inner, (return_place, destination_type), ptb, ctx, parent_scope,
            )
        }
        Expression::Block(expressions, last_terminated) if !last_terminated => {
            let Some((last, preceding)) = expressions.split_last() else {
                return vec![];
            };

            let block_scope = ctx.scope_map[&value.node_id];
            let mut primitives = preceding
                .iter()
                .flat_map(|expr| {
                    expression_to_oir(&expr.node, expr.node_id, ptb, ctx, block_scope)
                })
                .collect::<Vec<_>>();

            primitives.extend(return_expression_to_oir(
                last,
                (return_place, destination_type),
                ptb,
                ctx,
                block_scope,
            ));

            primitives.push(ptb.operation(
                value.node_id,
                Operation::EndScope { scope: block_scope },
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
                        branch.node.condition.node_id,
                        ptb,
                        ctx,
                        parent_scope,
                    );

                    facts.extend(return_expression_to_oir(
                        &branch.node.expression,
                        (return_place.clone(), destination_type),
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
                        (return_place, destination_type),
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
        Expression::Unary { operator, .. }
            if matches!(operator.node, Operator::New)
                && matches!(ctx.types[ctx.type_of[&value.node_id].0], Ty::Pointer { .. }) =>
        {
            let mut facts = expression_to_oir(&value.node, value.node_id, ptb, ctx, parent_scope);
            facts.push(ptb.operation(
                value.node_id,
                Operation::Allocate {
                    to: Some(return_place),
                },
            ));

            facts
        }
        Expression::Unary { operator, operand } if matches!(operator.node, Operator::AddressOf | Operator::MutableBorrow) => {
            let mut facts = indexed_place_to_oir(operand, ptb, ctx, parent_scope);
            facts.push(ptb.operation(
                value.node_id,
                Operation::Borrow {
                    from: expr_to_place(operand, ctx, ptb),
                    to: Some(return_place),
                    is_mut: matches!(
                        ctx.types[destination_type.0],
                        Ty::Reference { is_mut: true, .. }
                    ),
                },
            ));

            facts
        }
        Expression::Unary { operator, operand } => {
            if let Operator::Call(arguments) = &operator.node {
                call_to_oir(
                    value.node_id,
                    operand,
                    arguments,
                    Some((return_place, destination_type)),
                    ptb,
                    ctx,
                    parent_scope,
                )
                .0
            } else {
                return_value_to_oir(
                    value, (return_place, destination_type), ptb, ctx, parent_scope,
                )
            }
        }
        _ => return_value_to_oir(value, (return_place, destination_type), ptb, ctx, parent_scope),
    }
}

fn return_value_to_oir(
    value: &LocatedExpression,
    (return_place, destination_type): (PlacePath, TypeId),
    ptb: &mut PlaceTreeBuilder,
    ctx: &mut Context,
    parent_scope: ScopeId,
) -> Vec<ControlFlowPrimitive> {
    if matches!(&*value.node, Expression::Unary { operator, .. } if matches!(operator.node, Operator::Subscript(_)))
    {
        let mut primitives = expression_to_oir(&value.node, value.node_id, ptb, ctx, parent_scope);
        primitives.push(ptb.operation(
            value.node_id,
            Operation::Borrow {
                from: expr_to_place(value, ctx, ptb),
                to: Some(return_place),
                is_mut: matches!(
                    ctx.types[destination_type.0],
                    Ty::Reference { is_mut: true, .. }
                ),
            },
        ));

        return primitives;
    }
    if matches!(ctx.types[ctx.type_of[&value.node_id].0], Ty::Primitive(_)) {
        let mut primitives = expression_to_oir(&value.node, value.node_id, ptb, ctx, parent_scope);
        primitives.push(ptb.operation(
            value.node_id,
            Operation::Write {
                to: Some(return_place),
            },
        ));
        primitives
    } else if matches!(ctx.types[ctx.type_of[&value.node_id].0], Ty::Reference{..}) {
        let mut primitives = indexed_place_to_oir(value, ptb, ctx, parent_scope);
        let from = expr_to_place(value, ctx, ptb);
        let operation = if matches!(
            ctx.types[ctx.type_of[&value.node_id].0],
            Ty::Reference { is_mut: true, .. }
        ) && from.as_ref() != Some(&return_place)
        {
            Operation::Borrow {
                from: from.map(|mut path| {
                    path.projections.push(Projection::Deref);
                    path
                }),
                to: Some(return_place),
                is_mut: matches!(
                    ctx.types[destination_type.0],
                    Ty::Reference { is_mut: true, .. }
                ),
            }
        } else {
            Operation::Copy {
                from,
                to: Some(return_place),
            }
        };

        primitives.push(ptb.operation(value.node_id, operation));
        primitives
    } else {
        vec![ptb.operation(
            value.node_id,
            Operation::Move {
                from: expr_to_place(value, ctx, ptb),
                to: Some(return_place),
            },
        )]
    }
}

fn borrowed_reference_place(
    value: &LocatedExpression,
    ptb: &PlaceTreeBuilder,
    ctx: &mut Context,
) -> Option<PlacePath> {
    match &*value.node {
        Expression::Unsafe(inner) => borrowed_reference_place(inner, ptb, ctx),
        Expression::Block(expressions, false) => {
            borrowed_reference_place(expressions.last()?, ptb, ctx)
        }
        Expression::Unary { operator, operand }
            if matches!(operator.node, Operator::AddressOf | Operator::MutableBorrow) =>
        {
            expr_to_place(operand, ctx, ptb)
        }
        Expression::Unary { operator, .. } if matches!(operator.node, Operator::Subscript(_)) => {
            expr_to_place(value, ctx, ptb)
        }
        _ => None,
    }
}

fn call_to_oir(
    call: NodeId,
    callee: &LocatedExpression,
    args: &[LocatedExpression],
    destination: Option<(PlacePath, TypeId)>,
    ptb: &mut PlaceTreeBuilder,
    ctx: &mut Context,
    parent_scope: ScopeId,
) -> (Vec<ControlFlowPrimitive>, Option<PlacePath>) {
    let is_initializer = ctx.is_initializer(callee);
    let mut primitives = vec![];
    let mut arguments = Vec::with_capacity(args.len());
    let mut reference_temporary_scope = None;
    let call_source = callee.node_id;
    let callee = callee_reference(callee, ctx);
    let SymbolKindState::Declared(SymbolKind::Function(signature)) =
        &ctx.symbols[callee.symbol.0].symbol_kind
    else {
        panic!("call target must have a function signature");
    };

    let return_type = signature.return_type;
    let parameter_types = signature.parameters.clone();
    if is_initializer {
        primitives.extend(constructor_to_oir(args, ptb, ctx, parent_scope));
    } else {
        for (arg, parameter_type) in args.iter().zip(parameter_types) {
            let reborrow_reference = matches!(
                ctx.types[ctx.type_of[&arg.node_id].0],
                Ty::Reference { is_mut: true, .. }
            ) && !matches!(
                &*arg.node, Expression::Unary { operator, .. }
                    if matches!(operator.node, Operator::AddressOf | Operator::MutableBorrow | Operator::Subscript(_))
            );

            let borrow = if matches!(
                (
                    &ctx.types[ctx.type_of[&arg.node_id].0],
                    &ctx.types[parameter_type.0],
                ),
                (Ty::Pointer { .. }, Ty::Reference { .. })
            ) || reborrow_reference {
                let borrowed_place = if reborrow_reference {
                    borrowed_reference_place(arg, ptb, ctx)
                } else {
                    None
                };

                let temporary_reference = reborrow_reference
                    && borrowed_place.is_none()
                    && expr_to_place(arg, ctx, ptb).is_none();

                let scope = if temporary_reference {
                    *reference_temporary_scope.get_or_insert_with(|| {
                        ctx.alloc_scope(
                            ctx.scopes[parent_scope.0].owning_module,
                            Some(parent_scope),
                            ScopeKind::Block,
                        )
                    })
                } else {
                    parent_scope
                };
                
                let (facts, from) = if let Some(place) = borrowed_place {
                    (
                        expression_to_oir(&arg.node, arg.node_id, ptb, ctx, scope),
                        Some(place),
                    )
                } else if temporary_reference
                    && matches!(
                        ctx.types[parameter_type.0],
                        Ty::Reference { is_mut: false, .. }
                    )
                {
                    let temporary = ptb.declare_call_result(parameter_type, scope, ctx);
                    let facts = return_expression_to_oir(
                        arg, (temporary.clone(), parameter_type), ptb, ctx, scope,
                    );

                    let mut pointee = temporary;
                    pointee.projections.push(Projection::Deref);

                    (facts, Some(pointee))
                } else {
                    implicit_borrow_source_to_oir(arg, true, ptb, ctx, scope)
                };
                
                primitives.extend(facts);
                
                let is_mut = matches!(
                    ctx.types[parameter_type.0],
                    Ty::Reference { is_mut: true, .. }
                );

                Some((from, is_mut))
            } else {
                match &*arg.node {
                    Expression::Unary { operator, .. }
                        if matches!(operator.node, Operator::Subscript(_)) =>
                    {
                        primitives.extend(indexed_place_to_oir(arg, ptb, ctx, parent_scope));
                        let is_mut = matches!(
                            ctx.types[parameter_type.0],
                            Ty::Reference { is_mut: true, .. }
                        );

                        Some((expr_to_place(arg, ctx, ptb), is_mut))
                    }
                    Expression::Unary { operator, operand }
                        if matches!(operator.node, Operator::AddressOf | Operator::MutableBorrow) =>
                    {
                        primitives.extend(indexed_place_to_oir(operand, ptb, ctx, parent_scope));
                        Some((
                            expr_to_place(operand, ctx, ptb),
                            matches!(
                                ctx.types[parameter_type.0],
                                Ty::Reference { is_mut: true, .. }
                            ),
                        ))
                    }
                    _ => None,
                }
            };

            if let Some((from, is_mut)) = borrow {
                let from = from.expect("borrow argument must originate from a place");
                let destination = ptb.declare_call_argument(
                    parameter_type,
                    parent_scope,
                    arg.node_id,
                    call,
                    ctx,
                );

                arguments.push(CallArgument::Borrow {
                    from,
                    is_mut,
                    operation: ptb.next_operation_id(),
                    destination,
                });

                continue;
            }

            let from = match &*arg.node {
                Expression::Unary { operator, operand } => {
                    if let Operator::Call(args) = &operator.node {
                        let (nested_call, nested_result) =
                            call_to_oir(arg.node_id, operand, args, None, ptb, ctx, parent_scope);

                        primitives.extend(nested_call);
                        nested_result
                    } else {
                        let from = expr_to_place(arg, ctx, ptb);
                        if from.is_some() {
                            primitives.extend(indexed_place_to_oir(arg, ptb, ctx, parent_scope));
                        }

                        if from.is_none() {
                            primitives.extend(expression_to_oir(
                                &arg.node,
                                arg.node_id,
                                ptb,
                                ctx,
                                parent_scope,
                            ));
                        }

                        from
                    }
                }
                _ => {
                    let from = expr_to_place(arg, ctx, ptb);
                    if from.is_none() {
                        primitives.extend(expression_to_oir(
                            &arg.node,
                            arg.node_id,
                            ptb,
                            ctx,
                            parent_scope,
                        ));
                    }
                    
                    from
                }
            };

            // owning-pointer parameters promise initialized pointees on entry
            // check that promise before transferring ownership to the callee
            if let Some(mut pointee) = from.clone() {
                let mut ty = &ctx.types[ctx.type_of[&arg.node_id].0];
                while let Ty::Pointer{ base: target, is_mut: _ } = ty {
                    pointee.projections.push(Projection::Deref);
                    primitives.push(ptb.operation(
                        arg.node_id,
                        Operation::Read { from: Some(pointee.clone()) },
                    ));

                    ty = target;
                }
            }

            let argument = match &ctx.types[ctx.type_of[&arg.node_id].0] {
                Ty::Primitive(_) | Ty::Reference{..} | Ty::RawPointer{..} | Ty::Slice{..} => {
                    CallArgument::Copy(from)
                }
                _ => CallArgument::Move(from),
            };

            arguments.push(argument);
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

    if is_initializer {
        primitives.push(ptb.operation(
            call_source,
            Operation::Write { to: result_place.clone() },
        ));
    } else {
        primitives.push(ControlFlowPrimitive::Call {
            id: ptb.next_operation_id(),
            source: call_source,
            argument_sources: args.iter().map(|argument| argument.node_id).collect(),
            callee,
            arguments,
            result,
            runtime_checks: Vec::new(),
        });
    }

    if let Some(scope) = reference_temporary_scope {
        primitives.push(ptb.operation(call_source, Operation::EndScope { scope }));
    }

    if let (Some(from), Some((to, destination_type))) = (result_place.clone(), destination) {
        if matches!(ctx.types[return_type.0], Ty::Primitive(_)) {
            primitives.push(ptb.operation(call_source, Operation::Read { from: Some(from) }));
            primitives.push(ptb.operation(call_source, Operation::Write { to: Some(to) }));
        } else if matches!(
            (&ctx.types[return_type.0], &ctx.types[destination_type.0]),
            (
                Ty::Reference { is_mut: true, .. },
                Ty::Reference { is_mut: false, .. },
            )
        ) {
            let mut pointee = from.clone();
            pointee.projections.push(Projection::Deref);
            primitives.push(ptb.operation(
                call_source,
                Operation::Borrow {
                    from: Some(pointee),
                    to: Some(to),
                    is_mut: false,
                },
            ));

            primitives.push(ptb.operation(
                call_source,
                Operation::Drop { from: Some(from) },
            ));
        } else if matches!(
            ctx.types[return_type.0],
            Ty::Reference { is_mut: true, .. }
        ) {
            primitives.push(ptb.operation(
                call_source,
                Operation::Move {
                    from: Some(from),
                    to: Some(to),
                },
            ));
        } else if matches!(ctx.types[return_type.0], Ty::Reference{..}) {
            primitives.push(ptb.operation(
                call_source,
                Operation::Copy {
                    from: Some(from),
                    to: Some(to),
                },
            ));
        } else {
            primitives.push(ptb.operation(
                call_source,
                Operation::Move {
                    from: Some(from),
                    to: Some(to),
                },
            ));
        }
    }

    (primitives, result_place)
}

fn callee_reference(callee: &LocatedExpression, ctx: &Context) -> FunctionReference {
    if let Some(Binding::Symbol(symbol_id)) =
        ctx.name_resolution_data.node_bindings.get(&callee.node_id)
    {
        let symbol_id = ctx.constructor_symbols.get(symbol_id).unwrap_or(symbol_id);
        return FunctionReference {
            symbol: *symbol_id,
            name: ctx.symbols[symbol_id.0].name.clone(),
        };
    }

    panic!("call target must resolve to a function symbol")
}
