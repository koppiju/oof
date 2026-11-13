use ariadne::Fmt;

use crate::datastructures::context::{
    Binding, Context, FunctionSignature, ModuleId, ModuleState, ScopeId, ScopeKind, SymbolId, SymbolKind, SymbolKindState, Ty, TypeId,
};
use crate::datastructures::ir::legacy::ast::*;
use crate::passes::legacy::parser::type_expr_to_type::expr_to_type;
use crate::passes::legacy::resolver::type_resolver::syntactic_type_to_semantic_type;
use crate::passes::legacy::resolver::{self, VOID_TY_ID};
use crate::utils::diagnostics::{Diagnostic, DiagnosticKind, ErrorKind, TypeError};
use crate::datastructures::context;
use ariadne::Color;
use core::panic;
use std::iter;
mod autoderef;
pub mod initialization;
mod type_conversions;
mod unsafe_context;

pub fn check(ctx: &mut Context) {
    for module_index in 0..ctx.modules.len() {
        let root_scope = ctx.modules[module_index].root_scope;

        match &ctx.modules[module_index].state {
            ModuleState::Parsed(_) => (),
            ModuleState::InResolution => panic!("Invalid module state"),
            ModuleState::AstAndOir(_, _) => panic!("Invalid module state"),
            ModuleState::Erroneous => continue,
        }

        if let ModuleState::Parsed(mut module_ast) = ctx.modules[module_index].state.clone() {
            for item in &module_ast.items {
                check_item(ctx, item, ModuleId(module_index));
            }
            
            // desugar autoderefs
            autoderef::apply(&mut module_ast, &mut ctx.autoderef_operands);
            ctx.modules[module_index].state = ModuleState::Parsed(module_ast);
        }
    }
}

/**
 * TODO:
 *  - type constructors
 *  - function return types
 *  - discard
 *  - assignments: can only assign to lvalue
 *  - const expr eval ?
 */

// --------------------------------------------------------
// ITEMS
// --------------------------------------------------------

fn check_item(ctx: &mut Context, item: &Located<Item>, module_id: ModuleId) {
    match &item.node {
        Item::Use {
            is_pub,
            module_path,
            symbol_path,
            alias,
        } => (), // already checked during the resolver pass
        Item::ProductType {
            kind,
            is_pub,
            name,
            fields,
        } => check_product_type(ctx, module_id, kind, is_pub, name, fields, &item.location),
        Item::GlobalVariable(v) => check_global_variable(ctx, module_id, v),
        Item::GlobalFunction(f) => check_global_function(ctx, module_id, f),
        Item::Extern(e) => check_extern(ctx, e),
    }
}

fn check_product_type(
    ctx: &mut Context,
    module_id: ModuleId,
    kind: &ProductTypeKind,
    is_pub: &Located<bool>,
    name: &Located<String>,
    node_fields: &Vec<Located<VariableDefinition>>,
    item_location: &Location,
) {
    // checked during resolver pass:
    // - the type of each field must be a valid type (i.e. it must be resolvable to a semantic type)
    // - the structs identifier must not already be in use by any other item within the same module

    // find declaration
    let root_scope = ctx.modules[module_id.0].root_scope;
    let Option::Some(sym_id) = ctx.lookup_symbol_visible_from_scope(root_scope, &name.node) else {
        panic!("every product type must be declared during the resolver pass");
    };

    let SymbolKindState::Declared(SymbolKind::ProductType { kind, fields }) =
        ctx.symbols[sym_id.0].symbol_kind.clone()
    else {
        panic!("product type must be declared during resolver pass");
    };

    // the type of a struct field must never be void
    let void_ty_id = ctx.get_or_alloc_type(Ty::Primitive(PrimitiveDatatype::Void));
    for field_i in 0..fields.len() {
        if fields[field_i].dtype == void_ty_id {
            let mod_path = ctx.modules[module_id.0].source_path.clone();
            ctx.modules[module_id.0].diagnostics.push(Diagnostic {
                msg: String::from("a fields type must never be void"),
                loc: node_fields[field_i].node.dtype.location,
                mod_path: mod_path,
                kind: DiagnosticKind::Error(ErrorKind::TypeError(TypeError::VariableTypeIsVoid)),
            });

            return;
        }
    }
}

fn check_global_variable(ctx: &mut Context, module_id: ModuleId, v: &Located<VariableDefinition>) {
    let root_scope = ctx.modules[module_id.0].root_scope;
    let Option::Some(sym_id) = ctx.lookup_symbol_visible_from_scope(root_scope, &v.node.name.node)
    else {
        panic!("global variable must have already been declared during the resolver pass");
    };

    // NOTE: a global variable can not be mutable - this is already enforced by the parser
    //       so we can ignore 'is_mut' here.
    let SymbolKindState::Declared(SymbolKind::Variable { ty, is_mut: _ }) =
        ctx.symbols[sym_id.0].symbol_kind.clone()
    else {
        panic!("global variable must have already been declared during the resolver pass");
    };

    // the type of a global variable must never be void
    let void_ty_id = ctx.get_or_alloc_type(Ty::Primitive(PrimitiveDatatype::Void));
    if ty == void_ty_id {
        let mod_path = ctx.modules[module_id.0].source_path.clone();
        ctx.modules[module_id.0].diagnostics.push(Diagnostic {
            msg: String::from("a variables type must never be void"),
            loc: v.node.dtype.location,
            mod_path: mod_path,
            kind: DiagnosticKind::Error(ErrorKind::TypeError(TypeError::VariableTypeIsVoid)),
        });
    }

    if let Some(val) = &v.node.value {
        type_of(ctx, val, root_scope);
        unsafe_context::check(ctx, val, module_id, false);
        initialization::check(ctx, val, module_id);
    }

    // global variables can only be initialized with constant expressions
    // TODO: requires const-expr checks

    // typecheck
}

fn check_global_function(ctx: &mut Context, module_id: ModuleId, f: &Located<FunctionDefinition>) {
    let root_scope = ctx.modules[module_id.0].root_scope;
    let symbol_id = ctx
        .lookup_symbol_in_scope(root_scope, &f.node.name.node)
        .unwrap();

    let SymbolKindState::Declared(SymbolKind::Function(signature)) =
        &ctx.symbols[symbol_id.0].symbol_kind
    else {
        panic!("function signature must be declared during the resolver pass");
    };
    let signature = signature.clone();

    // function parameters must not be of type void
    for param_i in 0..signature.parameters.len() {
        if signature.parameters[param_i].0 == resolver::VOID_TY_ID {
            let mod_path = ctx.modules[module_id.0].source_path.clone();
            ctx.modules[module_id.0].diagnostics.push(Diagnostic {
                msg: String::from("function parameters must not be of type void"),
                loc: f.node.parameters[param_i].node.dtype.location,
                mod_path: mod_path,
                kind: DiagnosticKind::Error(ErrorKind::TypeError(TypeError::VariableTypeIsVoid)),
            });
        }
    }

    // evaluate body
    let _body_eval: TypeId = if f.node.body.is_some() {
        let body = f.node.body.as_ref().unwrap();
        let ty = type_of(ctx, body, ScopeId(0));
        unsafe_context::check(ctx, body, module_id, false);
        initialization::check(ctx, body, module_id);
        ty
    } else {
        TypeId(resolver::VOID_TY_ID)
    };

    // functions with a non-void return type must return a value on every path
    if let Some(body) = &f.node.body {
        if signature.return_type != TypeId(resolver::VOID_TY_ID) && !always_returns(body) {
            let mod_path = ctx.modules[module_id.0].source_path.clone();
            ctx.modules[module_id.0].diagnostics.push(Diagnostic {
                msg: String::from("function with a non-void return type does not return a value on every path"),
                loc: f.node.return_type.location,
                mod_path: mod_path,
                kind: DiagnosticKind::Error(ErrorKind::TypeError(TypeError::MissingReturn)),
            });
        }
    }
}

/// Conservative check whether evaluating `expr` always ends in a `return` (or never terminates).
fn always_returns(expr: &LocatedExpression) -> bool {
    match &*expr.node {
        Expression::Return(_) => true,
        // a non-terminated block yields its last expression as value (implicit return)
        Expression::Block(exprs, last_terminated) => {
            exprs.iter().any(always_returns) || (!last_terminated && !exprs.is_empty())
        }
        Expression::Unsafe(e) => always_returns(e),
        Expression::Conditional {
            conditional_branches,
            else_branch: Some(else_branch),
        } => {
            conditional_branches
                .iter()
                .all(|b| always_returns(&b.node.expression))
                && always_returns(else_branch)
        }
        // there is no 'break' -> a loop with a constant 'true' condition never terminates
        Expression::Loop { condition, .. } => {
            matches!(&*condition.node, Expression::Literal(Literal::Bool(true)))
        }
        _ => false,
    }
}

fn check_extern(ctx: &mut Context, e: &Vec<Located<FunctionDefinition>>) {}

// --------------------------------------------------------
// EXPRESSSIONS
// --------------------------------------------------------

fn type_of_binding(ctx: &mut Context, binding: &Binding) -> TypeId {
    match binding {
        Binding::Symbol(sym_id) => {
            let SymbolKindState::Declared(declaration) = &ctx.symbols[sym_id.0].symbol_kind.clone()
            else {
                panic!("must already been declared during resolver pass");
            };

            match declaration {
                SymbolKind::Variable { ty, is_mut: _ } => *ty,
                SymbolKind::Function(f) => ctx.get_or_alloc_type(Ty::Function(f.clone())),
                SymbolKind::Alias(sub_binding) => type_of_binding(ctx, sub_binding),
                SymbolKind::ProductType { fields, .. } => {
                    let parameters = fields.iter().map(|field| field.dtype).collect();
                    let return_type = ctx.get_or_alloc_type(Ty::ProductType(*sym_id));
                    let signature = FunctionSignature::new(parameters, return_type, false);
                    let function_type = ctx.get_or_alloc_type(Ty::Function(signature.clone()));
                    let product = &ctx.symbols[sym_id.0];
                    let constructor_name = format!("__init__{}", sym_id.0);

                    if !ctx.constructor_symbols.contains_key(sym_id) {
                        let symbol = context::SymbolData {
                            name: constructor_name,
                            owning_module: product.owning_module,
                            owning_scope: product.owning_scope,
                            origin: context::SymbolOrigin::Synthesized,
                            is_pub: product.is_pub,
                            symbol_kind: SymbolKindState::Declared(SymbolKind::Function(signature)),
                            location: product.location,
                        };
                        let constructor = ctx.declare_symbol(symbol)
                            .expect("constructor symbol must not already exist");
                        ctx.constructor_symbols.insert(*sym_id, constructor);
                    }

                    function_type
                }
            }
        }
        Binding::Module(mod_id) => {
            panic!(
                "binding '{:?}' resolves to module {:?} - not handled yet!",
                binding, ctx.modules[mod_id.0]
            );
        }
    }
}

pub fn type_of(ctx: &mut Context, expr: &LocatedExpression, parent_scope: ScopeId) -> TypeId {
    if ctx.type_of.contains_key(&expr.node_id) {
        return ctx.type_of[&expr.node_id];
    }

    let ty_id = match &*expr.node {
        Expression::Literal(l) => type_of_literal(ctx, expr, parent_scope, l),
        Expression::Identifier(i) => {
            let binding = ctx.name_resolution_data.node_bindings[&expr.node_id].clone();
            type_of_binding(ctx, &binding)
        }
        Expression::Unsafe(uexpr) => type_of(ctx, uexpr, parent_scope),
        Expression::List(l) => type_of_list(ctx, expr, parent_scope, l),
        Expression::ListInitializer {
            init_elem,
            n_elements,
        } => type_of_list_initializer(ctx, init_elem, *n_elements, parent_scope),
        Expression::Block(exprs, last_terminated) => {
            type_of_block(ctx, expr, parent_scope, exprs, *last_terminated)
        }
        Expression::Unary { operator, operand } => {
            type_of_unary(ctx, expr, parent_scope, operator, operand)
        }
        Expression::Binary {
            left,
            operator,
            right,
        } => type_of_binary(ctx, expr, parent_scope, operator, left, right),
        Expression::LocalVariable(v) => type_of_local_variable(ctx, expr, parent_scope, v),
        Expression::Conditional {
            conditional_branches,
            else_branch,
        } => type_of_conditional(ctx, expr, parent_scope, conditional_branches, else_branch),
        Expression::Loop { condition, body } => {
            type_of_loop(ctx, expr, parent_scope, condition, body)
        }
        Expression::Return(r) => type_of_return(ctx, expr, parent_scope, r),
    };

    ctx.type_of.insert(expr.node_id, ty_id);
    ty_id
}

fn type_of_literal(
    ctx: &mut Context,
    _expr: &LocatedExpression,
    _parent_scope: ScopeId,
    l: &Literal,
) -> TypeId {
    match l {
        Literal::Bool(_) => ctx.get_or_alloc_type(Ty::Primitive(PrimitiveDatatype::Bool)),
        Literal::Char(_) => ctx.get_or_alloc_type(Ty::Primitive(PrimitiveDatatype::Char)),
        Literal::Int(_) => ctx.get_or_alloc_type(Ty::Primitive(PrimitiveDatatype::Int)),
        Literal::Float(_) => ctx.get_or_alloc_type(Ty::Primitive(PrimitiveDatatype::Float)),
        Literal::String(s) => {
            let ty = Ty::Array(Box::new(Ty::Primitive(PrimitiveDatatype::Char)), s.len());
            ctx.get_or_alloc_type(ty)
        }
    }
}

fn type_of_identifier(
    ctx: &mut Context,
    expr: &LocatedExpression,
    parent_scope: ScopeId,
    sym_id: SymbolId,
) -> TypeId {
    match ctx.symbols[sym_id.0].symbol_kind.clone() {
        SymbolKindState::Declared(s) => match s {
            SymbolKind::Variable { ty, is_mut } => ty,
            SymbolKind::Function(sig) => ctx.get_or_alloc_type(Ty::Function(sig.clone())),
            SymbolKind::ProductType { kind, fields } => ctx.get_or_alloc_type(Ty::Error),
            SymbolKind::Alias(binding) => match binding {
                Binding::Symbol(alias_sym_id) => {
                    type_of_identifier(ctx, expr, parent_scope, alias_sym_id)
                }
                _ => ctx.get_or_alloc_type(Ty::Error),
            },
        },
        _ => ctx.get_or_alloc_type(Ty::Error),
    }
}

fn type_of_list(
    ctx: &mut Context,
    expr: &LocatedExpression,
    parent_scope: ScopeId,
    l: &Vec<LocatedExpression>,
) -> TypeId {
    if l.len() == 0 {
        return ctx.get_or_alloc_type(Ty::EmptySet);
    }

    let mut base_type_id: TypeId = type_of(ctx, &l[0], parent_scope);
    for elem in 1..l.len() {
        let elem_ty_id = type_of(ctx, &l[elem], parent_scope);
        if elem_ty_id != base_type_id {
            if !type_conversions::is_implicitly_convertable(ctx, elem_ty_id, base_type_id) {
                if type_conversions::is_implicitly_convertable(ctx, base_type_id, elem_ty_id) {
                    base_type_id = elem_ty_id;
                } else {
                    let module_id: ModuleId = ctx.scopes[parent_scope.0].owning_module;
                    let mod_path = ctx.modules[module_id.0].source_path.clone();
                    ctx.modules[module_id.0].diagnostics.push(Diagnostic {
                        msg: String::from("wrong element type"),
                        loc: l[elem].location.clone(),
                        mod_path: mod_path,
                        kind: DiagnosticKind::Error(ErrorKind::TypeError(
                            TypeError::InvalidListElement,
                        )),
                    });
                }
            }
        }
    }

    let base_type = ctx.types[base_type_id.0].clone();
    let ty = Ty::Array(Box::new(base_type), l.len());
    ctx.get_or_alloc_type(ty)
}

fn type_of_list_initializer(
    ctx: &mut Context,
    init_elem: &LocatedExpression,
    n_elems: usize,
    parent_scope: ScopeId,
) -> TypeId {
    let base_type_id = type_of(ctx, init_elem, parent_scope);
    let base_type = ctx.types[base_type_id.0].clone();
    let ty = Ty::Array(Box::new(base_type), n_elems);
    ctx.get_or_alloc_type(ty)
}

fn type_of_block(
    ctx: &mut Context,
    expr: &LocatedExpression,
    parent_scope: ScopeId,
    exprs: &Vec<LocatedExpression>,
    last_terminated: bool,
) -> TypeId {
    if exprs.len() == 0 {
        return TypeId(resolver::VOID_TY_ID);
    }

    let block_scope_id = ctx.scope_map[&expr.node_id];
    let mut last_eval = type_of(ctx, &exprs[0], block_scope_id);
    for expr_i in 1..exprs.len() {
        last_eval = type_of(ctx, &exprs[expr_i], block_scope_id);
        if let Expression::Return(r) = *exprs[expr_i].node.clone() {
            break;
        }
    }

    if !last_terminated {
        last_eval
    } else {
        TypeId(resolver::VOID_TY_ID)
    }
}

fn type_of_unary(
    ctx: &mut Context,
    expr: &LocatedExpression,
    parent_scope: ScopeId,
    operator: &LocatedOperator,
    operand: &LocatedExpression,
) -> TypeId {
    let operand_ty = type_of(ctx, operand, parent_scope);
    let err_ty = ctx.get_or_alloc_type(Ty::Error);

    if operand_ty == err_ty {
        return err_ty;
    }

    let resolved_operand = if matches!(
        operator.node,
        Operator::MemberAccess(_) | Operator::Subscript(_)
    ) {
        Some(autoderef::resolve_operand(ctx, expr, operand, operand_ty))
    } else {
        None
    };

    let (operand, operand_ty) = resolved_operand
        .as_ref()
        .map_or((operand, operand_ty), |(operand, ty)| (operand, *ty));

    let mut note: String = String::new();
    let ty: TypeId = match &operator.node {
        Operator::Call(arguments) => {
            let binding = ctx.name_resolution_data.node_bindings[&operand.node_id].clone();
            let fn_ty_id = type_of_binding(ctx, &binding);
            let fn_ty = ctx.types[fn_ty_id.0].clone();
            let fn_ty_s = fn_ty.fmt(ctx);

            let mod_path = ctx.modules[ctx.scopes[parent_scope.0].owning_module.0]
                .source_path
                .clone();

            let Ty::Function(fn_sig) = fn_ty else {
                ctx.modules[ctx.scopes[parent_scope.0].owning_module.0]
                    .diagnostics
                    .push(Diagnostic {
                        msg: String::from("invoking a non callable"),
                        loc: operand.location.clone(),
                        mod_path: mod_path,
                        kind: DiagnosticKind::Error(ErrorKind::TypeError(
                            TypeError::InvalidFunctionInvocationInvokingANonCallable(
                                fn_ty_s,
                                operand.location.clone(),
                            ),
                        )),
                    });

                return ctx.get_or_alloc_type(Ty::Error);
            };

            if fn_sig.parameters.len() != arguments.len() {
                let mut param_list = String::from("(");
                if fn_sig.parameters.len() > 0 {
                    for param_i in 0..fn_sig.parameters.len() - 1 {
                        let s = ctx.types[fn_sig.parameters[param_i].0].fmt(ctx);
                        param_list = format!("{} {},", param_list, s);
                    }

                    let s = ctx.types[fn_sig.parameters[fn_sig.parameters.len() - 1].0].fmt(ctx);
                    param_list = format!("{} {} )", param_list, s);
                } else {
                    param_list = format!("{})", param_list);
                }

                ctx.modules[ctx.scopes[parent_scope.0].owning_module.0]
                    .diagnostics
                    .push(Diagnostic {
                        msg: String::from("wrong amount of arguments"),
                        loc: operator.location.clone(),
                        mod_path: mod_path,
                        kind: DiagnosticKind::Error(ErrorKind::TypeError(
                            TypeError::InvalidFunctionInvocationWrongAmountOfArguments(
                                param_list,
                                operator.location.clone(),
                            ),
                        )),
                    });

                return fn_sig.return_type;
            }

            let mut wrong_argument_types: Vec<(Location, String, String)> = Vec::new();
            let is_initializer = ctx.is_initializer(operand);
            for arg_i in 0..arguments.len() {
                let arg_ty = type_of(ctx, &arguments[arg_i], parent_scope);
                if arg_ty != fn_sig.parameters[arg_i]
                    && !type_conversions::can_weaken_pointer_mutability(
                        ctx,
                        arg_ty,
                        fn_sig.parameters[arg_i],
                    )
                    // constructors need borrow provenance in the stored reference field.
                    && (is_initializer
                        || (!type_conversions::can_borrow_pointer_as_reference(
                            ctx, arg_ty, fn_sig.parameters[arg_i],
                        ) && !type_conversions::can_weaken_reference_mutability(
                            ctx, arg_ty, fn_sig.parameters[arg_i],
                        )))
                {
                    wrong_argument_types.push((
                        arguments[arg_i].location.clone(),
                        ctx.types[arg_ty.0].fmt(ctx),
                        ctx.types[fn_sig.parameters[arg_i].0].fmt(ctx),
                    ))
                }
            }

            if wrong_argument_types.len() > 0 {
                ctx.modules[ctx.scopes[parent_scope.0].owning_module.0]
                    .diagnostics
                    .push(Diagnostic {
                        msg: String::from("wrong argument types"),
                        loc: operator.location.clone(),
                        mod_path: mod_path,
                        kind: DiagnosticKind::Error(ErrorKind::TypeError(
                            TypeError::InvalidFunctionInvocationWrongArgumentTypes(
                                wrong_argument_types,
                            ),
                        )),
                    });
            }

            fn_sig.return_type
        }
        Operator::Subscript(subscript) => {
            let mod_path = ctx.modules[ctx.scopes[parent_scope.0].owning_module.0]
                .source_path
                .clone();

            let subscript_ty = type_of(ctx, subscript, parent_scope);
            let subscript_ty_s = ctx.types[subscript_ty.0].fmt(ctx);

            if subscript_ty.0 != resolver::INT_TY_ID {
                ctx.modules[ctx.scopes[parent_scope.0].owning_module.0]
                    .diagnostics
                    .push(Diagnostic {
                        msg: String::from(format!(
                            "invalid subscript type '{}'; subscript must be of type '{}'",
                            subscript_ty_s.fg(Color::Fixed(3)),
                            "int".fg(Color::Fixed(71))
                        )),
                        loc: subscript.location.clone(),
                        mod_path: mod_path,
                        kind: DiagnosticKind::Error(ErrorKind::TypeError(
                            TypeError::InvalidSubscriptType,
                        )),
                    });
            }

            let (base_ty, is_mut) = match &ctx.types[operand_ty.0] {
                Ty::Array(base, _) => (*base.clone(), is_mutable_place(ctx, operand)),
                Ty::Vector { base, is_mut } | Ty::Slice { base, is_mut } => {
                    (*base.clone(), *is_mut)
                }
                _ => {
                    let mod_path = ctx.modules[ctx.scopes[parent_scope.0].owning_module.0]
                        .source_path
                        .clone();

                    let tys = ctx.types[operand_ty.0].fmt(ctx);

                    ctx.modules[ctx.scopes[parent_scope.0].owning_module.0]
                        .diagnostics
                        .push(Diagnostic {
                            msg: String::from(format!(
                                "type '{}' is not subscriptable, subscriptable types: '{}', '{}', '{}'",
                                tys.fg(Color::Fixed(3)),
                                "[T; N]".fg(Color::Fixed(71)),
                                "*[T]".fg(Color::Fixed(71)),
                                "&[T]".fg(Color::Fixed(71)),
                            )),
                            loc: operand.location.clone(),
                            mod_path: mod_path,
                            kind: DiagnosticKind::Error(ErrorKind::TypeError(
                                TypeError::TypeIsNotSubscriptable
                            )),
                        });
                    return ctx.get_or_alloc_type(Ty::Error);
                }
            };  

            ctx.get_or_alloc_type(Ty::Reference {
                base: Box::new(base_ty),
                is_mut,
            })
        }
        Operator::MemberAccess(id) => {
            let mod_path = ctx.modules[ctx.scopes[parent_scope.0].owning_module.0]
                .source_path
                .clone();

            let op_ty_s = ctx.types[operand_ty.0].fmt(ctx);
            let Ty::ProductType(sym_id) = ctx.types[operand_ty.0].clone() else {
                ctx.modules[ctx.scopes[parent_scope.0].owning_module.0]
                    .diagnostics
                    .push(Diagnostic {
                        msg: String::from(format!(
                            "type '{}' has no field or method named '{}'",
                            op_ty_s.clone().fg(Color::Fixed(3)),
                            id.node
                        )),
                        loc: operand.location.clone(),
                        mod_path: mod_path,
                        kind: DiagnosticKind::Error(ErrorKind::TypeError(
                            TypeError::InvalidMemberAccess(
                                (
                                    format!("type '{}'", op_ty_s.clone().fg(Color::Fixed(81))),
                                    operand.location.clone(),
                                ),
                                (
                                    format!(
                                        "has no field or method named '{}'",
                                        id.node.clone().fg(Color::Fixed(3))
                                    ),
                                    id.location.clone(),
                                ),
                            ),
                        )),
                    });
                return ctx.get_or_alloc_type(Ty::Error);
            };

            let SymbolKindState::Declared(SymbolKind::ProductType { kind, fields }) =
                &ctx.symbols[sym_id.0].symbol_kind
            else {
                panic!("must already be declared during resolver pass");
            };

            for field_it in fields {
                if field_it.name == id.node {
                    return field_it.dtype;
                }
            }

            ctx.modules[ctx.scopes[parent_scope.0].owning_module.0]
                .diagnostics
                .push(Diagnostic {
                    msg: String::from(format!(
                        "type '{}' has no field or method named '{}'",
                        ctx.symbols[sym_id.0].name.clone().fg(Color::Fixed(3)),
                        id.node
                    )),
                    loc: operand.location.clone(),
                    mod_path: mod_path,
                    kind: DiagnosticKind::Error(ErrorKind::TypeError(
                        TypeError::InvalidMemberAccess(
                            (
                                format!("type '{}'", op_ty_s.clone().fg(Color::Fixed(81))),
                                operand.location.clone(),
                            ),
                            (
                                format!(
                                    "has no field or method named '{}'",
                                    id.node.clone().fg(Color::Fixed(3))
                                ),
                                id.location.clone(),
                            ),
                        ),
                    )),
                });

            return ctx.get_or_alloc_type(Ty::Error);
        }
        Operator::Deref => {
            let t = match &ctx.types[operand_ty.0] {
                Ty::Pointer{ base, is_mut: _} => *base.clone(),
                Ty::Reference{ base, is_mut: _} => *base.clone(),
                Ty::RawPointer{ base, is_mut: _} => *base.clone(),
                _ => {
                    let color = Color::Fixed(71);
                    note.push_str(&format!(
                        "Only values of types {}, {}, {} can be dereferenced",
                        "#T".fg(color),
                        "*T".fg(color),
                        "&T".fg(color)
                    ));
                    Ty::Error
                }
            };

            ctx.get_or_alloc_type(t)
        }
        Operator::AddressOf => {
            let base: Box<Ty> = Box::new(ctx.types[operand_ty.0].clone());
            let ref_ty = Ty::Reference{ base, is_mut: false };
            ctx.get_or_alloc_type(ref_ty)
        }
        Operator::MutableBorrow => {
            if !is_mutable_place(ctx, operand) {
                let module = &mut ctx.modules[ctx.scopes[parent_scope.0].owning_module.0];
                module.diagnostics.push(Diagnostic {
                    msg: String::from("cannot mutably borrow an immutable place or a temporary value"),
                    loc: operand.location,
                    mod_path: module.source_path.clone(),
                    kind: DiagnosticKind::Error(ErrorKind::TypeError(
                        TypeError::CanOnlyMutablyBorrowMutablePlace,
                    )),
                });
            }
            let base: Box<Ty> = Box::new(ctx.types[operand_ty.0].clone());
            let ref_ty = Ty::Reference{ base, is_mut: true };
            ctx.get_or_alloc_type(ref_ty)
        }
        Operator::MutablePointerType | Operator::RawPointerType | Operator::OptionalType => {
            panic!("invalid operator within unary expressions!");
        }
        Operator::UnaryMinus => match &ctx.types[operand_ty.0] {
            Ty::Primitive(PrimitiveDatatype::Int) => TypeId(resolver::INT_TY_ID),
            Ty::Primitive(PrimitiveDatatype::Float) => TypeId(resolver::FLOAT_TY_ID),
            _ => {
                let color = Color::Fixed(71);
                note.push_str(&format!(
                    "Only numeric types {}, {} can be prefixed with '-'",
                    "int".fg(color),
                    "float".fg(color),
                ));
                err_ty
            }
        },
        Operator::LogicalNot => match &ctx.types[operand_ty.0] {
            Ty::Primitive(PrimitiveDatatype::Bool) => TypeId(resolver::BOOL_TY_ID),
            _ => {
                let color = Color::Fixed(71);
                note.push_str(&format!(
                    "Only values of type {} can be prefixed with '!'",
                    "bool".fg(color)
                ));
                err_ty
            }
        },
        Operator::New => {
            if let Expression::ListInitializer { init_elem, .. } = &*operand.node {
                let ty_id = type_of(ctx, init_elem, parent_scope);
                let ty_sub = ctx.types[ty_id.0].clone();
                let ty_root = Ty::Vector{ base: Box::new(ty_sub), is_mut: false };
                return ctx.get_or_alloc_type(ty_root);
            }

            let rhs_is_initializer = match &*operand.node {
                Expression::Unary { operator, operand: callee } => {
                    matches!(operator.node, Operator::Call(_)) && ctx.is_initializer(callee)
                }
                _ => false
            };

            if !rhs_is_initializer {
                let mod_path = ctx.modules[ctx.scopes[parent_scope.0].owning_module.0]
                    .source_path
                    .clone();

                ctx.modules[ctx.scopes[parent_scope.0].owning_module.0]
                    .diagnostics
                    .push(Diagnostic {
                        msg: String::from("invalid operand for 'new'"),
                        loc: operand.location.clone(),
                        mod_path: mod_path,
                        kind: DiagnosticKind::Error(ErrorKind::TypeError(
                            TypeError::InvalidNewExpression,
                        )),
                    });
            }

            let t = ctx.types[operand_ty.0].clone();
            ctx.get_or_alloc_type(Ty::Pointer{ base: Box::new(t), is_mut: true })
        },
        _ => {
            panic!("not an unary operator!")
        }
    };

    if ty == err_ty {
        let mod_path = ctx.modules[ctx.scopes[parent_scope.0].owning_module.0]
            .source_path
            .clone();

        let oty = ctx.types[operand_ty.0].fmt(ctx);
        ctx.modules[ctx.scopes[parent_scope.0].owning_module.0]
            .diagnostics
            .push(Diagnostic {
                msg: String::from("invalid operation"),
                loc: operator.location.clone(),
                mod_path: mod_path,
                kind: DiagnosticKind::Error(ErrorKind::TypeError(
                    TypeError::InvalidUnaryOperation(oty, operand.location, note),
                )),
            });
    }

    ty
}

fn operand_types(
    ctx: &mut Context,
    l_operand: &LocatedExpression,
    r_operand: &LocatedExpression,
    parent_scope: ScopeId,
) -> Option<(TypeId, TypeId)> {
    let l_op_ty = type_of(ctx, l_operand, parent_scope);
    let r_op_ty = type_of(ctx, r_operand, parent_scope);
    let err_ty = ctx.get_or_alloc_type(Ty::Error);
    if l_op_ty == err_ty || r_op_ty == err_ty {
        None
    } else {
        Some((l_op_ty, r_op_ty))
    }
}

fn is_mutable_place(ctx: &Context, expr: &LocatedExpression) -> bool {
    match &*expr.node {
        Expression::Unary { operator, operand } => match &operator.node {
            Operator::MemberAccess(_) => is_mutable_place(
                ctx,
                ctx.autoderef_operands.get(&expr.node_id).unwrap_or(operand),
            ),
            Operator::Deref => matches!(
                ctx.types[ctx.type_of[&operand.node_id].0],
                Ty::Reference { is_mut: true, .. }
                    | Ty::Pointer { is_mut: true, .. }
                    | Ty::RawPointer { is_mut: true, .. }
            ),
            _ => false,
        },
        _ => match ctx.name_resolution_data.node_bindings.get(&expr.node_id) {
            Some(Binding::Symbol(symbol)) => matches!(
                ctx.symbols[symbol.0].symbol_kind,
                SymbolKindState::Declared(SymbolKind::Variable { is_mut: true, .. })
            ),
            _ => false,
        },
    }
}

fn type_of_binary(
    ctx: &mut Context,
    expr: &LocatedExpression,
    parent_scope: ScopeId,
    operator: &LocatedOperator,
    l_operand: &LocatedExpression,
    r_operand: &LocatedExpression,
) -> TypeId {
    let err_ty = ctx.get_or_alloc_type(Ty::Error);
    let mod_path = ctx.modules[ctx.scopes[parent_scope.0].owning_module.0]
        .source_path
        .clone();

    let ty = match &operator.node {
        Operator::NamespaceResolution => {
            let binding = ctx.name_resolution_data.node_bindings[&expr.node_id].clone();
            type_of_binding(ctx, &binding)
        }
        Operator::Add | Operator::Subtract | Operator::Multiply | Operator::Divide => {
            let Some((l_op_ty, r_op_ty)) = operand_types(ctx, l_operand, r_operand, parent_scope)
            else {
                return err_ty;
            };

            if l_op_ty.0 == resolver::INT_TY_ID && r_op_ty.0 == resolver::INT_TY_ID {
                TypeId(resolver::INT_TY_ID)
            } else if l_op_ty.0 == resolver::FLOAT_TY_ID && r_op_ty.0 == resolver::FLOAT_TY_ID {
                TypeId(resolver::FLOAT_TY_ID)
            } else if (l_op_ty.0 == resolver::FLOAT_TY_ID || l_op_ty.0 == resolver::INT_TY_ID)
                && (r_op_ty.0 == resolver::INT_TY_ID || r_op_ty.0 == resolver::FLOAT_TY_ID)
            {
                TypeId(resolver::FLOAT_TY_ID)
            } else {
                err_ty
            }
        }
        Operator::GreaterThan
        | Operator::LessThan
        | Operator::GreaterThanOrEqual
        | Operator::LessThanOrEqual => {
            let Some((l_op_ty, r_op_ty)) = operand_types(ctx, l_operand, r_operand, parent_scope)
            else {
                return err_ty;
            };

            if l_op_ty.0 == resolver::INT_TY_ID && r_op_ty.0 == resolver::INT_TY_ID {
                TypeId(resolver::BOOL_TY_ID)
            } else if l_op_ty.0 == resolver::FLOAT_TY_ID && r_op_ty.0 == resolver::FLOAT_TY_ID {
                TypeId(resolver::BOOL_TY_ID)
            } else if (l_op_ty.0 == resolver::FLOAT_TY_ID || r_op_ty.0 == resolver::FLOAT_TY_ID)
                && (l_op_ty.0 == resolver::INT_TY_ID || r_op_ty.0 == resolver::INT_TY_ID)
            {
                TypeId(resolver::BOOL_TY_ID)
            } else {
                err_ty
            }
        }
        Operator::Equal | Operator::NotEqual => {
            let Some((l_op_ty, r_op_ty)) = operand_types(ctx, l_operand, r_operand, parent_scope)
            else {
                return err_ty;
            };

            if l_op_ty.0 == resolver::INT_TY_ID && r_op_ty.0 == resolver::INT_TY_ID {
                TypeId(resolver::BOOL_TY_ID)
            } else if l_op_ty.0 == resolver::BOOL_TY_ID && r_op_ty.0 == resolver::BOOL_TY_ID {
                TypeId(resolver::BOOL_TY_ID)
            } else if l_op_ty.0 == resolver::CHAR_TY_ID && r_op_ty.0 == resolver::CHAR_TY_ID {
                TypeId(resolver::BOOL_TY_ID)
            } else {
                err_ty
            }
        }
        Operator::LogicalAnd | Operator::LogicalOr => {
            let Some((l_op_ty, r_op_ty)) = operand_types(ctx, l_operand, r_operand, parent_scope)
            else {
                return err_ty;
            };

            if l_op_ty.0 == resolver::BOOL_TY_ID && r_op_ty.0 == resolver::BOOL_TY_ID {
                TypeId(resolver::BOOL_TY_ID)
            } else {
                err_ty
            }
        }
        Operator::Assignment => {
            let Some((l_op_ty, r_op_ty)) = operand_types(ctx, l_operand, r_operand, parent_scope)
            else {
                return err_ty;
            };

            // dereferences use pointee mutability rather than the reference slot's mutability!s
            let assignable = match &*l_operand.node {
                Expression::Unary { operator, .. }
                    if matches!(operator.node, Operator::Deref | Operator::MemberAccess(_)) =>
                {
                    is_mutable_place(ctx, l_operand)
                }
                _ => match ctx.name_resolution_data.node_bindings.get(&l_operand.node_id) {
                    Some(Binding::Symbol(symbol)) => matches!(
                        ctx.symbols[symbol.0].symbol_kind,
                        SymbolKindState::Declared(SymbolKind::Variable { .. })
                    ),
                    _ => false,
                },
            };

            if !assignable {
                ctx.modules[ctx.scopes[parent_scope.0].owning_module.0]
                    .diagnostics
                    .push(Diagnostic {
                        msg: String::from(
                            "can only assign to mutable variables, mutable fields or mutable pointees",
                        ),
                        loc: operator.location.clone(),
                        mod_path: mod_path.clone(),
                        kind: DiagnosticKind::Error(ErrorKind::TypeError(
                            TypeError::CanOnlyAssignToMutableVariable,
                        )),
                    });

                return err_ty;
            };

            if l_op_ty == r_op_ty
                || type_conversions::can_weaken_pointer_mutability(ctx, r_op_ty, l_op_ty)
                || type_conversions::can_weaken_reference_mutability(ctx, r_op_ty, l_op_ty)
                || type_conversions::can_borrow_pointer_as_reference(ctx, r_op_ty, l_op_ty)
            {
                l_op_ty
            } else {
                err_ty
            }
        }
        _ => {
            panic!(
                "operator {:?} is either not a binary operator or not implemtned yet!",
                operator.node
            );
        }
    };

    if ty == err_ty {
        let l_op_ty = type_of(ctx, l_operand, parent_scope);
        let r_op_ty = type_of(ctx, r_operand, parent_scope);
        let l_ty = ctx.types[l_op_ty.0].fmt(ctx);
        let r_ty = ctx.types[r_op_ty.0].fmt(ctx);
        ctx.modules[ctx.scopes[parent_scope.0].owning_module.0]
            .diagnostics
            .push(Diagnostic {
                msg: String::from("invalid operation"),
                loc: operator.location.clone(),
                mod_path: mod_path,
                kind: DiagnosticKind::Error(ErrorKind::TypeError(
                    TypeError::InvalidBinaryOperation {
                        l_operand: (l_ty, l_operand.location),
                        r_operand: (r_ty, r_operand.location),
                        operator: operator.location.clone(),
                    },
                )),
            });
    }

    ty
}

fn type_of_local_variable(
    ctx: &mut Context,
    expr: &LocatedExpression,
    parent_scope: ScopeId,
    v: &VariableDefinition,
) -> TypeId {
    let sym_id = ctx
        .lookup_symbol_in_scope(parent_scope, &v.name.node)
        .unwrap();

    let SymbolKindState::Declared(SymbolKind::Variable { ty, is_mut }) =
        ctx.symbols[sym_id.0].symbol_kind
    else {
        panic!("symbol must have already been defined during resolver pass");
    };

    let mod_path = ctx.modules[ctx.scopes[parent_scope.0].owning_module.0]
        .source_path
        .clone();

    if ty.0 == VOID_TY_ID {
        ctx.modules[ctx.scopes[parent_scope.0].owning_module.0]
            .diagnostics
            .push(Diagnostic {
                msg: format!("a variables type must never be void"),
                loc: Location {
                    lo: v.dtype.location.lo,
                    hi: v.dtype.location.hi,
                },
                mod_path: mod_path.clone(),
                kind: DiagnosticKind::Error(ErrorKind::TypeError(TypeError::VariableTypeIsVoid)),
            });
    }

    if let Some(val) = &v.value {
        let value_ty = type_of(ctx, val, parent_scope);

        if value_ty != ty && !type_conversions::is_implicitly_convertable_from(ctx, val, ty) {
            let expected_ty = ctx.types[ty.0].fmt(ctx);
            let actual_ty = ctx.types[value_ty.0].fmt(ctx);
            ctx.modules[ctx.scopes[parent_scope.0].owning_module.0]
                .diagnostics
                .push(Diagnostic {
                    msg: format!("type mismatch"),
                    loc: Location {
                        lo: v.name.location.hi,
                        hi: v.value.clone().unwrap().location.lo,
                    },
                    mod_path: mod_path,
                    kind: DiagnosticKind::Error(ErrorKind::TypeError(TypeError::TypeMismatch {
                        expected: (expected_ty, v.dtype.location),
                        actual: (actual_ty, v.value.clone().unwrap().location),
                    })),
                })
        }
    }

    ty
}

fn type_of_conditional(
    ctx: &mut Context,
    expr: &LocatedExpression,
    parent_scope: ScopeId,
    conditional_branches: &Vec<Located<Conditional>>,
    else_branch: &Option<LocatedExpression>,
) -> TypeId {
    let mut branch_eval_expected_ty: Option<TypeId> = None;
    let mut branch_eval_location: Option<Location> = None;
    for conditional_branch in conditional_branches {
        let condition_type = type_of(ctx, &conditional_branch.node.condition, parent_scope);
        let branch_eval_type = type_of(ctx, &conditional_branch.node.expression, parent_scope);

        // condition must eval to bool
        if condition_type.0 != resolver::BOOL_TY_ID {
            let mod_path = ctx.modules[ctx.scopes[parent_scope.0].owning_module.0]
                .source_path
                .clone();
            let ty_a = &ctx.types[condition_type.0].fmt(ctx);

            ctx.modules[ctx.scopes[parent_scope.0].owning_module.0]
                .diagnostics
                .push(Diagnostic {
                    msg: String::from("a condition must evaluate to a value of type bool"),
                    loc: expr.location.clone(),
                    mod_path: mod_path,
                    kind: DiagnosticKind::Error(ErrorKind::TypeError(TypeError::TypeMismatch {
                        expected: (
                            String::from("bool"),
                            conditional_branch.node.condition.location,
                        ),
                        actual: (ty_a.clone(), conditional_branch.node.condition.location),
                    })),
                })
        }

        // each conditional block must evaluate to a value of the same type
        if let Some(expected_ty) = branch_eval_expected_ty {
            if branch_eval_type != expected_ty
                && !type_conversions::is_implicitly_convertable(ctx, branch_eval_type, expected_ty)
            {
                if type_conversions::is_implicitly_convertable(ctx, expected_ty, branch_eval_type) {
                    branch_eval_expected_ty = Some(branch_eval_type);
                    branch_eval_location = Some(conditional_branch.location.clone());
                } else {
                    let mod_path = ctx.modules[ctx.scopes[parent_scope.0].owning_module.0]
                        .source_path
                        .clone();
                    let ty_a = &ctx.types[branch_eval_expected_ty.unwrap().0].fmt(ctx);
                    let ty_b = &ctx.types[branch_eval_type.0].fmt(ctx);

                    ctx.modules[ctx.scopes[parent_scope.0].owning_module.0]
                        .diagnostics
                        .push(Diagnostic {
                            msg: String::from(
                                "Each conditional block must evaluate to a value of the same type",
                            ),
                            loc: expr.location.clone(),
                            mod_path: mod_path,
                            kind: DiagnosticKind::Error(ErrorKind::TypeError(
                                TypeError::EachConditionalBlockMustEvaluateToAValueOfTheSameType(
                                    (format!("{}", ty_a), branch_eval_location.unwrap()),
                                    (format!("{}", ty_b), conditional_branch.location.clone()),
                                ),
                            )),
                        })
                }
            }
        } else {
            branch_eval_expected_ty = Some(branch_eval_type);
            branch_eval_location = Some(conditional_branch.location.clone());
        }
    }

    // else block
    if let Some(else_block) = else_branch {
        let else_ty = type_of(ctx, else_block, parent_scope);
        let expected_ty = branch_eval_expected_ty.unwrap();

        if else_ty != expected_ty
            && !type_conversions::is_implicitly_convertable(ctx, else_ty, expected_ty)
        {
            if type_conversions::is_implicitly_convertable(ctx, expected_ty, else_ty) {
                branch_eval_expected_ty = Some(else_ty);
                branch_eval_location = Some(else_block.location.clone());
            } else {
                let mod_path = ctx.modules[ctx.scopes[parent_scope.0].owning_module.0]
                    .source_path
                    .clone();
                let ty_a = &ctx.types[branch_eval_expected_ty.unwrap().0].fmt(ctx);
                let ty_b = &ctx.types[else_ty.0].fmt(ctx);

                ctx.modules[ctx.scopes[parent_scope.0].owning_module.0]
                    .diagnostics
                    .push(Diagnostic {
                        msg: String::from(
                            "Each conditional block must evaluate to a value of the same type",
                        ),
                        loc: expr.location.clone(),
                        mod_path: mod_path,
                        kind: DiagnosticKind::Error(ErrorKind::TypeError(
                            TypeError::EachConditionalBlockMustEvaluateToAValueOfTheSameType(
                                (format!("{}", ty_a), branch_eval_location.unwrap()),
                                (format!("{}", ty_b), else_block.location.clone()),
                            ),
                        )),
                    })
            }
        }
    }

    ctx.get_or_alloc_type(Ty::Error)
}

fn type_of_loop(
    ctx: &mut Context,
    expr: &LocatedExpression,
    parent_scope: ScopeId,
    condition: &LocatedExpression,
    body: &LocatedExpression,
) -> TypeId {
    let condition_ty = type_of(ctx, condition, parent_scope);
    if condition_ty.0 != resolver::BOOL_TY_ID {
        let mod_path = ctx.modules[ctx.scopes[parent_scope.0].owning_module.0]
            .source_path
            .clone();
        let ty_a = &ctx.types[condition_ty.0].fmt(ctx);

        ctx.modules[ctx.scopes[parent_scope.0].owning_module.0]
            .diagnostics
            .push(Diagnostic {
                msg: String::from("a condition must evaluate to a value of type bool"),
                loc: expr.location.clone(),
                mod_path: mod_path,
                kind: DiagnosticKind::Error(ErrorKind::TypeError(TypeError::TypeMismatch {
                    expected: (String::from("bool"), condition.location),
                    actual: (ty_a.clone(), condition.location),
                })),
            })
    }

    let block_ty = type_of(ctx, body, parent_scope);
    let error_ty = ctx.get_or_alloc_type(Ty::Error);

    if block_ty != error_ty {
        TypeId(resolver::VOID_TY_ID)
    } else {
        error_ty
    }
}

fn type_of_return(
    ctx: &mut Context,
    expr: &LocatedExpression,
    parent_scope: ScopeId,
    value: &Option<LocatedExpression>,
) -> TypeId {
    let mut iterator_scope = parent_scope.clone();
    let value_ty = if let Some(v) = value {
        type_of(ctx, v, parent_scope)
    } else {
        TypeId(resolver::VOID_TY_ID)
    };

    loop {
        let ScopeKind::Function(sym_id) = ctx.scopes[iterator_scope.0].kind else {
            iterator_scope = ctx.scopes[iterator_scope.0].parent.unwrap();
            continue;
        };

        let SymbolKindState::Declared(SymbolKind::Function(f)) = &ctx.symbols[sym_id.0].symbol_kind
        else {
            panic!("must be a function signature!");
        };

        if f.return_type != value_ty
            && !type_conversions::can_weaken_pointer_mutability(ctx, value_ty, f.return_type)
            && !type_conversions::can_weaken_reference_mutability(ctx, value_ty, f.return_type)
        {
            let mod_path = ctx.modules[ctx.scopes[parent_scope.0].owning_module.0]
                .source_path
                .clone();

            let expected_ty = ctx.types[f.return_type.0].fmt(ctx);
            let actual_ty = ctx.types[value_ty.0].fmt(ctx);

            ctx.modules[ctx.scopes[parent_scope.0].owning_module.0]
                .diagnostics
                .push(Diagnostic {
                    msg: if value.is_some() {
                        String::from("the returned value does not match the function's return type")
                    } else {
                        String::from("a function with a non-void return type must return a value")
                    },
                    loc: expr.location.clone(),
                    mod_path: mod_path,
                    kind: DiagnosticKind::Error(ErrorKind::TypeError(TypeError::TypeMismatch {
                        expected: (
                            expected_ty,
                            Location {
                                lo: expr.clone().location.lo,
                                hi: expr.clone().location.lo + 6,
                            },
                        ),
                        actual: (
                            actual_ty,
                            value.as_ref().map_or(expr.location, |v| v.location),
                        ),
                    })),
                });
        }

        break;
    }

    value_ty
}
