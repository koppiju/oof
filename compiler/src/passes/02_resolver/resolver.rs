use crate::datastructures::context::context::{
    Binding, Context, FieldData, FunctionSignature, ModuleId, ModuleState, ScopeKind, SymbolData,
    SymbolKind, SymbolKindState, SymbolOrigin, Ty,
};
use crate::datastructures::ir::ast::{Item, Located, Location, NodeId, PrimitiveDatatype};
use crate::passes::parser::module_path_to_file_path;
use crate::utils::diagnostics::ResolverError;
use crate::utils::diagnostics::{Diagnostic, DiagnosticKind, ErrorKind};

mod expr_resolver;
pub mod type_resolver;

pub fn build_context(ctx: &mut Context) {
    // predeclare all items in all modules,
    // such that they can be used in any order (including recursive uses)
    //  -> no forward declaration necessary
    predeclare_items(ctx);

    // check whether all used items, i.e. items refered to in
    // `use` items, do actually exist and resolve them to a symbol binding
    resolve_aliases(ctx);

    // declare intrinic primitive types, such that they are known
    // when resolving types in later sub-passes.
    declare_primitive_types(ctx);

    // totally resolve all predeclared items (i.e. resolve their types and function signatures)
    resolve_items(ctx);

    // resolve all function bodies and global variable initializers
    resolve_expressions(ctx);
}

// -------------------------------------------------------------------------------------------------

pub fn predeclare_items(ctx: &mut Context) {
    let mut symbols = Vec::new();

    for module in &mut ctx.modules {
        let module_id = *ctx.module_map.get(&module.source_path).unwrap();
        let owning_scope_id = module.root_scope;

        if let ModuleState::Parsed(module_ast) = &mut module.state {
            for item in &module_ast.items {
                match &item.node {
                    Item::Use {
                        is_pub,
                        module_path: _,
                        symbol_path,
                        alias,
                    } => {
                        if !symbol_path.is_empty() {
                            symbols.push(SymbolData::new_predeclared_alias(
                                alias
                                    .as_ref()
                                    .or_else(|| symbol_path.last())
                                    .expect("symbol use items always have a symbol path")
                                    .node
                                    .clone(),
                                module_id,
                                owning_scope_id,
                                SymbolOrigin::Ast(item.node_id),
                                is_pub.node,
                                item.location,
                            ));
                        }
                    }
                    Item::ProductType {
                        kind,
                        is_pub,
                        name,
                        fields: _,
                    } => {
                        symbols.push(SymbolData::new_predeclaration_product_type(
                            name.node.clone(),
                            module_id,
                            owning_scope_id,
                            SymbolOrigin::Ast(item.node_id),
                            is_pub.node,
                            *kind,
                            name.location,
                        ));
                    }
                    Item::GlobalVariable(var_def) => {
                        symbols.push(SymbolData::new_predeclaration_variable(
                            var_def.node.name.node.clone(),
                            module_id,
                            owning_scope_id,
                            SymbolOrigin::Ast(item.node_id),
                            var_def.node.is_pub,
                            var_def.node.name.location,
                        ));
                    }
                    Item::GlobalFunction(fn_def) => {
                        symbols.push(SymbolData::new_predeclaration_function(
                            fn_def.node.name.node.clone(),
                            module_id,
                            owning_scope_id,
                            SymbolOrigin::Ast(item.node_id),
                            fn_def.node.is_pub,
                            fn_def.node.name.location,
                        ));
                    }
                    Item::Extern(fn_defs) => {
                        for fn_def in fn_defs {
                            symbols.push(SymbolData::new_predeclaration_function(
                                fn_def.node.name.node.clone(),
                                module_id,
                                owning_scope_id,
                                SymbolOrigin::Ast(item.node_id),
                                fn_def.node.is_pub,
                                fn_def.node.name.location,
                            ));
                        }
                    }
                }
            }
        }
    }

    for symbol in symbols {
        if let Err(err) = ctx.declare_symbol(symbol.clone()) {
            let src_path = ctx.modules[symbol.owning_module.0].source_path.clone();
            ctx.modules[symbol.owning_module.0]
                .diagnostics
                .push(Diagnostic {
                    msg: format!("Symbol '{}' is already declared in this scope", symbol.name),
                    loc: symbol.location,
                    mod_path: src_path,
                    kind: DiagnosticKind::Error(ErrorKind::ResolverError(
                        ResolverError::SymbolAlreadyDeclared {
                            existing_symbol_location: ctx.symbols[err.0].location,
                        },
                    )),
                });
        }
    }
}

// -------------------------------------------------------------------------------------------------

/**
 * handled errors:
 *  - empty module path
 *  - empty symbol path
 *  - target module does not exist
 *  - target symbol does not exist
 *  - target symbol is not public and is used from another module
 */
pub fn resolve_aliases(ctx: &mut Context) {
    for module_index in 0..ctx.modules.len() {
        let module_id = ModuleId(module_index);
        let use_items = collect_use_items(ctx, module_id);

        for (use_node_id, module_path, symbol_path, alias) in use_items {
            let module_binding_name = if symbol_path.is_empty() {
                alias
                    .as_ref()
                    .or_else(|| module_path.last())
                    .expect("use items always have a non-empty module path")
                    .node
                    .clone()
            } else {
                module_path
                    .last()
                    .expect("use items always have a non-empty module path")
                    .node
                    .clone()
            };

            let target_module_id = match lookup_binding(ctx, module_id, &module_path, &[]) {
                Ok(Binding::Module(target_module_id)) => target_module_id,
                Ok(_) => unreachable!(),
                Err(diagnostic) => {
                    ctx.modules[module_index].diagnostics.push(diagnostic);
                    continue;
                }
            };

            ctx.modules[module_index]
                .module_bindings
                .insert(module_binding_name, target_module_id);

            if symbol_path.is_empty() {
                ctx.name_resolution_data
                    .node_bindings
                    .insert(use_node_id, Binding::Module(target_module_id));
                continue;
            }

            match lookup_binding(ctx, module_id, &module_path, &symbol_path) {
                Ok(Binding::Symbol(symbol_binding)) => {
                    ctx.name_resolution_data
                        .node_bindings
                        .insert(use_node_id, Binding::Symbol(symbol_binding));

                    if let Some(alias_symbol_id) = ctx
                        .name_resolution_data
                        .declared_symbol_of
                        .get(&use_node_id)
                        .copied()
                    {
                        ctx.symbols[alias_symbol_id.0].symbol_kind = SymbolKindState::Declared(
                            SymbolKind::Alias(Binding::Symbol(symbol_binding)),
                        );
                    }
                }
                Ok(_) => unreachable!(),
                Err(diagnostic) => ctx.modules[module_index].diagnostics.push(diagnostic),
            }
        }
    }
}

pub fn lookup_binding(
    ctx: &Context,
    importing_module_id: ModuleId,
    module_path: &[Located<String>],
    symbol_path: &[Located<String>],
) -> Result<Binding, Diagnostic> {
    let importing_module = &ctx.modules[importing_module_id.0];
    let module_file_path =
        module_path_to_file_path(module_path, &importing_module.source_path, ctx)?;
    let target_module_id = ctx
        .module_map
        .get(&module_file_path)
        .copied()
        .ok_or_else(|| Diagnostic {
            msg: format!(
                "Module '{}' is not part of the parsed module tree",
                module_file_path.display()
            ),
            loc: Location {
                lo: module_path
                    .first()
                    .map(|segment| segment.location.lo)
                    .unwrap_or(0),
                hi: module_path
                    .last()
                    .map(|segment| segment.location.hi)
                    .unwrap_or(0),
            },
            mod_path: importing_module.source_path.clone(),
            kind: DiagnosticKind::Error(ErrorKind::ResolverError(ResolverError::UnresolvedPath(
                None,
            ))),
        })?;

    if symbol_path.is_empty() {
        return Ok(Binding::Module(target_module_id));
    }

    let mut binding = Binding::Module(target_module_id);
    for segment in symbol_path {
        binding = lookup_binding_segment(
            ctx,
            importing_module_id,
            binding,
            &segment.node,
            segment.location,
        )?;
    }

    Ok(binding)
}

fn lookup_binding_segment(
    ctx: &Context,
    importing_module_id: ModuleId,
    binding: Binding,
    segment_name: &str,
    segment_location: Location,
) -> Result<Binding, Diagnostic> {
    let source_path = ctx.modules[importing_module_id.0].source_path.clone();
    let module_id = match binding {
        Binding::Module(module_id) => module_id,
        Binding::Symbol(symbol_id) => match &ctx.symbols[symbol_id.0].symbol_kind {
            SymbolKindState::Declared(SymbolKind::Alias(Binding::Module(module_id))) => *module_id,
            _ => {
                return Err(Diagnostic {
                    msg: format!(
                        "Cannot resolve path segment '{}' through symbol '{}'",
                        segment_name, ctx.symbols[symbol_id.0].name
                    ),
                    loc: segment_location,
                    mod_path: source_path,
                    kind: DiagnosticKind::Error(ErrorKind::ResolverError(
                        ResolverError::UnresolvedPath(Some((
                            ctx.symbols[symbol_id.0].name.clone(),
                            ctx.symbols[symbol_id.0].location.clone(),
                        ))),
                    )),
                });
            }
        },
    };

    let root_scope_id = ctx.modules[module_id.0].root_scope;
    let symbol_id = ctx
        .lookup_symbol_in_scope(root_scope_id, segment_name)
        .ok_or_else(|| Diagnostic {
            msg: format!(
                "Symbol '{}' does not exist in module '{}'",
                segment_name,
                ctx.modules[module_id.0].source_path.display()
            ),
            loc: segment_location,
            mod_path: source_path.clone(),
            kind: DiagnosticKind::Error(ErrorKind::ResolverError(ResolverError::UnresolvedPath(
                None,
            ))),
        })?;

    let symbol = &ctx.symbols[symbol_id.0];
    if symbol.owning_module != importing_module_id && !symbol.is_pub {
        return Err(Diagnostic {
            msg: format!("Use of private symbol '{}'", segment_name),
            loc: segment_location,
            mod_path: source_path,
            kind: DiagnosticKind::Error(ErrorKind::ResolverError(ResolverError::PrivateSymbol)),
        });
    }

    Ok(Binding::Symbol(symbol_id))
}

fn collect_use_items(
    ctx: &Context,
    module_id: ModuleId,
) -> Vec<(
    NodeId,
    Vec<Located<String>>,
    Vec<Located<String>>,
    Option<Located<String>>,
)> {
    match &ctx.modules[module_id.0].state {
        ModuleState::Parsed(module_ast) => module_ast
            .items
            .iter()
            .filter_map(|item| match &item.node {
                Item::Use {
                    module_path,
                    symbol_path,
                    alias,
                    ..
                } => Some((
                    item.node_id,
                    module_path.clone(),
                    symbol_path.clone(),
                    alias.clone(),
                )),
                _ => None,
            })
            .collect(),
        _ => Vec::new(),
    }
}

// -------------------------------------------------------------------------------------------------

pub static VOID_TY_ID: usize = 0;
pub static BOOL_TY_ID: usize = 1;
pub static CHAR_TY_ID: usize = 2;
pub static INT_TY_ID: usize = 3;
pub static FLOAT_TY_ID: usize = 4;

pub fn declare_primitive_types(ctx: &mut Context) {
    ctx.get_or_alloc_type(Ty::Primitive(PrimitiveDatatype::Void));
    ctx.get_or_alloc_type(Ty::Primitive(PrimitiveDatatype::Bool));
    ctx.get_or_alloc_type(Ty::Primitive(PrimitiveDatatype::Char));
    ctx.get_or_alloc_type(Ty::Primitive(PrimitiveDatatype::Int));
    ctx.get_or_alloc_type(Ty::Primitive(PrimitiveDatatype::Float));
}

// -------------------------------------------------------------------------------------------------

fn resolve_function_signature(
    ctx: &mut Context,
    module_id: ModuleId,
    fn_def: &crate::datastructures::ir::ast::FunctionDefinition,
) -> FunctionSignature {
    let mut parameter_types = Vec::with_capacity(fn_def.parameters.len());
    for parameter in &fn_def.parameters {
        let ty =
            type_resolver::syntactic_type_to_semantic_type(&parameter.node.dtype, ctx, module_id);
        parameter_types.push(ctx.get_or_alloc_type(ty));
    }

    let return_ty = type_resolver::syntactic_type_to_semantic_type(
        &Located::new_boxed(
            fn_def.return_type.location.lo,
            fn_def.return_type.location.hi,
            fn_def.return_type.node.clone(),
        ),
        ctx,
        module_id,
    );
    let return_type = ctx.get_or_alloc_type(return_ty);

    FunctionSignature::new(parameter_types, return_type, fn_def.is_unsafe)
}

pub fn resolve_items(ctx: &mut Context) {
    for module_index in 0..ctx.modules.len() {
        let module_id = ModuleId(module_index);
        let root_scope = ctx.modules[module_index].root_scope;
        let items = match &ctx.modules[module_index].state {
            ModuleState::Parsed(ast) => ast.items.clone(),
            _ => continue,
        };

        for item in items {
            match item.node {
                Item::Use { .. } => {
                    // already resolved
                }
                Item::ProductType {
                    kind,
                    is_pub: _,
                    name,
                    fields,
                } => {
                    let symbol_id = ctx.lookup_symbol_in_scope(root_scope, &name.node).unwrap();

                    // multiple fields of the same struct can not have the same identifier
                    for i in 0..fields.len() {
                        for j in 0..fields.len() {
                            if i != j && fields[i].node.name.node == fields[j].node.name.node {
                                let mod_path = ctx.modules[module_id.0].source_path.clone();
                                ctx.modules[module_id.0].diagnostics.push(Diagnostic {
                                    msg: String::from(
                                        "Multiple fields of the same product type must not have the same name",
                                    ),
                                    loc: fields[j].node.name.location,
                                    mod_path: mod_path,
                                    kind: DiagnosticKind::Error(ErrorKind::ResolverError(
                                        ResolverError::MultipleFieldsOfSameProductTypeHaveTheSameName(
                                            fields[i].node.name.node.clone(),
                                            fields[i].node.name.location,
                                        ),
                                    )),
                                });

                                return;
                            }
                        }
                    }

                    let mut field_data = Vec::with_capacity(fields.len());
                    for field in fields {
                        let ty = type_resolver::syntactic_type_to_semantic_type(
                            &field.node.dtype,
                            ctx,
                            module_id,
                        );

                        let type_id = ctx.get_or_alloc_type(ty);

                        field_data.push(FieldData::new(
                            field.node.name.node.clone(),
                            type_id,
                            field.node.is_pub,
                        ));
                    }

                    ctx.symbols[symbol_id.0].symbol_kind =
                        SymbolKindState::Declared(SymbolKind::ProductType {
                            kind,
                            fields: field_data,
                        });

                    ctx.get_or_alloc_type(Ty::ProductType(symbol_id));
                }
                Item::GlobalVariable(var_def) => {
                    // global variables are always immutable
                    // NOTE: also subtype mutability has to be checked, i.e.
                    //       the type `*mut T` or `&mut T` would also not be permitted.
                    //       => check for subtype mutability in here, move this check to resolver!
                    if var_def.node.is_mut {
                        let mod_path = ctx.modules[module_id.0].source_path.clone();
                        ctx.modules[module_id.0].diagnostics.push(Diagnostic {
                            msg: String::from("a global variable must never be mutable"),
                            loc: var_def.node.dtype.location,
                            mod_path: mod_path,
                            kind: DiagnosticKind::Error(ErrorKind::ResolverError(
                                ResolverError::MutableGlobalVariable,
                            )),
                        });
                    }

                    // global variables must be initialized
                    if var_def.node.value.is_none() {
                        let mod_path = ctx.modules[module_id.0].source_path.clone();
                        ctx.modules[module_id.0].diagnostics.push(Diagnostic {
                            msg: String::from("a global variable must alwayes be initialized"),
                            loc: var_def.node.dtype.location,
                            mod_path: mod_path,
                            kind: DiagnosticKind::Error(ErrorKind::ResolverError(
                                ResolverError::UninitializedGlobalVariable,
                            )),
                        });
                    }

                    let symbol_id = ctx
                        .lookup_symbol_in_scope(root_scope, &var_def.node.name.node)
                        .unwrap();
                    let ty = type_resolver::syntactic_type_to_semantic_type(
                        &var_def.node.dtype,
                        ctx,
                        module_id,
                    );
                    let type_id = ctx.get_or_alloc_type(ty);

                    ctx.symbols[symbol_id.0].symbol_kind =
                        SymbolKindState::Declared(SymbolKind::Variable {
                            ty: type_id,
                            is_mut: var_def.node.is_mut,
                        });
                }
                Item::GlobalFunction(fn_def) => {
                    let symbol_id = ctx
                        .lookup_symbol_in_scope(root_scope, &fn_def.node.name.node)
                        .unwrap();

                    let signature = resolve_function_signature(ctx, module_id, &fn_def.node);
                    ctx.symbols[symbol_id.0].symbol_kind =
                        SymbolKindState::Declared(SymbolKind::Function(signature));
                }
                Item::Extern(fn_defs) => {
                    for fn_def in fn_defs {
                        let symbol_id = ctx
                            .lookup_symbol_in_scope(root_scope, &fn_def.node.name.node)
                            .unwrap();

                        let mut signature =
                            resolve_function_signature(ctx, module_id, &fn_def.node);
                        signature.is_unsafe = true; // extern functions are always marked unsafe

                        ctx.symbols[symbol_id.0].symbol_kind =
                            SymbolKindState::Declared(SymbolKind::Function(signature));
                    }
                }
            }
        }
    }
}

// -------------------------------------------------------------------------------------------------

pub fn resolve_expressions(ctx: &mut Context) {
    for module_index in 0..ctx.modules.len() {
        let module_id = ModuleId(module_index);
        let root_scope = ctx.modules[module_index].root_scope;
        let items = match &ctx.modules[module_index].state {
            ModuleState::Parsed(ast) => ast.items.clone(),
            _ => continue,
        };

        for item in items {
            match item.node {
                Item::GlobalVariable(var_def) => {
                    if let Some(initializer) = &var_def.node.value {
                        expr_resolver::resolve_expression(initializer, ctx, module_id, root_scope);
                    }
                }

                Item::GlobalFunction(fn_def) => {
                    let symbol_id = ctx
                        .lookup_symbol_in_scope(root_scope, &fn_def.node.name.node)
                        .unwrap();

                    if let Some(body) = &fn_def.node.body {
                        let fn_scope = ctx.alloc_scope(
                            module_id,
                            Some(root_scope),
                            ScopeKind::Function(symbol_id),
                        );

                        for param in &fn_def.node.parameters {
                            expr_resolver::resolve_variable_definition(
                                &param.node,
                                ctx,
                                module_id,
                                fn_scope,
                                param.node_id,
                            );
                        }

                        expr_resolver::resolve_expression(body, ctx, module_id, fn_scope);
                    }
                }

                _ => {}
            }
        }
    }
}
