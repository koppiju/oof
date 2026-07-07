use crate::datastructures::ir::ast::*;
use crate::datastructures::context::context::{Context, ModuleId, ModuleState, ScopeId};
use crate::utils::diagnostics::{Diagnostic, DiagnosticKind, ErrorKind, TypeError};


fn check(ctx: &mut Context) -> Result<(), TypeError> {
    
    for module_index in 0..ctx.modules.len() {
        let module_id = ModuleId(module_index);
        let root_scope = ctx.modules[module_index].root_scope;

        match &ctx.modules[module_index].state {
            ModuleState::InResolution => panic!("Invalid module state"),
            ModuleState::Erroneous => continue,
            ModuleState::Resolved(_, _) => panic!("Invalid module state"),
            ModuleState::Parsed(_) => (),
        }

        if let ModuleState::Parsed(module_ast) = &mut ctx.modules[module_index].state {            
            for item in &module_ast.items {
                check_item(ctx, item, root_scope)?;
            }
        }
    }

    Ok(())
}

// --------------------------------------------------------
// ITEMS
// --------------------------------------------------------

fn check_item(ctx: &mut Context, item: &Located<Item>, parent_scope: ScopeId) -> Result<(), TypeError> {
    match &item.node {
        Item::Use {
            is_pub,
            module_path,
            symbol_path,
            alias,
        } => Ok(()),
        Item::ProductType {
            kind,
            is_pub,
            name,
            fields,
        } => Ok(()),
        Item::GlobalVariable(v) => check_global_variable(ctx, v),
        Item::GlobalFunction(f) => check_global_function(ctx, f),
        Item::Extern(e) => check_extern(ctx, e),
    }
}

fn check_use(
    ctx: &mut Context,
    is_pub: &Located<bool>,
    module_path: &Vec<Located<String>>,
    symbol_path: &Vec<Located<String>>,
    alias: &Option<Located<String>>,
) -> Result<(), TypeError> {
    // already checked during the resolver pass
    Ok(())
}

fn check_product_type(
    ctx: &mut Context,
    kind: &ProductTypeKind,
    is_pub: &Located<bool>,
    name: &Located<String>,
    fields: &Vec<Located<VariableDefinition>>,
) -> Result<(), TypeError> {

    // find this modules root scope
    for scope_data in ctx.scopes.iter() {

    }

    // - find predeclaration 
    ctx.lookup_symbol_visible_from_scope(scope_id, name)

    // - the structs identifier must not already be in use by any other item within the same module

    // - multiple fields of the same struct can not have the same identifier
    // - the type of each field must be a valid type (i.e. it must be resolvable to a semantic type)
    // - the type of a struct field must never be void



    Ok(())
}

fn check_global_variable(ctx: &mut Context, v: &Located<VariableDefinition>) -> Result<(), TypeError> {
    Ok(())
}

fn check_global_function(ctx: &mut Context, f: &Located<FunctionDefinition>) -> Result<(), TypeError> {
    Ok(())
}

fn check_extern(ctx: &mut Context, e: &Vec<Located<FunctionDefinition>>) -> Result<(), TypeError> {
    Ok(())
}

// --------------------------------------------------------
// EXPRESSSIONS
// --------------------------------------------------------

