use core::panic;
use std::thread::Scope;

use crate::datastructures::context::context::{
    Context, ModuleId, ModuleState, PredeclaredSymbolKind, ScopeId, SymbolKind, SymbolKindState,
    Ty, TypeId,
};
use crate::datastructures::ir::ast::*;
use crate::utils::diagnostics::{Diagnostic, DiagnosticKind, ErrorKind, TypeError};

fn check(ctx: &mut Context) -> Result<(), TypeError> {
    for module_index in 0..ctx.modules.len() {
        let root_scope = ctx.modules[module_index].root_scope;

        match &ctx.modules[module_index].state {
            ModuleState::Parsed(_) => (),
            ModuleState::InResolution => panic!("Invalid module state"),
            ModuleState::Resolved(_, _) => panic!("Invalid module state"),
            ModuleState::Erroneous => continue,
        }

        if let ModuleState::Parsed(module_ast) = ctx.modules[module_index].state.clone() {
            for item in &module_ast.items {
                check_item(ctx, item, ModuleId(module_index));
            }
        }
    }

    Ok(())
}

// --------------------------------------------------------
// ITEMS
// --------------------------------------------------------

fn check_item(ctx: &mut Context, item: &Located<Item>, module_id: ModuleId) -> bool {
    match &item.node {
        Item::Use {
            is_pub,
            module_path,
            symbol_path,
            alias,
        } => true,
        Item::ProductType {
            kind,
            is_pub,
            name,
            fields,
        } => true,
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
) -> bool {
    // already checked during the resolver pass
    true
}

fn check_product_type(
    ctx: &mut Context,
    module_id: ModuleId,
    kind: &ProductTypeKind,
    is_pub: &Located<bool>,
    name: &Located<String>,
    node_fields: &Vec<Located<VariableDefinition>>,
) -> bool {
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
        panic!("product type must be declared with kind and fields");
    };

    // multiple fields of the same struct can not have the same identifier
    // NOTE: maybe move this into resolver since not directly type related!
    for i in 0..node_fields.len() {
        for j in 0..node_fields.len() {
            if i != j && node_fields[i].node.name.node == node_fields[j].node.name.node {
                let mod_path = ctx.modules[module_id.0].source_path.clone();
                ctx.modules[module_id.0].diagnostics.push(Diagnostic {
                    msg: String::from(
                        "Multiple fields of the same product type must not have the same name",
                    ),
                    loc: node_fields[i].node.name.location,
                    mod_path: mod_path,
                    kind: DiagnosticKind::Error(ErrorKind::TypeError(
                        TypeError::MultipleFieldsOfSameProductTypeHaveTheSameName(
                            node_fields[j].node.name.location,
                        ),
                    )),
                });

                return false;
            }
        }
    }

    // the type of a struct field must never be void
    let void_ty_id = ctx.get_or_alloc_type(Ty::Primitive(PrimitiveDatatype::Void));
    for field in fields {
        if field.dtype == void_ty_id {
            return false;
        }
    }

    true
}

fn check_global_variable(ctx: &mut Context, v: &Located<VariableDefinition>) -> bool {
    true
}

fn check_global_function(ctx: &mut Context, f: &Located<FunctionDefinition>) -> bool {
    true
}

fn check_extern(ctx: &mut Context, e: &Vec<Located<FunctionDefinition>>) -> bool {
    true
}

// --------------------------------------------------------
// EXPRESSSIONS
// --------------------------------------------------------
