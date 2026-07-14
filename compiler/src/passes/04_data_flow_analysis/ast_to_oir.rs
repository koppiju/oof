use crate::datastructures::ir::oir;
use crate::datastructures::context::context::{Context, ModuleState};
use crate::datastructures::ir::ast::{FunctionDefinition, Item};
use crate::datastructures::ir::oir::{ FunctionOir, ModuleOir };
use crate::datastructures::place_tree::place_tree::{PlaceTree, PlaceTreeBuilder};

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
                    functions.push(fn_to_oir(&f.node));
                }
                Item::Extern(e) => {
                    for f in e {
                        functions.push(fn_to_oir(&f.node));
                    }
                }
                _ => {}
            }
        }

        module.state = ModuleState::AstAndOir(ast, ModuleOir { functions });         
        ctx.modules.push(module);
    }
}

pub fn fn_to_oir(fn_def: &FunctionDefinition) -> FunctionOir {
    let control_flow_graph = Vec::new();
    let ptb = PlaceTreeBuilder::new();

    // todo: do transformations

    return FunctionOir { control_flow_graph, place_tree: ptb.build() };
}