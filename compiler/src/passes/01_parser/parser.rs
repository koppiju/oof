use crate::datastructures::context::context::{
    Context, ModuleData, ModuleState, ScopeData, ScopeKind,
};
use crate::datastructures::ir::ast::Item;
use crate::datastructures::ir::ast::{Located, Location, ModuleAst};
use crate::utils::diagnostics::{Diagnostic, DiagnosticKind, ErrorKind};

use lalrpop_util::{ParseError, lalrpop_mod};
use std::fs;
use std::path::PathBuf;
lalrpop_mod!(pub grammer, "/passes/01_parser/grammer.rs");

pub mod type_expr_to_type;

pub fn parse_module_tree(ctx: &mut Context) {
    // parse root module & all modules used by it recursively
    match parse_module(&ctx.configuration.source_file.clone()) {
        Ok(ast) => {
            ctx.modules[ctx.root_module.0].state = ModuleState::Parsed(ast);

            // find used modules and parse them recursively
            let used_modules = find_used_modules(&ctx.modules[ctx.root_module.0].clone(), ctx);
            for used_module in used_modules {
                parse_module_tree_recursively(ctx, used_module);
            }
        }
        Err(diagnostic) => {
            ctx.modules[ctx.root_module.0].state = ModuleState::Error;
            ctx.modules[ctx.root_module.0].diagnostics.push(diagnostic);
        }
    }
}

pub fn parse_module_tree_recursively(ctx: &mut Context, source_path: PathBuf) {
    if !ctx.module_map.contains_key(&source_path) {
        let module_id = ctx.id_generator.next_module_id();
        let root_scope_id = ctx.id_generator.next_scope_id();
        ctx.module_map.insert(source_path.clone(), module_id);

        assert!(ctx.modules.len() == module_id.0);
        assert!(ctx.scopes.len() == root_scope_id.0);
        ctx.scopes
            .push(ScopeData::new(module_id, None, ScopeKind::ModuleRoot));
        ctx.modules
            .push(ModuleData::new(source_path.clone(), root_scope_id));

        // parse module ast
        match parse_module(&source_path) {
            Ok(ast) => {
                ctx.modules[module_id.0].state = ModuleState::Parsed(ast);

                // find used modules and parse them recursively
                let used_modules = find_used_modules(&ctx.modules[module_id.0].clone(), ctx);
                for used_module in used_modules {
                    parse_module_tree_recursively(ctx, used_module);
                }
            }
            Err(diagnostic) => {
                ctx.modules[module_id.0].state = ModuleState::Error;
                ctx.modules[module_id.0].diagnostics.push(diagnostic);
            }
        }
    }
}

pub fn find_used_modules(module_data: &ModuleData, ctx: &mut Context) -> Vec<PathBuf> {
    let mut used_modules = Vec::new();

    match &module_data.state {
        ModuleState::InResolution => return used_modules,
        ModuleState::Parsed(module_ast) => {
            for item in &module_ast.items {
                if let Item::Use { module_path, .. } = &item.node {
                    match module_path_to_file_path(module_path, &module_data.source_path, ctx) {
                        Ok(path) => used_modules.push(path),
                        Err(diagnostic) => {
                            ctx.modules[ctx.root_module.0].diagnostics.push(diagnostic)
                        }
                    }
                }
            }
        }
        _ => panic!("Invalid module state"),
    }

    used_modules
}

pub fn module_path_to_file_path(
    module_path: &Vec<Located<String>>,
    source_path: &PathBuf,
    ctx: &Context,
) -> Result<PathBuf, Diagnostic> {
    let mut path = match module_path.first() {
        Some(first_segment) if first_segment.node == "std" => {
            panic!("Standard library support is not implemented yet")
        }
        Some(first_segment) if first_segment.node == "dep" => {
            panic!("Dependency support is not implemented yet")
        }
        Some(first_segment) if first_segment.node == "src" => {
            PathBuf::from(&ctx.configuration.source_file.parent().unwrap())
        }
        Some(first_segment) if first_segment.node == "." => {
            source_path.parent().unwrap().to_path_buf()
        }
        _ => {
            return Err(Diagnostic {
                msg: format!(
                    "Invalid module path root: {}. Expected 'std', 'dep', 'src', or '.'",
                    module_path.first().unwrap().node
                ),
                loc: Location { lo: 0, hi: 0 },
                mod_path: source_path.clone(),
                kind: DiagnosticKind::Error(ErrorKind::InvalidModuleRoot),
            });
        }
    };

    for element in &module_path[1..] {
        path.push(&element.node);
    }

    path.set_extension("moof");
    Ok(fs::canonicalize(path).unwrap())
}

pub fn parse_module(source_path: &PathBuf) -> Result<ModuleAst, Diagnostic> {
    let source_file_bytes: String = match fs::read_to_string(source_path.clone()) {
        Ok(o) => o,
        Err(e) => {
            return Err(Diagnostic {
                msg: e.to_string(),
                loc: Location { lo: 0, hi: 0 },
                mod_path: source_path.clone(),
                kind: DiagnosticKind::Error(ErrorKind::FileDoesNotExist),
            });
        }
    };

    match grammer::ModuleParser::new().parse(&source_file_bytes) {
        Ok(items) => Ok(ModuleAst { items }),
        Err(e) => Err(parse_error_to_diagnostic(e, source_path.clone())),
    }
}

fn parse_error_to_diagnostic<T, E: ToString>(
    err: ParseError<usize, T, E>,
    source_path: PathBuf,
) -> Diagnostic {
    let (msg, loc, err_kind) = match err {
        ParseError::InvalidToken { location } => (
            format!("invalid token at {}", location),
            Location {
                lo: location,
                hi: location,
            },
            ErrorKind::InvalidToken,
        ),
        ParseError::UnrecognizedEof { location, expected } => (
            format!(
                "unexpected end of input at {} expected one of {:?}",
                location, expected
            ),
            Location {
                lo: location,
                hi: location,
            },
            ErrorKind::UnrecognizedEof,
        ),
        ParseError::UnrecognizedToken {
            token: (lo, _, hi),
            expected,
        } => (
            format!(
                "unexpected token at {}..{} expected one of {:?}",
                lo, hi, expected
            ),
            Location { lo, hi },
            ErrorKind::UnrecognizedToken,
        ),
        ParseError::ExtraToken { token: (lo, _, hi) } => (
            format!("extra token at {}..{}", lo, hi),
            Location { lo, hi },
            ErrorKind::ExtraToken,
        ),
        ParseError::User { error } => (
            error.to_string(),
            Location { lo: 0, hi: 0 },
            ErrorKind::InvalidToken,
        ),
    };

    Diagnostic {
        msg,
        loc,
        mod_path: source_path,
        kind: DiagnosticKind::Error(err_kind),
    }
}
