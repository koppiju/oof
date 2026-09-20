use crate::datastructures::context::context::{Context, ModuleId, ModuleState};
use crate::datastructures::ir::ast::{Item, Located, Location, ModuleAst};
use crate::utils::diagnostics::{
    Diagnostic, DiagnosticKind, ErrorKind, ParserError, ResolverError,
};

use crate::utils::configuration::Verbosity;
use crate::utils::out_dir;

use lalrpop_util::{ParseError, lalrpop_mod};
use std::fs;
use std::path::{Path, PathBuf};
lalrpop_mod!(pub grammer, "/passes/01_parser/grammer.rs");

pub mod type_expr_to_type;

pub fn parse_module_tree(ctx: &mut Context) {
    // parse root module & all modules used by it recursively
    parse_module_tree_recursively(ctx, ctx.root_module);

    // if the verbosity mode requires it, write the entire ast
    // into the '<project>/out/' directory ( for compiler debug )
    if matches!(ctx.configuration.verbosity, Verbosity::DA) 
    || matches!(ctx.configuration.verbosity, Verbosity::DAO) {
        out_dir::persist_ast(ctx);
    }
}

pub fn parse_module_tree_recursively(ctx: &mut Context, module_id: ModuleId) {
    if !matches!(ctx.modules[module_id.0].state, ModuleState::InResolution) {
        return;
    }

    // parse module ast
    let source_path = ctx.modules[module_id.0].source_path.clone();
    match parse_module(&source_path) {
        Ok(ast) => {
            ctx.modules[module_id.0].state = ModuleState::Parsed(ast);

            // find used modules and parse them recursively
            let used_modules = find_used_modules(module_id, ctx);
            for used_module in used_modules {
                let used_module_id = ctx.get_or_alloc_module(used_module);
                parse_module_tree_recursively(ctx, used_module_id);
            }
        }
        Err(diagnostic) => {
            ctx.modules[module_id.0].state = ModuleState::Erroneous;
            ctx.modules[module_id.0].diagnostics.push(diagnostic);
        }
    }
}

pub fn find_used_modules(module_id: ModuleId, ctx: &mut Context) -> Vec<PathBuf> {
    let mut used_modules = Vec::new();
    let source_path = ctx.modules[module_id.0].source_path.clone();

    let module_paths: Vec<_> = match &ctx.modules[module_id.0].state {
        ModuleState::InResolution => return used_modules,
        ModuleState::Erroneous => return used_modules,
        ModuleState::Parsed(module_ast) => module_ast
            .items
            .iter()
            .filter_map(|item| match &item.node {
                Item::Use { module_path, .. } => Some(module_path.clone()),
                _ => None,
            })
            .collect(),
        ModuleState::AstAndOir(_, _) => panic!("Invalid module state"),
    };

    for module_path in module_paths {
        match module_path_to_file_path(&module_path, &source_path, ctx) {
            Ok(path) => used_modules.push(path),
            Err(diagnostic) => ctx.modules[module_id.0].diagnostics.push(diagnostic),
        }
    }

    used_modules
}

pub fn module_path_to_file_path(
    module_path: &[Located<String>],
    source_path: &Path,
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
                    "Invalid module path root: '{}'. Expected 'std', 'dep', 'src', or '.'",
                    module_path.first().unwrap().node
                ),
                loc: module_path.first().unwrap().location,
                mod_path: source_path.to_path_buf(),
                kind: DiagnosticKind::Error(ErrorKind::ResolverError(
                    ResolverError::InvalidModuleRoot,
                )),
            });
        }
    };

    for element in &module_path[1..] {
        path.push(&element.node);
    }

    path.set_extension("moof");
    Ok(fs::canonicalize(&path).unwrap_or(path))
}

pub fn parse_module(source_path: &Path) -> Result<ModuleAst, Diagnostic> {
    let source_file_bytes: String = match fs::read_to_string(source_path) {
        Ok(o) => o,
        Err(e) => {
            return Err(Diagnostic {
                msg: e.to_string(),
                loc: Location { lo: 0, hi: 0 },
                mod_path: source_path.to_path_buf(),
                kind: DiagnosticKind::Error(ErrorKind::ParserError(ParserError::FileDoesNotExist)),
            });
        }
    };

    match grammer::ModuleParser::new().parse(&source_file_bytes) {
        Ok(items) => Ok(ModuleAst { items }),
        Err(e) => Err(parse_error_to_diagnostic(e, source_path.to_path_buf())),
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
            ErrorKind::ParserError(ParserError::InvalidToken),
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
            ErrorKind::ParserError(ParserError::UnrecognizedEof),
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
            ErrorKind::ParserError(ParserError::UnrecognizedToken),
        ),
        ParseError::ExtraToken { token: (lo, _, hi) } => (
            format!("extra token at {}..{}", lo, hi),
            Location { lo, hi },
            ErrorKind::ParserError(ParserError::ExtraToken),
        ),
        ParseError::User { error } => (
            error.to_string(),
            Location { lo: 0, hi: 0 },
            ErrorKind::ParserError(ParserError::InvalidToken),
        ),
    };

    Diagnostic {
        msg,
        loc,
        mod_path: source_path,
        kind: DiagnosticKind::Error(err_kind),
    }
}
