use crate::datastructures::ir::ast::{Location, Module};
use crate::utils::diagnostics::{Diagnostic, DiagnosticKind, ErrorKind};
use crate::datastructures::context::name_path::NamePath;

use std::fs;
use lalrpop_util::lalrpop_mod;
lalrpop_mod!(pub grammer, "/passes/01_parser/grammer.rs");

pub mod type_expr_to_type;

pub fn parse_module(name_path: &NamePath) -> Result<Module, Diagnostic> {
    
    let source_file_bytes: String = match fs::read_to_string(name_path.source_path.clone()) {
        Ok(o) => o,
        Err(e) => {
            return Err(Diagnostic{
                msg: e.to_string(),
                loc: Location { lo: 0, hi: 0 },
                mod_path: name_path.clone(),
                kind: DiagnosticKind::Error(ErrorKind::FileDoesNotExist),
            })
        }
    };

    match grammer::StatementExprParser::new().parse(&source_file_bytes) {
        Ok(o) => Ok(Module{
            source_path: name_path.source_path.clone(),
            items: Vec::new(), // TODO
        }),
        Err(e) => Err(Diagnostic { 
            msg: e.to_string(), 
            loc: Location { lo: 0, hi: 0 }, // TODO 
            mod_path: name_path.clone(), 
            kind: DiagnosticKind::Error(ErrorKind::UnexpectedToken)
        }),
    }
}