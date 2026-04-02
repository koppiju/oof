use crate::datastructures::ir::ast::{Location, Module};
use crate::utils::diagnostics::{Diagnostic, DiagnosticKind, ErrorKind};
use crate::datastructures::context::name_path::NamePath;

use std::fmt::Error;
use std::fs;
use lalrpop_util::{lalrpop_mod, ParseError};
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

    match grammer::ModuleParser::new().parse(&source_file_bytes) {
        Ok(items) => Ok(Module{
            source_path: Some(name_path.source_path.clone()),
            items,
        }),
        Err(e) => Err(parse_error_to_diagnostic(e, name_path)),
    }
}

fn parse_error_to_diagnostic<T, E: ToString>(
    err: ParseError<usize, T, E>,
    name_path: &NamePath,
) -> Diagnostic {
    let (msg, loc, err_kind) = match err {
        ParseError::InvalidToken { location } => (
            format!("invalid token at {}", location),
            Location {
                lo: location,
                hi: location,
            },
            ErrorKind::InvalidToken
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
            ErrorKind::UnrecognizedEof
        ),
        ParseError::UnrecognizedToken {
            token: (lo, _, hi),
            expected,
        } => (
            format!("unexpected token at {}..{} expected one of {:?}", lo, hi, expected),
            Location { lo, hi },
            ErrorKind::UnrecognizedToken
        ),
        ParseError::ExtraToken { token: (lo, _, hi) } => (
            format!("extra token at {}..{}", lo, hi),
            Location { lo, hi },
            ErrorKind::ExtraToken
        ),
        ParseError::User { error } => (error.to_string(), Location { lo: 0, hi: 0 }, ErrorKind::InvalidToken),
    };

    Diagnostic {
        msg,
        loc,
        mod_path: name_path.clone(),
        kind: DiagnosticKind::Error(err_kind),
    }
}