use std::path::PathBuf;

use crate::datastructures::ir::ast::Location;

#[derive(Debug, Clone)]
pub enum ErrorKind {
    FileDoesNotExist,
    InvalidToken,
    UnrecognizedEof,
    UnrecognizedToken,
    ExtraToken,

    InvalidModuleRoot,
    UnresolvedPath,
    PrivateSymbol,
    SymbolAlreadyDeclared { existing_symbol_location: Location },
    UndefinedIdentifier(String),
    UndefinedType(String),
    SymbolIsNotAType(String),
}

#[derive(Debug, Clone)]
pub enum WarningKind {
    UnusedVariable,
    UnusedFunction,
}

#[derive(Debug, Clone)]
pub enum DiagnosticKind {
    Error(ErrorKind),
    Warning(WarningKind),
}

#[derive(Debug, Clone)]
pub struct Diagnostic {
    pub msg: String,
    pub loc: Location,
    pub mod_path: PathBuf,
    pub kind: DiagnosticKind,
}
