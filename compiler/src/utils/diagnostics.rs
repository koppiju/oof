use std::path::PathBuf;

use crate::datastructures::ir::ast::Location;

#[derive(Debug, Clone)]
pub enum ParserError {
    FileDoesNotExist,
    InvalidToken,
    UnrecognizedEof,
    UnrecognizedToken,
    ExtraToken,
    InvalidModuleRoot,
}

#[derive(Debug, Clone)]
pub enum ResolverError {
    UnresolvedPath,
    PrivateSymbol,
    SymbolAlreadyDeclared { existing_symbol_location: Location },
    UndefinedIdentifier(String),
    UndefinedType(String),
    SymbolIsNotAType(String),
}

#[derive(Debug, Clone)]
pub enum TypeError {
    MultipleFieldsOfSameProductTypeHaveTheSameName(Location),
    ProductTypeFieldIsOfTypeVoid,
}

#[derive(Debug, Clone)]
pub enum ErrorKind {
    ParserError(ParserError),
    ResolverError(ResolverError),
    TypeError(TypeError),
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
