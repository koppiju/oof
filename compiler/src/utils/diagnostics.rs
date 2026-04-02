use crate::datastructures::ir::ast::{Location};
use crate::datastructures::context::name_path::NamePath;

#[derive(Debug, Clone)]
pub enum ErrorKind {
    FileDoesNotExist,
    InvalidToken,
    UnrecognizedEof,
    UnrecognizedToken,
    ExtraToken,
}

#[derive(Debug, Clone)]
pub enum WarningKind {
    UnusedVariable,
    UnusedFunction
}

#[derive(Debug, Clone)]
pub enum DiagnosticKind {
    Error(ErrorKind),
    Warning(WarningKind)
}

#[derive(Debug, Clone)]
pub struct Diagnostic {
    pub msg: String,
    pub loc: Location,
    pub mod_path: NamePath,
    pub kind: DiagnosticKind,
}