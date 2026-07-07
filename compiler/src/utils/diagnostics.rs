use crate::datastructures::ir::ast::Location;
use ariadne::{Label, Report, ReportKind, Source};
use std::fmt;
use std::fs;
use std::path::PathBuf;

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
    VariableTypeIsVoid,
    MutableGlobalVariable,
    UninitializedGlobalVariable,
    InvalidListElement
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

// --------------------------------------------------------

impl fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let kind = match &self.kind {
            DiagnosticKind::Error(ErrorKind::ParserError(_)) => "PARSER ERROR",
            DiagnosticKind::Error(ErrorKind::ResolverError(_)) => "RESOLVER ERROR",
            DiagnosticKind::Error(ErrorKind::TypeError(_)) => "TYPE ERROR",
            DiagnosticKind::Warning(_) => "WARNING",
        };

        let path = self.mod_path.to_string_lossy().into_owned();
        let span = self.loc.lo..self.loc.hi;

        let report = Report::build(
            match &self.kind {
                DiagnosticKind::Warning(_) => ReportKind::Warning,
                DiagnosticKind::Error(_) => ReportKind::Error,
            },
            (path.clone(), span.clone()),
        )
        .with_message(format!("{kind}"))
        .with_label(Label::new((path.clone(), span)).with_message(&self.msg))
        .finish();

        let mut bytes = Vec::new();
        let source = fs::read_to_string(&self.mod_path).unwrap_or_default();

        report
            .write((path, Source::from(source)), &mut bytes)
            .map_err(|_| fmt::Error)?;

        let rendered = str::from_utf8(&bytes).map_err(|_| fmt::Error)?;
        f.write_str(rendered)
    }
}
