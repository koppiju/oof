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
}

#[derive(Debug, Clone)]
pub enum ResolverError {
    InvalidModuleRoot,
    UnresolvedPath(Option<(String, Location)>),
    PrivateSymbol,
    SymbolAlreadyDeclared { existing_symbol_location: Location },
    UndefinedIdentifier(String),
    UndefinedType(String),
    SymbolIsNotAType(String),
}

#[derive(Debug, Clone)]
pub enum TypeError {
    MultipleFieldsOfSameProductTypeHaveTheSameName(String, Location),
    ProductTypeFieldIsOfTypeVoid,
    VariableTypeIsVoid,
    MutableGlobalVariable,
    UninitializedGlobalVariable,
    InvalidListElement,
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
        let mut report = Report::build(
            match &self.kind {
                DiagnosticKind::Warning(_) => ReportKind::Warning,
                DiagnosticKind::Error(_) => ReportKind::Error,
            },
            (path.clone(), span.clone()),
        )
        .with_message(format!("{kind}"))
        .with_label(Label::new((path.clone(), span)).with_message(&self.msg));

        match &self.kind {
            DiagnosticKind::Error(ErrorKind::ResolverError(
                ResolverError::SymbolAlreadyDeclared {
                    existing_symbol_location,
                },
            )) => {
                let other_span = existing_symbol_location.lo..existing_symbol_location.hi;
                report = report.with_label(
                    Label::new((path.clone(), other_span)).with_message("Already declared here"),
                );
            }
            DiagnosticKind::Error(ErrorKind::TypeError(
                TypeError::MultipleFieldsOfSameProductTypeHaveTheSameName(
                    s,
                    existing_field_location,
                ),
            )) => {
                let other_span = existing_field_location.lo..existing_field_location.hi;
                report = report.with_label(
                    Label::new((path.clone(), other_span))
                        .with_message(format!("Field '{s}' already defined here")),
                );
            }
            DiagnosticKind::Error(ErrorKind::ResolverError(ResolverError::UnresolvedPath(
                Some((s, l)),
            ))) => {
                let other_span = l.lo..l.hi;
                report = report.with_label(
                    Label::new((path.clone(), other_span))
                        .with_message(format!("Symbol '{s}' was defined here")),
                );
            }
            _ => {}
        }

        let final_report = report.finish();
        let mut bytes = Vec::new();
        let source = fs::read_to_string(&self.mod_path).unwrap_or_default();

        final_report
            .write((path, Source::from(source)), &mut bytes)
            .map_err(|_| fmt::Error)?;

        let rendered = str::from_utf8(&bytes).map_err(|_| fmt::Error)?;
        f.write_str(rendered)
    }
}
