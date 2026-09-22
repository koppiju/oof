use crate::datastructures::ir::ast::Location;
use ariadne::Fmt;
use ariadne::{Color, ColorGenerator, Label, Report, ReportKind, Source};
use serde::Serialize;
use std::fmt;
use std::fs;
use std::path::PathBuf;

#[derive(Debug, Clone, Serialize)]
pub enum ParserError {
    FileDoesNotExist,
    InvalidToken,
    UnrecognizedEof,
    UnrecognizedToken,
    ExtraToken,
}

#[derive(Debug, Clone, Serialize)]
pub enum ResolverError {
    InvalidModuleRoot,
    UnresolvedPath(Option<(String, Location)>),
    PrivateSymbol,
    SymbolAlreadyDeclared { existing_symbol_location: Location },
    UndefinedIdentifier(String),
    UndefinedType(String),
    SymbolIsNotAType(String),
    MultipleFieldsOfSameProductTypeHaveTheSameName(String, Location),
    MutableGlobalVariable,
    UninitializedGlobalVariable,
}

#[derive(Debug, Clone, Serialize)]
pub enum TypeError {
    ProductTypeFieldIsOfTypeVoid,
    VariableTypeIsVoid,
    InvalidListElement,
    TypeMismatch {
        expected: (String, Location),
        actual: (String, Location),
    },
    EachConditionalBlockMustEvaluateToAValueOfTheSameType((String, Location), (String, Location)),
    InvalidBinaryOperation {
        l_operand: (String, Location),
        r_operand: (String, Location),
        operator: Location,
    },
    InvalidUnaryOperation(String, Location, String),
    InvalidFunctionInvocationInvokingANonCallable(String, Location),
    InvalidFunctionInvocationWrongAmountOfArguments(String, Location),
    InvalidFunctionInvocationWrongArgumentTypes(Vec<(Location, String, String)>),
    InvalidSubscriptType,
    TypeIsNotSubscriptable,
    InvalidMemberAccess((String, Location), (String, Location)),
    InvalidReturnValue,
    CanOnlyAssignToMutableVariable,
}

#[derive(Debug, Clone, Serialize)]
pub enum ObligationError {
    UnavailablePlace,
    PermissionDenied,
    EscapingLocalReference,
}

#[derive(Debug, Clone, Serialize)]
pub enum ErrorKind {
    ParserError(ParserError),
    ResolverError(ResolverError),
    TypeError(TypeError),
    ObligationError(ObligationError),
}

#[derive(Debug, Clone, Serialize)]
pub enum WarningKind {
    UnusedVariable,
    UnusedFunction,
    RequiresRuntimeCheck,
}

#[derive(Debug, Clone, Serialize)]
pub enum DiagnosticKind {
    Error(ErrorKind),
    Warning(WarningKind),
}

#[derive(Debug, Clone, Serialize)]
pub struct Diagnostic {
    pub msg: String,
    pub loc: Location,
    pub mod_path: PathBuf,
    pub kind: DiagnosticKind,
}

// --------------------------------------------------------

impl Diagnostic {
    fn no_root_msg(&self) -> bool {
        match &self.kind {
            DiagnosticKind::Error(ErrorKind::ResolverError(
                ResolverError::MultipleFieldsOfSameProductTypeHaveTheSameName(_, _),
            )) => true,
            DiagnosticKind::Error(ErrorKind::TypeError(TypeError::TypeMismatch {
                expected,
                actual,
            })) => true,
            DiagnosticKind::Error(ErrorKind::TypeError(TypeError::InvalidUnaryOperation(
                _,
                _,
                _,
            ))) => true,
            DiagnosticKind::Error(ErrorKind::TypeError(
                TypeError::InvalidFunctionInvocationInvokingANonCallable(_, _),
            )) => true,
            DiagnosticKind::Error(ErrorKind::TypeError(
                TypeError::InvalidFunctionInvocationWrongAmountOfArguments(_, _),
            )) => true,
            DiagnosticKind::Error(ErrorKind::TypeError(
                TypeError::InvalidFunctionInvocationWrongArgumentTypes(_),
            )) => true,
            DiagnosticKind::Error(ErrorKind::TypeError(TypeError::InvalidMemberAccess(_, _))) => {
                true
            }
            DiagnosticKind::Error(ErrorKind::TypeError(TypeError::InvalidBinaryOperation {
                l_operand: _,
                r_operand: _,
                operator: _,
            })) => true,
            _ => false,
        }
    }

    fn extended_diagnostics<'a>(
        &self,
        mut report: ariadne::ReportBuilder<'a, (String, std::ops::Range<usize>)>,
    ) -> ariadne::ReportBuilder<'a, (String, std::ops::Range<usize>)> {
        let path = self.mod_path.to_string_lossy().into_owned();
        let mut colors = ColorGenerator::new();

        match &self.kind {
            DiagnosticKind::Error(ErrorKind::ResolverError(
                ResolverError::SymbolAlreadyDeclared {
                    existing_symbol_location,
                },
            )) => {
                let other_span = existing_symbol_location.lo..existing_symbol_location.hi;
                report.with_label(
                    Label::new((path.clone(), other_span))
                        .with_message("Already declared here")
                        .with_color(Color::Fixed(71)),
                )
            }
            DiagnosticKind::Error(ErrorKind::ResolverError(
                ResolverError::MultipleFieldsOfSameProductTypeHaveTheSameName(
                    s,
                    existing_field_location,
                ),
            )) => {
                let color_b = Color::Fixed(3);
                let span = self.loc.lo..self.loc.hi;
                let other_span = existing_field_location.lo..existing_field_location.hi;

                report = report.with_label(
                    Label::new((path.clone(), span))
                        .with_message(format!(
                            "Multiple fields of the same product type must not have the same name"
                        ))
                        .with_color(color_b),
                );

                report.with_label(
                    Label::new((path.clone(), other_span))
                        .with_message(format!("Field '{}' already defined here", s.fg(color_b)))
                        .with_color(color_b),
                )
            }
            DiagnosticKind::Error(ErrorKind::ResolverError(ResolverError::UnresolvedPath(
                Some((s, l)),
            ))) => {
                let other_span = l.lo..l.hi;
                report.with_label(
                    Label::new((path.clone(), other_span))
                        .with_message(format!("Symbol '{s}' was defined here")),
                )
            }
            DiagnosticKind::Error(ErrorKind::TypeError(
                TypeError::EachConditionalBlockMustEvaluateToAValueOfTheSameType(a, b),
            )) => {
                let span_a = a.1.lo..a.1.hi;
                let span_b = b.1.lo..b.1.hi;
                let color_a = Color::Fixed(71);
                let color_b = Color::Fixed(3);

                report = report.with_label(
                    Label::new((path.clone(), span_a))
                        .with_message(format!(
                            "but this block evaluates to a value of type '{}'",
                            &a.clone().0.fg(color_a)
                        ))
                        .with_color(color_a),
                );

                report.with_label(
                    Label::new((path.clone(), span_b))
                        .with_message(format!(
                            "and this block evaluates to a value of type '{}'",
                            &b.clone().0.fg(color_b)
                        ))
                        .with_color(color_b),
                )
            }
            DiagnosticKind::Error(ErrorKind::TypeError(TypeError::TypeMismatch {
                expected: (eid, eloc),
                actual: (aid, aloc),
            })) => {
                let span_a = eloc.lo..eloc.hi;
                let span_b = aloc.lo..aloc.hi;
                let color_a = Color::Fixed(71);
                let color_b = Color::Fixed(3);

                report = report.with_label(
                    Label::new((path.clone(), span_a))
                        .with_message(format!("expected value of type '{}'", eid.fg(color_a)))
                        .with_color(color_a),
                );

                report.with_label(
                    Label::new((path.clone(), span_b))
                        .with_message(format!("but got value of type '{}'", aid.fg(color_b)))
                        .with_color(color_b),
                )
            }
            DiagnosticKind::Error(ErrorKind::TypeError(TypeError::InvalidBinaryOperation {
                l_operand,
                r_operand,
                operator,
            })) => {
                let span_a = l_operand.1.lo..l_operand.1.hi;
                let span_b = r_operand.1.lo..r_operand.1.hi;
                let span_op = operator.lo..operator.hi;
                let color_a = Color::Fixed(3);
                let color_b = Color::Fixed(3);
                let color_op = Color::Fixed(1);

                report = report.with_label(
                    Label::new((path.clone(), span_a))
                        .with_message(format!("lhs of type '{}'", l_operand.0.clone().fg(color_a)))
                        .with_color(color_a),
                );

                report = report.with_label(
                    Label::new((path.clone(), span_op))
                        .with_message(format!("invalid operation"))
                        .with_color(color_op),
                );

                report.with_label(
                    Label::new((path.clone(), span_b))
                        .with_message(format!("rhs of type '{}'", r_operand.0.clone().fg(color_b)))
                        .with_color(color_b),
                )
            }
            DiagnosticKind::Error(ErrorKind::TypeError(TypeError::InvalidUnaryOperation(
                ty,
                loc,
                hint,
            ))) => {
                let span_a = loc.lo..loc.hi;
                let color_a = Color::Fixed(3);

                report = report.with_label(
                    Label::new((path.clone(), span_a.clone()))
                        .with_message(hint)
                        .with_color(color_a),
                );

                report.with_label(
                    Label::new((path.clone(), span_a))
                        .with_message(format!("but expression is of type '{}'", ty.fg(color_a)))
                        .with_color(color_a),
                )
            }
            DiagnosticKind::Error(ErrorKind::TypeError(
                TypeError::InvalidFunctionInvocationInvokingANonCallable(t, l),
            )) => {
                let span_a = l.lo..l.hi;
                let color_a = Color::Fixed(3);

                report = report.with_label(
                    Label::new((path.clone(), span_a.clone()))
                        .with_message("invoking a non callable")
                        .with_color(color_a),
                );

                report.with_label(
                    Label::new((path.clone(), span_a))
                        .with_message(format!(
                            "trying to invoke an expression of type '{}'",
                            t.fg(color_a)
                        ))
                        .with_color(color_a),
                )
            }
            DiagnosticKind::Error(ErrorKind::TypeError(
                TypeError::InvalidFunctionInvocationWrongAmountOfArguments(s, l),
            )) => {
                let span_a = l.lo..l.hi;
                let color_a = Color::Fixed(3);
                let color_b = Color::Fixed(71);

                report = report.with_label(
                    Label::new((path.clone(), span_a.clone()))
                        .with_message("wrong amount of arguments")
                        .with_color(color_a),
                );

                report.with_label(
                    Label::new((path.clone(), span_a))
                        .with_message(format!("expected argument types {}", s.fg(color_b)))
                        .with_color(color_b),
                )
            }
            DiagnosticKind::Error(ErrorKind::TypeError(
                TypeError::InvalidFunctionInvocationWrongArgumentTypes(s),
            )) => {
                let color_a = Color::Fixed(3);
                let color_b = Color::Fixed(71);

                for invalid_argument_type in s {
                    let span = invalid_argument_type.0.lo..invalid_argument_type.0.hi;

                    report = report.with_label(
                        Label::new((path.clone(), span))
                            .with_message(format!(
                                "expected value of type '{}', but got value of type '{}'",
                                invalid_argument_type.2.clone().fg(color_b),
                                invalid_argument_type.1.clone().fg(color_a)
                            ))
                            .with_color(color_a),
                    );
                }

                report
            }
            DiagnosticKind::Error(ErrorKind::TypeError(TypeError::InvalidMemberAccess(a, b))) => {
                let color_a = Color::Fixed(3);
                let color_b = Color::Fixed(81);
                let span_a = a.1.lo..a.1.hi;
                let span_b = b.1.lo..b.1.hi;

                report = report.with_label(
                    Label::new((path.clone(), span_a.clone()))
                        .with_message(a.0.clone())
                        .with_color(color_b),
                );

                report.with_label(
                    Label::new((path.clone(), span_b))
                        .with_message(b.0.clone())
                        .with_color(color_a),
                )
            }
            _ => report,
        }
    }
}

impl fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let kind = match &self.kind {
            DiagnosticKind::Error(ErrorKind::ParserError(_)) => "PARSER ERROR",
            DiagnosticKind::Error(ErrorKind::ResolverError(_)) => "RESOLVER ERROR",
            DiagnosticKind::Error(ErrorKind::TypeError(_)) => "TYPE ERROR",
            DiagnosticKind::Error(ErrorKind::ObligationError(_)) => "MEMORY ERROR",
            DiagnosticKind::Warning(_) => "WARNING",
        };

        let path = self.mod_path.to_string_lossy().into_owned();
        // let span = self.loc.lo..self.loc.hi;
        let span = self.loc.lo..self.loc.hi;
        let mut report: ariadne::ReportBuilder<'_, (String, std::ops::Range<usize>)> =
            Report::build(
                match &self.kind {
                    DiagnosticKind::Warning(_) => ReportKind::Warning,
                    DiagnosticKind::Error(_) => ReportKind::Error,
                },
                (path.clone(), span.clone()),
            )
            .with_message(format!("{kind}"));

        if !self.no_root_msg() {
            report = report.with_label(
                Label::new((path.clone(), span))
                    .with_message(&self.msg)
                    .with_color(Color::Fixed(3)),
            );
        }

        report = self.extended_diagnostics(report);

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
