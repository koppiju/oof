use crate::utils::diagnostics::{
    Diagnostic, DiagnosticKind, ErrorKind, ObligationError, ResolverError, TypeError, HBCRuntimeInstrumentationInfoKind,
};
use ariadne::Fmt;
use ariadne::{Color, ColorGenerator, Label, Report, ReportKind};
use std::fmt;
use std::fs;

impl fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let kind = match &self.kind {
            DiagnosticKind::Error(ErrorKind::ParserError(_)) => "PARSER ERROR",
            DiagnosticKind::Error(ErrorKind::ResolverError(_)) => "RESOLVER ERROR",
            DiagnosticKind::Error(ErrorKind::TypeError(_)) => "TYPE ERROR",
            DiagnosticKind::Error(ErrorKind::ObligationError(_)) => "MEMORY ERROR",
            DiagnosticKind::Warning(_) => "WARNING",
            DiagnosticKind::Info(_) => "IMPLICIT INSTRUMENTATION",
        };

        let path = self.mod_path.to_string_lossy().into_owned();
        // let span = self.loc.lo..self.loc.hi;
        let span = self.loc.lo..self.loc.hi;
        let mut report: ariadne::ReportBuilder<'_, (String, std::ops::Range<usize>)> =
            Report::build(
                match &self.kind {
                    DiagnosticKind::Info(_) => ReportKind::Custom("INFO", Color::Fixed(39)),
                    DiagnosticKind::Error(_) => ReportKind::Error,
                    DiagnosticKind::Warning(_) => ReportKind::Warning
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

        if matches!(
            &self.kind,
            DiagnosticKind::Info(
                HBCRuntimeInstrumentationInfoKind::RequiresRuntimeCheck
                | HBCRuntimeInstrumentationInfoKind::MoveWhilePossiblyBorrowed { .. }
                | HBCRuntimeInstrumentationInfoKind::PossiblyEscapingReference { .. }
                | HBCRuntimeInstrumentationInfoKind::PossiblyUnavailableValue { .. }
                | HBCRuntimeInstrumentationInfoKind::PossiblyConflictingAccess { .. }
                | HBCRuntimeInstrumentationInfoKind::BoundsCheck { .. }
            )
        ) {
            report = report.with_note(
                "the compiler implicitly inserts runtime checks to ensure no memory safety guarantees are violated",
            );
        }

        let source = fs::read_to_string(&self.mod_path).unwrap_or_default();
        report = self.extended_diagnostics(report, &source);

        let final_report = report.finish();
        let mut bytes = Vec::new();

        let mut sources = vec![(path.clone(), source)];
        if let DiagnosticKind::Error(ErrorKind::TypeError(
            TypeError::ImmutableVariableReassignment {
                initializations, ..
            },
        )) = &self.kind
        {
            for site in initializations {
                let site_path = site.mod_path.to_string_lossy().into_owned();
                if !sources.iter().any(|(path, _)| path == &site_path) {
                    sources.push((
                        site_path,
                        fs::read_to_string(&site.mod_path).unwrap_or_default(),
                    ));
                }
            }
        }
        final_report
            .write(ariadne::sources(sources), &mut bytes)
            .map_err(|_| fmt::Error)?;

        let rendered = str::from_utf8(&bytes).map_err(|_| fmt::Error)?;
        f.write_str(rendered)
    }
}

impl Diagnostic {
    fn no_root_msg(&self) -> bool {
        match &self.kind {
            DiagnosticKind::Error(ErrorKind::TypeError(
                TypeError::ImmutableVariableReassignment { .. },
            )) => true,
            DiagnosticKind::Info(HBCRuntimeInstrumentationInfoKind::MoveWhilePossiblyBorrowed { .. } | HBCRuntimeInstrumentationInfoKind::PossiblyEscapingReference { .. }
                | HBCRuntimeInstrumentationInfoKind::PossiblyUnavailableValue { .. }
                | HBCRuntimeInstrumentationInfoKind::PossiblyConflictingAccess { .. }
                | HBCRuntimeInstrumentationInfoKind::BoundsCheck { .. }) => true,
            DiagnosticKind::Error(ErrorKind::ObligationError(
                ObligationError::IndexOutOfBounds { .. }
                | ObligationError::MoveWhileBorrowed { .. }
                | ObligationError::BorrowConflict { .. }
                | ObligationError::UnavailableValue { .. }
                | ObligationError::EscapingReference { .. },
            )) => true,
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
        source: &str,
    ) -> ariadne::ReportBuilder<'a, (String, std::ops::Range<usize>)> {
        let path = self.mod_path.to_string_lossy().into_owned();
        let mut colors = ColorGenerator::new();

        match &self.kind {
            DiagnosticKind::Error(ErrorKind::TypeError(
                TypeError::ImmutableVariableReassignment {
                    name,
                    initializations,
                },
            )) => {
                let mut labels = Vec::new();
                for site in initializations {
                    let verb = if site.definite {
                        "has already"
                    } else {
                        "may have"
                    };
                    
                    let previous_iteration = if site.mod_path == self.mod_path
                        && site.location.lo == self.loc.lo
                        && site.location.hi == self.loc.hi
                    {
                        " on a previous loop iteration"
                    } else {
                        ""
                    };

                    let site_path = site.mod_path.to_string_lossy().into_owned();
                    labels.push((
                        site_path.clone(),
                        site.location.hi,
                        Label::new((site_path, site.location.lo..site.location.hi))
                            .with_message(format!(
                                "'{name}' {verb} been initialized here{previous_iteration}"
                            ))
                            .with_color(Color::Fixed(71)),
                    ));
                }

                labels.push((
                    path.clone(),
                    self.loc.hi,
                    Label::new((path, self.loc.lo..self.loc.hi))
                        .with_message(&self.msg)
                        .with_color(Color::Fixed(3)),
                ));

                labels.sort_by(|a, b| (&a.0, a.1).cmp(&(&b.0, b.1)));
                report.with_labels(
                    labels
                        .into_iter()
                        .enumerate()
                        .map(|(order, (_, _, label))| label.with_order(order as i32)),
                )
            }
            DiagnosticKind::Info(HBCRuntimeInstrumentationInfoKind::BoundsCheck {
                array,
                length,
                declaration,
            })
            | DiagnosticKind::Error(ErrorKind::ObligationError(
                ObligationError::IndexOutOfBounds {
                    array,
                    length,
                    declaration,
                },
            )) => {
                let mut labels = Vec::new();
                
                if let Some(location) = declaration {
                    let message = if *length == 0 {
                        format!("'{array}' has no elements; no index is valid")
                    } else {
                        format!(
                            "'{array}' has {length} elements -> valid indices are in 0 .. {} (inclusive)",
                            length - 1
                        )
                    };
                    
                    labels.push((
                        location.hi,
                        Label::new((path.clone(), location.lo..location.hi))
                            .with_message(message)
                            .with_color(Color::Fixed(71)),
                    ));
                }

                labels.push((
                    self.loc.hi,
                    Label::new((path, self.loc.lo..self.loc.hi))
                        .with_message(&self.msg)
                        .with_color(Color::Fixed(3)),
                ));

                labels.sort_by_key(|(end, _)| *end);
                report.with_labels(
                    labels
                        .into_iter()
                        .enumerate()
                        .map(|(order, (_, label))| label.with_order(order as i32)),
                )
            }

            DiagnosticKind::Info(HBCRuntimeInstrumentationInfoKind::PossiblyConflictingAccess {
                borrows,
                references,
            }) => {
                let mut labels = Vec::new();
                for borrow in borrows {
                    if let Some(location) = borrow.borrow {
                        let qualifier = if borrow.mutable { "mutably " } else { "" };
                        let verb = if borrow.conditional { "may be" } else { "is" };
                        labels.push((
                            location.hi,
                            Label::new((path.clone(), location.lo..location.hi))
                                .with_message(format!(
                                    "'{}' {verb} {qualifier}borrowed here",
                                    borrow.name
                                ))
                                .with_color(Color::Fixed(71)),
                        ));
                    }

                    if let Some(location) = borrow.end {
                        let message = if borrow.conditional {
                            "if created, the borrow remains active until here"
                        } else {
                            "the borrow remains active until here"
                        };

                        labels.push((
                            location.hi,
                            Label::new((path.clone(), location.lo..location.hi))
                                .with_message(message)
                                .with_color(Color::Fixed(71)),
                        ));
                    }
                }

                for (name, location) in references {
                    if let Some(location) = location {
                        labels.push((location.hi, Label::new((path.clone(), location.lo..location.hi))
                            .with_message(format!("the target of reference '{name}' cannot be determined statically"))
                            .with_color(Color::Fixed(71))));
                    }
                }

                labels.push((
                    self.loc.hi,
                    Label::new((path, self.loc.lo..self.loc.hi))
                        .with_message(&self.msg)
                        .with_color(Color::Fixed(3)),
                ));

                labels.sort_by_key(|(end, _)| *end);
                report.with_labels(
                    labels
                        .into_iter()
                        .enumerate()
                        .map(|(order, (_, label))| label.with_order(order as i32)),
                )
            }

            DiagnosticKind::Info(HBCRuntimeInstrumentationInfoKind::PossiblyEscapingReference { borrows }) => {
                let mut labels = Vec::new();
                for borrow in borrows {
                    if let Some(location) = borrow.owner_start {
                        labels.push((location.hi, Label::new((path.clone(), location.lo..location.hi))
                            .with_message(format!("'{}'s lifetime starts here", borrow.owner))
                            .with_color(Color::Fixed(71))));
                    }

                    if let Some(location) = borrow.owner_end {
                        labels.push((location.hi, Label::new((path.clone(), location.lo..location.hi))
                            .with_message(format!("'{}'s lifetime ends here. a returned reference to it would become dangling", borrow.owner))
                            .with_color(Color::Fixed(71))));
                    }
                }

                labels.push((self.loc.hi, Label::new((path, self.loc.lo..self.loc.hi))
                    .with_message(&self.msg).with_color(Color::Fixed(3))));

                labels.sort_by_key(|(end, _)| *end);
                report.with_labels(labels.into_iter().enumerate().map(|(order, (_, label))| label.with_order(order as i32)))
            }

            DiagnosticKind::Info(HBCRuntimeInstrumentationInfoKind::MoveWhilePossiblyBorrowed { borrows }) => {
                let mut labels = Vec::new();
                
                for borrow in borrows {
                    if let Some(location) = borrow.borrow {
                        labels.push((location.hi, Label::new((path.clone(), location.lo..location.hi))
                            .with_message(format!("'{}' may be borrowed here", borrow.name))
                            .with_color(Color::Fixed(71))));
                    }

                    if let Some(location) = borrow.end {
                        labels.push((location.hi, Label::new((path.clone(), location.lo..location.hi))
                            .with_message("if created, the borrow remains active until here")
                            .with_color(Color::Fixed(71))));
                    }
                }

                labels.push((self.loc.hi, Label::new((path, self.loc.lo..self.loc.hi))
                    .with_message(&self.msg).with_color(Color::Fixed(3))));
                
                labels.sort_by_key(|(end, _)| *end);
                report.with_labels(labels.into_iter().enumerate().map(|(order, (_, label))| label.with_order(order as i32)))
            }

            DiagnosticKind::Error(ErrorKind::ObligationError(
                ObligationError::EscapingReference { function, borrows },
            )) => {
                let mut labels = Vec::new();
                let mut owner_labels = std::collections::HashSet::new();

                for borrowed in borrows {
                    if let Some(location) = borrowed.owner_start {
                        if owner_labels.insert((
                            borrowed.owner.clone(),
                            location.lo,
                            location.hi,
                            false,
                        )) {
                            labels.push((
                                location.hi,
                                Label::new((path.clone(), location.lo..location.hi))
                                    .with_message(format!("'{}'s lifetime starts here",borrowed.owner))
                                    .with_color(Color::Fixed(71)),
                            ));
                        }
                    }

                    if let Some(location) = borrowed.owner_end {
                        if owner_labels.insert((
                            borrowed.owner.clone(),
                            location.lo,
                            location.hi,
                            true,
                        )) {
                            labels.push((
                                location.hi,
                                Label::new((path.clone(), location.lo..location.hi))
                                    .with_message(format!(
                                        "'{}'s lifetime ends here and does not outlive the function scope",
                                        borrowed.owner
                                    ))
                                    .with_color(Color::Fixed(71)),
                            ));
                        }
                    }
                }

                let mut owners: Vec<_> =
                    borrows.iter().map(|borrow| borrow.owner.as_str()).collect();

                owners.sort_unstable();
                owners.dedup();

                let message = if owners.is_empty() {
                    format!("returned reference would outlive the function scope and become dangling")
                } else {
                    let owners = owners
                        .iter()
                        .map(|owner| format!("'{owner}'"))
                        .collect::<Vec<_>>()
                        .join(" or ");
                    
                    format!("returned reference to {owners} would outlive the function scope and become dangling")
                };

                labels.push((
                    self.loc.hi,
                    Label::new((path, self.loc.lo..self.loc.hi))
                        .with_message(message)
                        .with_color(Color::Fixed(3)),
                ));

                labels.sort_by_key(|(end, _)| {
                    source.as_bytes()[..end.saturating_sub(1).min(source.len())]
                        .iter()
                        .filter(|&&byte| byte == b'\n')
                        .count()
                });

                report.with_labels(
                    labels
                        .into_iter()
                        .enumerate()
                        .map(|(order, (_, label))| label.with_order(order as i32)),
                )
            }

            DiagnosticKind::Error(ErrorKind::ObligationError(
                ObligationError::UnavailableValue {
                    name,
                    transfers,
                    moves,
                    drops,
                    initializations,
                    ..
                },
            ))
            | DiagnosticKind::Info(HBCRuntimeInstrumentationInfoKind::PossiblyUnavailableValue {
                name, transfers, moves, drops, initializations,
            }) => {
                let mut labels = Vec::new();
                for dropped in drops {
                    labels.push((
                        dropped.location.hi,
                        Label::new((path.clone(), dropped.location.lo..dropped.location.hi))
                            .with_message(format!("'{}' is dropped here", dropped.name))
                            .with_color(Color::Fixed(71)),
                    ));
                }

                for site in initializations {
                    let message = if site.definite {
                        format!("'{name}' has been initialized")
                    } else {
                        format!("'{name}' might have been initialized")
                    };

                    labels.push((
                        site.location.hi,
                        Label::new((path.clone(), site.location.lo..site.location.hi))
                            .with_message(message)
                            .with_color(Color::Fixed(71)),
                    ));
                }

                for moved in moves {
                    labels.push((
                        moved.source.hi,
                        Label::new((path.clone(), moved.source.lo..moved.source.hi))
                            .with_message(format!("moved from '{}'", moved.name))
                            .with_color(Color::Fixed(71)),
                    ));

                    if let Some((destination, location)) = &moved.destination {
                        labels.push((
                            location.hi,
                            Label::new((path.clone(), location.lo..location.hi))
                                .with_message(format!("to '{destination}'"))
                                .with_color(Color::Fixed(71)),
                        ));
                    }
                }

                for transfer in transfers {
                    labels.push((
                        transfer.location.hi,
                        Label::new((path.clone(), transfer.location.lo..transfer.location.hi))
                            .with_message(format!(
                                "move from '{}' to '{}'",
                                transfer.from, transfer.to
                            ))
                            .with_color(Color::Fixed(71)),
                    ));
                }

                labels.push((
                    self.loc.hi,
                    Label::new((path, self.loc.lo..self.loc.hi))
                        .with_message(&self.msg)
                        .with_color(Color::Fixed(3)),
                ));

                labels.sort_by_key(|(end, _)| {
                    let line = source.as_bytes()[..end.saturating_sub(1).min(source.len())]
                        .iter()
                        .filter(|&&byte| byte == b'\n')
                        .count();
                    (!drops.is_empty() && *end != self.loc.hi, line)
                });

                report.with_labels(
                    labels
                        .into_iter()
                        .enumerate()
                        .map(|(order, (_, label))| label.with_order(order as i32)),
                )
            }

            DiagnosticKind::Error(ErrorKind::ObligationError(
                ObligationError::MoveWhileBorrowed {
                    origin,
                    borrowed,
                    borrow,
                    borrow_end,
                    ..
                }
                | ObligationError::BorrowConflict {
                    origin,
                    borrowed,
                    borrow,
                    borrow_end,
                    ..
                },
            )) => {
                let mut labels = Vec::new();
                if let Some(location) = borrow {
                    labels.push((
                        location.hi,
                        Label::new((path.clone(), location.lo..location.hi))
                            .with_message(format!("'{borrowed}' was borrowed here"))
                            .with_color(Color::Fixed(71)),
                    ));
                }

                if let Some(location) = borrow_end {
                    labels.push((
                        location.hi,
                        Label::new((path.clone(), location.lo..location.hi))
                            .with_message(format!("'{borrowed}' is borrowed until here"))
                            .with_color(Color::Fixed(71)),
                    ));
                }

                let message = match &self.kind {
                    DiagnosticKind::Error(ErrorKind::ObligationError(
                        ObligationError::MoveWhileBorrowed {
                            destination,
                            callee,
                            ..
                        },
                    )) => {
                        if let Some(callee) = callee {
                            format!(
                                "trying to move '{origin}' into '{callee}', but '{borrowed}' is still borrowed"
                            )
                        } else {
                            let target = destination
                                .as_ref()
                                .map(|name| format!(" to '{name}'"))
                                .unwrap_or_default();

                            format!(
                                "trying to move from '{origin}'{target}, but '{borrowed}' is still borrowed"
                            )
                        }
                    }
                    DiagnosticKind::Error(ErrorKind::ObligationError(
                        ObligationError::BorrowConflict { action, borrowed_mutably, .. },
                    )) => {
                        let qualifier = if *borrowed_mutably { "mutably " } else { "" };
                        format!("trying to {action} while '{borrowed}' is still {qualifier}borrowed")
                    }
                    _ => unreachable!(),
                };

                labels.push((
                    self.loc.hi,
                    Label::new((path, self.loc.lo..self.loc.hi))
                        .with_message(message)
                        .with_color(Color::Fixed(3)),
                ));

                // ariadne starts another source view when labels go backwards in line order.
                labels.sort_by_key(|(end, _)| *end);
                report.with_labels(labels.into_iter().map(|(_, label)| label))
            }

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
