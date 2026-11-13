use std::collections::HashMap;
use serde::Serialize;
use crate::datastructures::context::{
    Binding, Context, ModuleId, SymbolId, SymbolKind, SymbolKindState,
};
use crate::datastructures::ir::legacy::ast::{Expression, LocatedExpression, Location, NodeId, Operator};
use crate::utils::diagnostics::{
    Diagnostic, DiagnosticKind, ErrorKind, TypeError,
};
use std::path::PathBuf;

pub fn check(ctx: &mut Context, expression: &LocatedExpression, module: ModuleId) {
    // craft checker
    let mut checker = InitializationChecker {
        ctx,
        module,
        reassignments: HashMap::new(),
    };

    // check expression
    checker.expression(expression, &mut InitializationState::default());

    // add diagnostics to context
    let mut diagnostics: Vec<_> = checker.reassignments.into_values().collect();
    diagnostics.sort_by_key(|diagnostic| diagnostic.loc.lo);
    checker.ctx.modules[module.0]
        .diagnostics
        .extend(diagnostics);
}

#[derive(Clone)]
struct InitializationHistory {
    may_be_uninitialized: bool,
    sites: HashMap<NodeId, Location>,
}

#[derive(Clone, Default)]
struct InitializationState {
    variables: HashMap<SymbolId, InitializationHistory>,
}

#[derive(Debug, Clone, Serialize)]
pub struct VariableInitialization {
    pub location: Location,
    pub mod_path: PathBuf,
    pub definite: bool,
}

impl InitializationState {
    fn initialize(&mut self, symbol: SymbolId, node: NodeId, location: Location) {
        self.variables.insert(
            symbol,
            InitializationHistory {
                may_be_uninitialized: false,
                sites: HashMap::from([(node, location)]),
            },
        );
    }

    fn merge(&mut self, other: &Self) -> bool {
        let mut changed = false;

        for (symbol, incoming) in &other.variables {
            if let Some(history) = self.variables.get_mut(symbol) {
                if incoming.may_be_uninitialized && !history.may_be_uninitialized {
                    history.may_be_uninitialized = true;
                    changed = true;
                }

                for (node, location) in &incoming.sites {
                    changed |= history.sites.insert(*node, *location).is_none();
                }
            } else {
                self.variables.insert(*symbol, incoming.clone());
                changed = true;
            }
        }

        changed
    }
}

struct InitializationChecker<'a> {
    ctx: &'a mut Context,
    module: ModuleId,
    reassignments: HashMap<NodeId, Diagnostic>,
}

impl InitializationChecker<'_> {
    // histories retain the possible initialization sites on incoming paths
    // parameters and globals are already initialized
    // a move never permits another immutable write
    // the return value says whether execution can continue past this expression
    fn expression(&mut self, expr: &LocatedExpression, state: &mut InitializationState) -> bool {
        match &*expr.node {
            Expression::Literal(_) | Expression::Identifier(_) => (),
            Expression::Unsafe(inner) => return self.expression(inner, state),
            Expression::ListInitializer { init_elem, .. } => {
                return self.expression(init_elem, state);
            }
            Expression::List(elements) | Expression::Block(elements, _) => {
                for element in elements {
                    if !self.expression(element, state) {
                        return false;
                    }
                }
            }
            Expression::LocalVariable(variable) => {
                if let Some(value) = &variable.value {
                    if !self.expression(value, state) {
                        return false;
                    }
                }

                let symbol = self.ctx.name_resolution_data.declared_symbol_of[&expr.node_id];
                if variable.value.is_none() {
                    state.variables.insert(
                        symbol,
                        InitializationHistory {
                            may_be_uninitialized: true,
                            sites: HashMap::new(),
                        },
                    );
                } else {
                    state.initialize(symbol, expr.node_id, variable.name.location);
                }
            }
            Expression::Unary { operator, operand } => {
                if !self.expression(operand, state) {
                    return false;
                }

                match &operator.node {
                    Operator::Call(arguments) => {
                        for argument in arguments {
                            if !self.expression(argument, state) {
                                return false;
                            }
                        }
                    }
                    Operator::Subscript(index) => return self.expression(index, state),
                    _ => (),
                }
            }
            Expression::Binary {
                left,
                operator,
                right,
            } => {
                if !self.expression(left, state) {
                    return false;
                }

                if matches!(operator.node, Operator::LogicalAnd | Operator::LogicalOr) {
                    let mut right_state = state.clone();
                    if self.expression(right, &mut right_state) {
                        state.merge(&right_state);
                    }

                    return true;
                }

                if !self.expression(right, state) {
                    return false;
                }

                if matches!(operator.node, Operator::Assignment) {
                    let Some(Binding::Symbol(symbol)) = self
                        .ctx
                        .name_resolution_data
                        .node_bindings
                        .get(&left.node_id)
                    else {
                        return true;
                    };

                    let symbol = *symbol;
                    let SymbolKindState::Declared(SymbolKind::Variable { is_mut, .. }) =
                        self.ctx.symbols[symbol.0].symbol_kind
                    else {
                        return true;
                    };

                    let first_initialization =
                        state.variables.get(&symbol).is_some_and(|history| {
                            history.may_be_uninitialized && history.sites.is_empty()
                        });

                    if !is_mut && !first_initialization {
                        let variable = &self.ctx.symbols[symbol.0];
                        let name = variable.name.clone();
                        let mod_path = self.ctx.modules[self.module.0].source_path.clone();
                        let mut initializations =
                            if let Some(history) = state.variables.get(&symbol) {
                                history
                                    .sites
                                    .values()
                                    .map(|location| VariableInitialization {
                                        location: *location,
                                        mod_path: mod_path.clone(),
                                        definite: !history.may_be_uninitialized
                                            && history.sites.len() == 1,
                                    })
                                    .collect::<Vec<_>>()
                            } else {
                                vec![VariableInitialization {
                                    location: variable.location,
                                    mod_path: self.ctx.modules[variable.owning_module.0]
                                        .source_path
                                        .clone(),
                                    definite: true,
                                }]
                            };

                        initializations.sort_by_key(|site| site.location.lo);
                        self.reassignments.insert(
                            expr.node_id,
                            Diagnostic {
                                msg: format!("cannot assign to immutable variable '{name}'"),
                                loc: left.location,
                                mod_path,
                                kind: DiagnosticKind::Error(ErrorKind::TypeError(
                                    TypeError::ImmutableVariableReassignment {
                                        name,
                                        initializations,
                                    },
                                )),
                            },
                        );
                    } else {
                        state.initialize(symbol, expr.node_id, left.location);
                    }
                }
            }
            Expression::Conditional {
                conditional_branches,
                else_branch,
            } => {
                let mut remaining = state.clone();
                let mut exits = Vec::new();
                let mut reaches_else = true;

                for branch in conditional_branches {
                    if !self.expression(&branch.node.condition, &mut remaining) {
                        reaches_else = false;
                        break;
                    }

                    let mut branch_state = remaining.clone();
                    if self.expression(&branch.node.expression, &mut branch_state) {
                        exits.push(branch_state);
                    }
                }

                if reaches_else {
                    if let Some(otherwise) = else_branch {
                        if self.expression(otherwise, &mut remaining) {
                            exits.push(remaining);
                        }
                    } else {
                        exits.push(remaining);
                    }
                }

                let Some(mut merged) = exits.pop() else {
                    return false;
                };

                // a first write is legal only if no incoming path already initialized the variable
                for exit in exits {
                    merged.merge(&exit);
                }

                *state = merged;
            }
            Expression::Loop { condition, body } => {
                let mut head = state.clone();
                loop {
                    let mut iteration = head.clone();
                    if !self.expression(condition, &mut iteration) {
                        return false;
                    }
                    
                    let exit = iteration.clone();
                    let repeats = self.expression(body, &mut iteration);

                    if !repeats || !head.merge(&iteration) {
                        *state = exit;
                        break;
                    }
                }
            }
            Expression::Return(value) => {
                if let Some(value) = value {
                    self.expression(value, state);
                }

                return false;
            }
        }
        true
    }
}
