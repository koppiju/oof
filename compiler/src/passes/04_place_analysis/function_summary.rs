use std::collections::HashMap;

use crate::datastructures::context::{Context, ModuleState, SymbolId, Ty, TypeId};
use crate::datastructures::ir::oir::{
    ArgumentOrigin, CallArgument, CallResultEffect, ControlFlowPrimitive, FunctionOir,
    FunctionSummary, Operation, ReturnProvenance,
};
use crate::datastructures::ir::oir::place_tree::place::{PlacePath, Projection};
use crate::passes::resolver::VOID_TY_ID;

#[derive(Clone)]
enum PlaceProvenance {
    Origins(Vec<ArgumentOrigin>),
    Unknown,
}

type ProvenanceState = HashMap<PlacePath, PlaceProvenance>;

// --------------------------------------------------------
// FUNCTION SUMMARIES
// --------------------------------------------------------

pub fn summarize_return(
    return_type: TypeId,
    return_place: Option<&PlacePath>,
    parameter_places: &[PlacePath],
    parameter_types: &[TypeId],
    control_flow_graph: &[ControlFlowPrimitive],
    ctx: &Context,
) -> FunctionSummary {
    summarize_return_from_oir(
        return_type,
        return_place,
        parameter_places,
        parameter_types,
        control_flow_graph,
        &ctx.types,
    )
}

fn summarize_function(function: &FunctionOir, types: &[Ty]) -> FunctionSummary {
    let mut parameter_types: Vec<TypeId> = Vec::new();
    for place in &function.parameter_places {
        parameter_types.push(function.place_tree.place(place.base).ty);
    }

    summarize_return_from_oir(
        function.return_type,
        function.return_place.as_ref(),
        &function.parameter_places,
        &parameter_types,
        &function.control_flow_graph,
        types,
    )
}

fn summarize_return_from_oir(
    return_type: TypeId,
    return_place: Option<&PlacePath>,
    parameter_places: &[PlacePath],
    parameter_types: &[TypeId],
    control_flow_graph: &[ControlFlowPrimitive],
    types: &[Ty],
) -> FunctionSummary {
    // void functions do not have a return provenance
    if return_type.0 == VOID_TY_ID {
        return FunctionSummary {
            return_provenance: None,
        };
    }

    // values which are not references are owned by the caller
    let Ty::Reference { is_mut, .. } = &types[return_type.0] else {
        return FunctionSummary {
            return_provenance: Some(ReturnProvenance::Owned),
        };
    };

    let is_mut = *is_mut;
    let Some(return_place) = return_place else {
        return FunctionSummary {
            return_provenance: Some(ReturnProvenance::UnknownBorrow { is_mut }),
        };
    };

    // find all reference parameters
    let mut reference_parameters: Vec<(PlacePath, usize)> = Vec::new();
    for (param_i, (place, ty)) in parameter_places.iter().zip(parameter_types).enumerate() {
        if matches!(types[ty.0], Ty::Reference{..}) {
            reference_parameters.push((place.clone(), param_i));
        }
    }

    // each reference parameter initially points to its corresponding argument
    let mut initial_state = ProvenanceState::new();
    for (place, param_i) in &reference_parameters {
        initial_state.insert(
            place.clone(),
            PlaceProvenance::Origins(vec![ArgumentOrigin {
                argument: *param_i,
                projections: Vec::new(),
            }]),
        );
    }

    // follow all paths through the function and collect the states at each return
    let mut return_states: Vec<ProvenanceState> = Vec::new();
    analyze_control_flow(
        control_flow_graph,
        vec![initial_state],
        &reference_parameters,
        &mut return_states,
    );

    let mut possible_origins: Vec<ArgumentOrigin> = Vec::new();
    let mut has_unknown_origin = return_states.is_empty();
    for state in return_states {
        match state.get(return_place) {
            Some(PlaceProvenance::Origins(origins)) if !origins.is_empty() => {
                for origin in origins {
                    if !possible_origins.contains(origin) {
                        possible_origins.push(origin.clone());
                    }
                }
            }
            _ => has_unknown_origin = true,
        }
    }

    let return_provenance = if has_unknown_origin || possible_origins.is_empty() {
        ReturnProvenance::UnknownBorrow { is_mut }
    } else {
        ReturnProvenance::Borrowed {
            possible_origins,
            is_mut,
        }
    };

    FunctionSummary {
        return_provenance: Some(return_provenance),
    }
}

// --------------------------------------------------------
// RETURN PROVENANCE ANALYSIS
// --------------------------------------------------------

fn analyze_control_flow(
    primitives: &[ControlFlowPrimitive],
    mut states: Vec<ProvenanceState>,
    reference_parameters: &[(PlacePath, usize)],
    return_states: &mut Vec<ProvenanceState>,
) -> Vec<ProvenanceState> {
    for primitive in primitives {
        let mut next_states: Vec<ProvenanceState> = Vec::new();

        for state in states {
            next_states.extend(analyze_control_flow_primitive(
                primitive,
                state,
                reference_parameters,
                return_states,
            ));
        }

        states = next_states;
        if states.is_empty() {
            break;
        }
    }

    states
}

fn analyze_control_flow_primitive(
    primitive: &ControlFlowPrimitive,
    mut state: ProvenanceState,
    reference_parameters: &[(PlacePath, usize)],
    return_states: &mut Vec<ProvenanceState>,
) -> Vec<ProvenanceState> {
    match primitive {
        ControlFlowPrimitive::Loop { body } => {
            let mut states = vec![state.clone()];
            states.extend(analyze_control_flow(
                std::slice::from_ref(body.as_ref()),
                vec![state],
                reference_parameters,
                return_states,
            ));
            states
        }
        ControlFlowPrimitive::Condition { branches } => {
            let mut branch_states: Vec<ProvenanceState> = Vec::new();
            for branch in branches {
                branch_states.extend(analyze_control_flow(
                    std::slice::from_ref(branch),
                    vec![state.clone()],
                    reference_parameters,
                    return_states,
                ));
            }

            branch_states
        }
        ControlFlowPrimitive::Block { facts } => {
            analyze_control_flow(facts, vec![state], reference_parameters, return_states)
        }
        ControlFlowPrimitive::Call { result, .. } => {
            if let Some(result) = result {
                let provenance = match &result.effect {
                    CallResultEffect::Borrowed {
                        possible_origins, ..
                    } => provenance_from_places(possible_origins, &state, reference_parameters),
                    CallResultEffect::UnknownBorrow { .. } | CallResultEffect::Unresolved => {
                        PlaceProvenance::Unknown
                    }
                    CallResultEffect::Owned => return vec![state],
                };
                state.insert(result.place.clone(), provenance);
            }

            vec![state]
        }
        ControlFlowPrimitive::Return { .. } => {
            return_states.push(state);
            vec![]
        }
        ControlFlowPrimitive::Operation(operation) => {
            match &operation.operation {
                Operation::Move {
                    from: Some(from),
                    to: Some(to),
                } => {
                    let provenance = provenance_from_path(from, &state, reference_parameters);
                    state.remove(from);
                    state.insert(to.clone(), provenance);
                }
                Operation::Copy {
                    from: Some(from),
                    to: Some(to),
                } => {
                    let provenance = provenance_from_path(from, &state, reference_parameters);
                    state.insert(to.clone(), provenance);
                }
                Operation::Borrow {
                    from: Some(from),
                    to: Some(to),
                    ..
                } => {
                    let provenance = provenance_from_borrow(from, &state, reference_parameters);
                    let is_reference_parameter = reference_parameters
                        .iter()
                        .any(|(parameter, _)| parameter == to);

                    if !is_reference_parameter || !matches!(provenance, PlaceProvenance::Unknown) {
                        state.insert(to.clone(), provenance);
                    }
                }
                _ => {}
            }

            vec![state]
        }
    }
}

fn provenance_from_path(
    path: &PlacePath,
    state: &ProvenanceState,
    reference_parameters: &[(PlacePath, usize)],
) -> PlaceProvenance {
    if let Some(provenance) = state.get(path) {
        return provenance.clone();
    }

    if let Some(origin) = origin_from_parameter_projection(path, reference_parameters) {
        return PlaceProvenance::Origins(vec![origin]);
    }

    PlaceProvenance::Unknown
}

fn provenance_from_borrow(
    path: &PlacePath,
    state: &ProvenanceState,
    reference_parameters: &[(PlacePath, usize)],
) -> PlaceProvenance {
    if let Some(index) = path
        .projections
        .iter()
        .position(|p| *p == Projection::Deref)
    {
        let reference = PlacePath {
            base: path.base,
            projections: path.projections[..index].to_vec(),
        };

        if let Some(PlaceProvenance::Origins(origins)) = state.get(&reference) {
            let mut origins = origins.clone();
            for origin in &mut origins {
                origin.projections.extend_from_slice(&path.projections[index + 1..]);
            }
            
            return PlaceProvenance::Origins(origins);
        }
    }

    if let Some(origin) = origin_from_parameter_projection(path, reference_parameters) {
        return PlaceProvenance::Origins(vec![origin]);
    }

    provenance_from_path(path, state, reference_parameters)
}

fn origin_from_parameter_projection(
    path: &PlacePath,
    reference_parameters: &[(PlacePath, usize)],
) -> Option<ArgumentOrigin> {
    let mut argument: Option<usize> = None;
    for (parameter, param_i) in reference_parameters {
        if parameter.base == path.base {
            argument = Some(*param_i);
            break;
        }
    }

    let Some(argument) = argument else {
        return None;
    };

    if path.projections.is_empty() {
        return Some(ArgumentOrigin {
            argument,
            projections: Vec::new(),
        });
    }

    if !matches!(path.projections.first(), Some(Projection::Deref)) {
        return None;
    }

    Some(ArgumentOrigin {
        argument,
        projections: path.projections[1..].to_vec(),
    })
}

fn provenance_from_places(
    places: &[PlacePath],
    state: &ProvenanceState,
    reference_parameters: &[(PlacePath, usize)],
) -> PlaceProvenance {
    let mut origins: Vec<ArgumentOrigin> = Vec::new();
    for place in places {
        let PlaceProvenance::Origins(place_origins) =
            provenance_from_path(place, state, reference_parameters)
        else {
            return PlaceProvenance::Unknown;
        };

        for origin in place_origins {
            if !origins.contains(&origin) {
                origins.push(origin);
            }
        }
    }

    PlaceProvenance::Origins(origins)
}

// --------------------------------------------------------
// CALL RESULTS
// --------------------------------------------------------

pub fn resolve_call_results(ctx: &mut Context) {
    let mut function_count = 0;
    for module in &ctx.modules {
        if let ModuleState::AstAndOir(_, oir) = &module.state {
            function_count += oir.functions.len();
        }
    }

    let types = ctx.types.clone();

    // summaries can depend on summaries of functions called by them
    for _ in 0..=function_count {
        let summaries = collect_summaries(ctx);
        resolve_calls_in_functions(ctx, &summaries);

        let mut changed = false;
        for module in &mut ctx.modules {
            let ModuleState::AstAndOir(_, oir) = &mut module.state else {
                continue;
            };
            for function in &mut oir.functions {
                let summary = summarize_function(function, &types);
                changed |= summary != function.summary;
                function.summary = summary;
            }
        }
        if !changed {
            break;
        }
    }

    // update every call with the final summaries
    let summaries = collect_summaries(ctx);
    resolve_calls_in_functions(ctx, &summaries);
}

fn collect_summaries(ctx: &Context) -> HashMap<SymbolId, FunctionSummary> {
    let mut summaries: HashMap<SymbolId, FunctionSummary> = HashMap::new();

    // synthesized constructors have no OIR body to summarize
    for constructor in ctx.constructor_symbols.values() {
        summaries.insert(*constructor, FunctionSummary {
            return_provenance: Some(ReturnProvenance::Owned),
        });
    }

    for module in &ctx.modules {
        let ModuleState::AstAndOir(_, oir) = &module.state else {
            continue;
        };

        for function in &oir.functions {
            summaries.insert(function.symbol, function.summary.clone());
        }
    }

    summaries
}

fn resolve_calls_in_functions(ctx: &mut Context, summaries: &HashMap<SymbolId, FunctionSummary>) {
    for module in &mut ctx.modules {
        let ModuleState::AstAndOir(_, oir) = &mut module.state else {
            continue;
        };

        for function in &mut oir.functions {
            resolve_calls(
                &mut function.control_flow_graph,
                summaries,
                &mut HashMap::new(),
            );
        }
    }
}

fn resolve_calls(
    primitives: &mut [ControlFlowPrimitive],
    summaries: &HashMap<SymbolId, FunctionSummary>,
    known_results: &mut HashMap<PlacePath, CallResultEffect>,
) {
    for primitive in primitives {
        match primitive {
            ControlFlowPrimitive::Loop { body } => resolve_calls(
                std::slice::from_mut(body.as_mut()),
                summaries,
                known_results,
            ),
            ControlFlowPrimitive::Condition { branches } => {
                resolve_calls(branches, summaries, known_results)
            }
            ControlFlowPrimitive::Block { facts } => resolve_calls(facts, summaries, known_results),
            ControlFlowPrimitive::Call {
                callee,
                arguments,
                result,
                ..
            } => {
                let Some(result) = result else {
                    continue;
                };
                let Some(summary) = summaries.get(&callee.symbol) else {
                    result.effect = CallResultEffect::Unresolved;
                    continue;
                };

                result.effect = call_result_from_summary(summary, arguments, known_results);
                known_results.insert(result.place.clone(), result.effect.clone());
            }
            ControlFlowPrimitive::Return { .. } | ControlFlowPrimitive::Operation(_) => {}
        }
    }
}

fn call_result_from_summary(
    summary: &FunctionSummary,
    arguments: &[CallArgument],
    known_results: &HashMap<PlacePath, CallResultEffect>,
) -> CallResultEffect {
    match &summary.return_provenance {
        None => CallResultEffect::Unresolved,
        Some(ReturnProvenance::Owned) => CallResultEffect::Owned,
        Some(ReturnProvenance::UnknownBorrow { is_mut }) => {
            CallResultEffect::UnknownBorrow { is_mut: *is_mut }
        }
        Some(ReturnProvenance::Borrowed {
            possible_origins,
            is_mut,
        }) => {
            let mut result_origins: Vec<PlacePath> = Vec::new();

            for origin in possible_origins {
                let argument_places = match arguments.get(origin.argument) {
                    Some(CallArgument::Borrow { from, .. }) => vec![from.clone()],
                    Some(CallArgument::Copy(Some(from))) => match known_results.get(from) {
                        Some(CallResultEffect::Borrowed {
                            possible_origins, ..
                        }) => possible_origins.clone(),
                        Some(CallResultEffect::UnknownBorrow { .. })
                        | Some(CallResultEffect::Unresolved) => {
                            return CallResultEffect::UnknownBorrow { is_mut: *is_mut };
                        }
                        _ => vec![from.clone()],
                    },
                    _ => return CallResultEffect::UnknownBorrow { is_mut: *is_mut },
                };

                for mut place in argument_places {
                    place.projections.extend(origin.projections.clone());
                    if !result_origins.contains(&place) {
                        result_origins.push(place);
                    }
                }
            }

            if result_origins.is_empty() {
                CallResultEffect::UnknownBorrow { is_mut: *is_mut }
            } else {
                CallResultEffect::Borrowed {
                    possible_origins: result_origins,
                    is_mut: *is_mut,
                }
            }
        }
    }
}
