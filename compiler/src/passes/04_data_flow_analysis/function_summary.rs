use std::collections::HashMap;

use crate::datastructures::context::context::{Context, Ty, TypeId};
use crate::datastructures::ir::oir::{
    ArgumentOrigin, CallResultEffect, ControlFlowPrimitive, FunctionSummary, Operation,
    ReturnProvenance,
};
use crate::datastructures::place_tree::place::{PlacePath, Projection};
use crate::passes::resolver::VOID_TY_ID;

#[derive(Clone)]
enum AbstractProvenance {
    Origins(Vec<ArgumentOrigin>),
    Unknown,
}

type ProvenanceState = HashMap<PlacePath, AbstractProvenance>;

pub(super) fn summarize_return(
    return_type: TypeId,
    return_place: Option<&PlacePath>,
    parameter_places: &[PlacePath],
    parameter_types: &[TypeId],
    control_flow_graph: &[ControlFlowPrimitive],
    ctx: &Context,
) -> FunctionSummary {
    summarize(
        return_type,
        return_place,
        parameter_places,
        parameter_types,
        control_flow_graph,
        &ctx.types,
    )
}

fn summarize(
    return_type: TypeId,
    return_place: Option<&PlacePath>,
    parameter_places: &[PlacePath],
    parameter_types: &[TypeId],
    control_flow_graph: &[ControlFlowPrimitive],
    types: &[Ty],
) -> FunctionSummary {
    if return_type.0 == VOID_TY_ID {
        return FunctionSummary {
            return_provenance: None,
        };
    }
    if !matches!(types[return_type.0], Ty::Reference(_)) {
        return FunctionSummary {
            return_provenance: Some(ReturnProvenance::Owned),
        };
    }
    let Some(return_place) = return_place else {
        return unknown_borrow_summary();
    };

    let reference_parameters = parameter_places
        .iter()
        .zip(parameter_types)
        .enumerate()
        .filter_map(|(index, (place, ty))| {
            matches!(types[ty.0], Ty::Reference(_)).then_some((place.clone(), index))
        })
        .collect::<Vec<_>>();
    let state = reference_parameters
        .iter()
        .map(|(place, argument)| {
            (
                place.clone(),
                AbstractProvenance::Origins(vec![ArgumentOrigin {
                    argument: *argument,
                    projections: vec![],
                }]),
            )
        })
        .collect::<ProvenanceState>();

    let mut return_states = vec![];
    analyze_primitives(
        control_flow_graph,
        vec![state],
        &reference_parameters,
        &mut return_states,
    );
    let mut possible_origins = vec![];
    let mut has_unknown_origin = return_states.is_empty();
    for state in return_states {
        match state.get(return_place) {
            Some(AbstractProvenance::Origins(origins)) if !origins.is_empty() => {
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
        ReturnProvenance::UnknownBorrow { is_mut: false }
    } else {
        ReturnProvenance::Borrowed {
            possible_origins,
            is_mut: false,
        }
    };

    FunctionSummary {
        return_provenance: Some(return_provenance),
    }
}

fn analyze_primitives(
    primitives: &[ControlFlowPrimitive],
    mut states: Vec<ProvenanceState>,
    reference_parameters: &[(PlacePath, usize)],
    return_states: &mut Vec<ProvenanceState>,
) -> Vec<ProvenanceState> {
    for primitive in primitives {
        let mut next_states = vec![];
        for state in states {
            next_states.extend(analyze_primitive(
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

fn analyze_primitive(
    primitive: &ControlFlowPrimitive,
    mut state: ProvenanceState,
    reference_parameters: &[(PlacePath, usize)],
    return_states: &mut Vec<ProvenanceState>,
) -> Vec<ProvenanceState> {
    match primitive {
        ControlFlowPrimitive::Loop { body } => {
            let mut states = vec![state.clone()];
            states.extend(analyze_primitives(
                std::slice::from_ref(body.as_ref()),
                vec![state],
                reference_parameters,
                return_states,
            ));
            states
        }
        ControlFlowPrimitive::Condition { branches } => branches
            .iter()
            .flat_map(|branch| {
                analyze_primitives(
                    std::slice::from_ref(branch),
                    vec![state.clone()],
                    reference_parameters,
                    return_states,
                )
            })
            .collect(),
        ControlFlowPrimitive::Block { facts } => {
            analyze_primitives(facts, vec![state], reference_parameters, return_states)
        }
        ControlFlowPrimitive::Call { result, .. } => {
            if let Some(result) = result {
                let provenance = match &result.effect {
                    CallResultEffect::Borrowed {
                        possible_origins, ..
                    } => origins_from_places(possible_origins, &state, reference_parameters),
                    CallResultEffect::UnknownBorrow { .. } | CallResultEffect::Unresolved => {
                        AbstractProvenance::Unknown
                    }
                    CallResultEffect::Owned => return vec![state],
                };
                state.insert(result.place.clone(), provenance);
            }
            vec![state]
        }
        ControlFlowPrimitive::Return => {
            return_states.push(state);
            vec![]
        }
        ControlFlowPrimitive::Operation(operation) => {
            match operation {
                Operation::Move {
                    from: Some(from),
                    to: Some(to),
                } => {
                    let provenance = provenance_from_path(from, &state, reference_parameters);
                    state.remove(from);
                    state.insert(to.clone(), provenance);
                }
                Operation::Borrow {
                    from: Some(from),
                    to: Some(to),
                    ..
                } => {
                    let provenance = provenance_from_borrow(from, &state, reference_parameters);
                    if !(reference_parameters
                        .iter()
                        .any(|(parameter, _)| parameter == to)
                        && matches!(provenance, AbstractProvenance::Unknown))
                    {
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
) -> AbstractProvenance {
    state.get(path).cloned().unwrap_or_else(|| {
        origins_from_parameter_projection(path, reference_parameters)
            .map(|origin| AbstractProvenance::Origins(vec![origin]))
            .unwrap_or(AbstractProvenance::Unknown)
    })
}

fn provenance_from_borrow(
    path: &PlacePath,
    state: &ProvenanceState,
    reference_parameters: &[(PlacePath, usize)],
) -> AbstractProvenance {
    origins_from_parameter_projection(path, reference_parameters)
        .map(|origin| AbstractProvenance::Origins(vec![origin]))
        .unwrap_or_else(|| provenance_from_path(path, state, reference_parameters))
}

fn origins_from_parameter_projection(
    path: &PlacePath,
    reference_parameters: &[(PlacePath, usize)],
) -> Option<ArgumentOrigin> {
    let (_, argument) = reference_parameters
        .iter()
        .find(|(parameter, _)| parameter.base == path.base)?;
    if path.projections.is_empty() {
        return Some(ArgumentOrigin {
            argument: *argument,
            projections: vec![],
        });
    }
    if !matches!(path.projections.first(), Some(Projection::Deref)) {
        return None;
    }

    Some(ArgumentOrigin {
        argument: *argument,
        projections: path.projections[1..].to_vec(),
    })
}

fn origins_from_places(
    places: &[PlacePath],
    state: &ProvenanceState,
    reference_parameters: &[(PlacePath, usize)],
) -> AbstractProvenance {
    let mut origins = vec![];
    for place in places {
        let AbstractProvenance::Origins(place_origins) =
            provenance_from_path(place, state, reference_parameters)
        else {
            return AbstractProvenance::Unknown;
        };
        for origin in place_origins {
            if !origins.contains(&origin) {
                origins.push(origin);
            }
        }
    }
    AbstractProvenance::Origins(origins)
}

fn unknown_borrow_summary() -> FunctionSummary {
    FunctionSummary {
        return_provenance: Some(ReturnProvenance::UnknownBorrow { is_mut: false }),
    }
}
