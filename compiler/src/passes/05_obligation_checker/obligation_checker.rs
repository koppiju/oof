use std::collections::{HashMap, HashSet};

use crate::datastructures::ir::ast::NodeId;
use crate::datastructures::ir::oir::{
    CallArgument, CallResult, CallResultEffect, ControlFlowPrimitive, FunctionOir,
    LocatedOperation, Operation, OperationId,
};
use crate::datastructures::place_tree::loan::LoanId;
use crate::datastructures::place_tree::place::{PlaceOverlap, PlacePath};
use crate::datastructures::place_tree::place_tree::PlaceTree;

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct Fact {
    may: bool,
    must: bool,
}

impl Fact {
    pub const DEFINITELY_FALSE: Fact = Fact {
        may: false,
        must: false,
    };

    pub const MAYBE: Fact = Fact {
        may: true,
        must: false,
    };

    pub const DEFINITELY_TRUE: Fact = Fact {
        may: true,
        must: true,
    };

    pub fn may(self) -> bool {
        self.may
    }

    pub fn must(self) -> bool {
        self.must
    }

    pub fn join(self, other: Fact) -> Fact {
        Fact {
            may: self.may || other.may,
            must: self.must && other.must,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ReferenceTargets {
    Known(HashSet<LoanId>),
    Unknown { mutable: bool },
}

impl ReferenceTargets {
    pub fn none() -> ReferenceTargets {
        ReferenceTargets::Known(HashSet::new())
    }

    pub fn join(&self, other: &ReferenceTargets) -> ReferenceTargets {
        let (ReferenceTargets::Known(left), ReferenceTargets::Known(right)) = (self, other) else {
            let mutable = match (self, other) {
                (ReferenceTargets::Unknown { mutable }, ReferenceTargets::Known(_))
                | (ReferenceTargets::Known(_), ReferenceTargets::Unknown { mutable }) => *mutable,
                (
                    ReferenceTargets::Unknown { mutable: left },
                    ReferenceTargets::Unknown { mutable: right },
                ) => *left || *right,
                _ => unreachable!(),
            };
            return ReferenceTargets::Unknown { mutable };
        };

        let mut joined = left.clone();
        for loan in right {
            joined.insert(*loan);
        }

        ReferenceTargets::Known(joined)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AnalysisState {
    availability: HashMap<PlacePath, Fact>,
    active_loans: HashMap<LoanId, Fact>,
    reference_targets: HashMap<PlacePath, ReferenceTargets>,
}

impl AnalysisState {
    pub fn new() -> AnalysisState {
        AnalysisState {
            availability: HashMap::new(),
            active_loans: HashMap::new(),
            reference_targets: HashMap::new(),
        }
    }

    pub fn availability(&self, path: &PlacePath) -> Fact {
        match self.availability.get(path) {
            Some(fact) => *fact,
            None => Fact::DEFINITELY_FALSE,
        }
    }

    pub fn set_availability(&mut self, path: PlacePath, fact: Fact) {
        self.availability.insert(path, fact);
    }

    pub fn loan_activity(&self, loan: LoanId) -> Fact {
        match self.active_loans.get(&loan) {
            Some(fact) => *fact,
            None => Fact::DEFINITELY_FALSE,
        }
    }

    pub fn set_loan_activity(&mut self, loan: LoanId, fact: Fact) {
        self.active_loans.insert(loan, fact);
    }

    pub fn reference_targets(&self, path: &PlacePath) -> ReferenceTargets {
        match self.reference_targets.get(path) {
            Some(targets) => targets.clone(),
            None => ReferenceTargets::none(),
        }
    }

    pub fn set_reference_targets(&mut self, path: PlacePath, targets: ReferenceTargets) {
        self.reference_targets.insert(path, targets);
    }

    fn replace_reference_targets(&mut self, path: PlacePath, targets: ReferenceTargets) {
        let old_targets = self.reference_targets(&path);
        self.reference_targets.insert(path, targets);

        let ReferenceTargets::Known(old_loans) = old_targets else {
            return;
        };
        for loan in old_loans {
            if !self.has_live_reference_to(loan) {
                self.set_loan_activity(loan, Fact::DEFINITELY_FALSE);
            }
        }
    }

    fn remove_reference_targets(&mut self, path: &PlacePath) {
        self.replace_reference_targets(path.clone(), ReferenceTargets::none());
    }

    fn has_live_reference_to(&self, loan: LoanId) -> bool {
        for (path, targets) in &self.reference_targets {
            if !self.availability(path).may() {
                continue;
            }

            match targets {
                ReferenceTargets::Known(loans) => {
                    if loans.contains(&loan) {
                        return true;
                    }
                }
                ReferenceTargets::Unknown { .. } => return true,
            }
        }

        false
    }

    pub fn join(&self, other: &AnalysisState) -> AnalysisState {
        let mut joined = AnalysisState::new();

        for (path, left) in &self.availability {
            let right = other.availability(path);
            joined.set_availability(path.clone(), left.join(right));
        }

        for (path, right) in &other.availability {
            if !self.availability.contains_key(path) {
                joined.set_availability(path.clone(), Fact::DEFINITELY_FALSE.join(*right));
            }
        }

        for (loan, left) in &self.active_loans {
            let right = other.loan_activity(*loan);
            joined.set_loan_activity(*loan, left.join(right));
        }

        for (loan, right) in &other.active_loans {
            if !self.active_loans.contains_key(loan) {
                joined.set_loan_activity(*loan, Fact::DEFINITELY_FALSE.join(*right));
            }
        }

        for (path, left) in &self.reference_targets {
            let right = other.reference_targets(path);
            joined.set_reference_targets(path.clone(), left.join(&right));
        }

        for (path, right) in &other.reference_targets {
            if !self.reference_targets.contains_key(path) {
                joined.set_reference_targets(path.clone(), ReferenceTargets::none().join(right));
            }
        }

        joined
    }
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum ObligationKind {
    Available,
    Permission,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum Verdict {
    ProvenSafe,
    ProvenUnsafe,
    RequiresRuntimeCheck,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ObligationResult {
    pub kind: ObligationKind,
    pub path: PlacePath,
    pub verdict: Verdict,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedOperation {
    pub id: OperationId,
    pub source: NodeId,
    pub obligations: Vec<ObligationResult>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ControlFlowAnalysis {
    pub exit_state: Option<AnalysisState>,
    pub operations: Vec<CheckedOperation>,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
enum AccessKind {
    Read,
    Write,
}

pub fn apply_operation(
    tree: &PlaceTree,
    state: &mut AnalysisState,
    located: &LocatedOperation,
) -> Vec<ObligationResult> {
    let mut results = Vec::new();

    match &located.operation {
        Operation::Read { from } => {
            if let Some(from) = from {
                results.push(availability_obligation(state, from));
                results.push(permission_obligation(tree, state, from, AccessKind::Read));
            }
        }
        Operation::Write { to } => {
            if let Some(to) = to {
                results.push(permission_obligation(tree, state, to, AccessKind::Write));
                state.remove_reference_targets(to);
                state.set_availability(to.clone(), Fact::DEFINITELY_TRUE);
            }
        }
        Operation::Move { from, to } => {
            if let Some(from) = from {
                results.push(availability_obligation(state, from));
                results.push(permission_obligation(tree, state, from, AccessKind::Write));
                state.set_availability(from.clone(), Fact::DEFINITELY_FALSE);
            }
            if let Some(to) = to {
                results.push(permission_obligation(tree, state, to, AccessKind::Write));
                state.remove_reference_targets(to);
                state.set_availability(to.clone(), Fact::DEFINITELY_TRUE);
            }
        }
        Operation::Copy { from, to } => {
            let targets = match from {
                Some(from) => {
                    results.push(availability_obligation(state, from));
                    results.push(permission_obligation(tree, state, from, AccessKind::Read));
                    state.reference_targets(from)
                }
                None => ReferenceTargets::none(),
            };

            if let Some(to) = to {
                results.push(permission_obligation(tree, state, to, AccessKind::Write));
                state.set_availability(to.clone(), Fact::DEFINITELY_TRUE);
                state.replace_reference_targets(to.clone(), targets);
            }
        }
        Operation::Borrow { from, to, is_mut } => {
            if let Some(from) = from {
                results.push(availability_obligation(state, from));
                let access = if *is_mut {
                    AccessKind::Write
                } else {
                    AccessKind::Read
                };
                results.push(permission_obligation(tree, state, from, access));
            }
            let loan = tree.loan_created_at(located.id);
            if let Some(to) = to {
                results.push(permission_obligation(tree, state, to, AccessKind::Write));
                state.set_availability(to.clone(), Fact::DEFINITELY_TRUE);
                let targets = match loan {
                    Some(loan) => {
                        let mut loans = HashSet::new();
                        loans.insert(loan.id);
                        ReferenceTargets::Known(loans)
                    }
                    None => ReferenceTargets::Unknown { mutable: *is_mut },
                };
                state.replace_reference_targets(to.clone(), targets);
            }
            if let Some(loan) = loan {
                state.set_loan_activity(loan.id, Fact::DEFINITELY_TRUE);
            }
        }
        Operation::Drop { from } => {
            if let Some(from) = from {
                results.push(availability_obligation(state, from));
                results.push(permission_obligation(tree, state, from, AccessKind::Write));
                state.set_availability(from.clone(), Fact::DEFINITELY_FALSE);
                state.remove_reference_targets(from);
            }
        }
    }

    results
}

pub fn discover_loans(function: &mut FunctionOir) {
    let mut borrows = Vec::new();
    collect_loans(&function.control_flow_graph, &mut borrows);

    for (operation, origin, destination, mutable) in borrows {
        if function
            .place_tree
            .loan_created_at_from(operation, &origin)
            .is_some()
        {
            continue;
        }

        let lifetime = function.place_tree.place(destination.base).lifetime;
        function
            .place_tree
            .loan(operation, origin, destination, lifetime, mutable);
    }
}

pub fn analyze_function(function: &mut FunctionOir) -> ControlFlowAnalysis {
    discover_loans(function);

    let mut initial_state = AnalysisState::new();
    for parameter in &function.parameter_places {
        initial_state.set_availability(parameter.clone(), Fact::DEFINITELY_TRUE);
    }

    // reference parameters start with a synthetic loan from their external
    // referent. that external place is available on function entry.
    for loan in function.place_tree.loans() {
        for parameter in &function.parameter_places {
            if loan.destination == *parameter {
                initial_state.set_availability(loan.origin.clone(), Fact::DEFINITELY_TRUE);
                break;
            }
        }
    }

    analyze_control_flow(
        &function.place_tree,
        &function.control_flow_graph,
        initial_state,
    )
}

pub fn analyze_control_flow(
    tree: &PlaceTree,
    primitives: &[ControlFlowPrimitive],
    mut state: AnalysisState,
) -> ControlFlowAnalysis {
    let mut operations = Vec::new();

    for primitive in primitives {
        match primitive {
            ControlFlowPrimitive::Operation(located) => {
                let obligations = apply_operation(tree, &mut state, located);
                operations.push(CheckedOperation {
                    id: located.id,
                    source: located.source,
                    obligations,
                });
            }
            ControlFlowPrimitive::Block { facts } => {
                let analysis = analyze_control_flow(tree, facts, state);
                operations.extend(analysis.operations);
                let Some(exit_state) = analysis.exit_state else {
                    return ControlFlowAnalysis {
                        exit_state: None,
                        operations,
                    };
                };
                state = exit_state;
            }
            ControlFlowPrimitive::Condition { branches } => {
                let mut joined_state: Option<AnalysisState> = None;

                for branch in branches {
                    let analysis =
                        analyze_control_flow(tree, std::slice::from_ref(branch), state.clone());
                    operations.extend(analysis.operations);

                    if let Some(branch_state) = analysis.exit_state {
                        joined_state = match joined_state {
                            Some(previous) => Some(previous.join(&branch_state)),
                            None => Some(branch_state),
                        };
                    }
                }

                let Some(condition_state) = joined_state else {
                    return ControlFlowAnalysis {
                        exit_state: None,
                        operations,
                    };
                };
                state = condition_state;
            }
            ControlFlowPrimitive::Loop { body } => {
                let analysis = analyze_loop(tree, body, state);
                operations.extend(analysis.operations);
                state = analysis
                    .exit_state
                    .expect("a loop always has its zero-iteration exit");
            }
            ControlFlowPrimitive::Call {
                id,
                source,
                arguments,
                result,
                ..
            } => {
                let obligations = apply_call(tree, &mut state, *id, arguments, result.as_ref());
                operations.push(CheckedOperation {
                    id: *id,
                    source: *source,
                    obligations,
                });
            }
            ControlFlowPrimitive::Return => {
                return ControlFlowAnalysis {
                    exit_state: None,
                    operations,
                };
            }
        }
    }

    ControlFlowAnalysis {
        exit_state: Some(state),
        operations,
    }
}

fn analyze_loop(
    tree: &PlaceTree,
    body: &ControlFlowPrimitive,
    entry_state: AnalysisState,
) -> ControlFlowAnalysis {
    let mut header_state = entry_state.clone();

    loop {
        let analysis = analyze_control_flow(tree, std::slice::from_ref(body), header_state.clone());
        let next_header = match analysis.exit_state {
            Some(body_exit) => entry_state.join(&body_exit),
            None => entry_state.clone(),
        };

        if next_header == header_state {
            break;
        }
        header_state = next_header;
    }

    // analyze once at the fixed point.
    let analysis = analyze_control_flow(tree, std::slice::from_ref(body), header_state.clone());

    ControlFlowAnalysis {
        exit_state: Some(header_state),
        operations: analysis.operations,
    }
}

fn collect_loans(
    primitives: &[ControlFlowPrimitive],
    borrows: &mut Vec<(OperationId, PlacePath, PlacePath, bool)>,
) {
    for primitive in primitives {
        match primitive {
            ControlFlowPrimitive::Loop { body } => {
                collect_loans(std::slice::from_ref(body.as_ref()), borrows);
            }
            ControlFlowPrimitive::Condition { branches } => collect_loans(branches, borrows),
            ControlFlowPrimitive::Block { facts } => collect_loans(facts, borrows),
            ControlFlowPrimitive::Operation(located) => {
                if let Operation::Borrow {
                    from: Some(from),
                    to: Some(to),
                    is_mut,
                } = &located.operation
                {
                    borrows.push((located.id, from.clone(), to.clone(), *is_mut));
                }
            }
            ControlFlowPrimitive::Call {
                id,
                result:
                    Some(CallResult {
                        place,
                        effect:
                            CallResultEffect::Borrowed {
                                possible_origins,
                                is_mut,
                            },
                    }),
                ..
            } => {
                for origin in possible_origins {
                    borrows.push((*id, origin.clone(), place.clone(), *is_mut));
                }
            }
            ControlFlowPrimitive::Call { .. } | ControlFlowPrimitive::Return => {}
        }
    }
}

fn apply_call(
    tree: &PlaceTree,
    state: &mut AnalysisState,
    id: OperationId,
    arguments: &[CallArgument],
    result: Option<&CallResult>,
) -> Vec<ObligationResult> {
    let mut obligations = Vec::new();

    for argument in arguments {
        match argument {
            CallArgument::Value(Some(from)) => {
                obligations.push(availability_obligation(state, from));
                obligations.push(permission_obligation(tree, state, from, AccessKind::Read));
            }
            CallArgument::Value(None) => {}
            CallArgument::Borrow { from, is_mut } => {
                obligations.push(availability_obligation(state, from));
                let access = if *is_mut {
                    AccessKind::Write
                } else {
                    AccessKind::Read
                };
                obligations.push(permission_obligation(tree, state, from, access));
            }
        }
    }

    let Some(result) = result else {
        return obligations;
    };

    state.set_availability(result.place.clone(), Fact::DEFINITELY_TRUE);
    match &result.effect {
        CallResultEffect::Owned => {
            state.replace_reference_targets(result.place.clone(), ReferenceTargets::none());
        }
        CallResultEffect::Borrowed {
            possible_origins,
            is_mut,
        } => {
            let mut targets = HashSet::new();
            let mut unknown_mutability = None;
            let candidate_activity = if possible_origins.len() == 1 {
                Fact::DEFINITELY_TRUE
            } else {
                Fact::MAYBE
            };

            for origin in possible_origins {
                match state.reference_targets(origin) {
                    ReferenceTargets::Known(existing) if !existing.is_empty() => {
                        for loan in existing {
                            targets.insert(loan);
                        }
                    }
                    ReferenceTargets::Known(_) => {
                        if let Some(loan) = tree.loan_created_at_from(id, origin) {
                            targets.insert(loan.id);
                            state.set_loan_activity(loan.id, candidate_activity);
                        } else {
                            unknown_mutability = Some(*is_mut);
                        }
                    }
                    ReferenceTargets::Unknown { mutable } => {
                        unknown_mutability = Some(mutable || *is_mut);
                    }
                }
            }

            let reference_targets = match unknown_mutability {
                Some(mutable) => ReferenceTargets::Unknown { mutable },
                None if targets.is_empty() => ReferenceTargets::Unknown { mutable: *is_mut },
                None => ReferenceTargets::Known(targets),
            };
            state.replace_reference_targets(result.place.clone(), reference_targets);
        }
        CallResultEffect::UnknownBorrow { is_mut } => {
            state.replace_reference_targets(
                result.place.clone(),
                ReferenceTargets::Unknown { mutable: *is_mut },
            );
        }
        CallResultEffect::Unresolved => {
            state.replace_reference_targets(
                result.place.clone(),
                ReferenceTargets::Unknown { mutable: true },
            );
        }
    }

    obligations
}

fn availability_obligation(state: &AnalysisState, path: &PlacePath) -> ObligationResult {
    let fact = state.availability(path);
    let verdict = if fact.must() {
        Verdict::ProvenSafe
    } else if fact.may() {
        Verdict::RequiresRuntimeCheck
    } else {
        Verdict::ProvenUnsafe
    };

    ObligationResult {
        kind: ObligationKind::Available,
        path: path.clone(),
        verdict,
    }
}

fn permission_obligation(
    tree: &PlaceTree,
    state: &AnalysisState,
    path: &PlacePath,
    access: AccessKind,
) -> ObligationResult {
    let mut verdict = Verdict::ProvenSafe;

    for (reference, targets) in &state.reference_targets {
        let ReferenceTargets::Unknown { mutable } = targets else {
            continue;
        };
        if !state.availability(reference).may() {
            continue;
        }
        if access == AccessKind::Read && !mutable {
            continue;
        }
        verdict = Verdict::RequiresRuntimeCheck;
        break;
    }

    for loan in tree.loans() {
        let activity = state.loan_activity(loan.id);
        if !activity.may() {
            continue;
        }
        if access == AccessKind::Read && !loan.mutable {
            continue;
        }

        let overlap = tree.do_places_overlap(path, &loan.origin);
        if overlap == PlaceOverlap::DefinitelyNot {
            continue;
        }

        if activity.must() && overlap == PlaceOverlap::Definitely {
            verdict = Verdict::ProvenUnsafe;
            break;
        }

        verdict = Verdict::RequiresRuntimeCheck;
    }

    ObligationResult {
        kind: ObligationKind::Permission,
        path: path.clone(),
        verdict,
    }
}
