use std::collections::{HashMap, HashSet};

use crate::datastructures::ir::oir::{LocatedOperation, Operation};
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
    Unknown,
}

impl ReferenceTargets {
    pub fn none() -> ReferenceTargets {
        ReferenceTargets::Known(HashSet::new())
    }

    pub fn join(&self, other: &ReferenceTargets) -> ReferenceTargets {
        let (ReferenceTargets::Known(left), ReferenceTargets::Known(right)) = (self, other) else {
            return ReferenceTargets::Unknown;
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
                state.set_availability(to.clone(), Fact::DEFINITELY_TRUE);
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
            if let Some(to) = to {
                results.push(permission_obligation(tree, state, to, AccessKind::Write));
                state.set_availability(to.clone(), Fact::DEFINITELY_TRUE);
            }
            if let Some(loan) = tree.loan_created_at(located.id) {
                state.set_loan_activity(loan.id, Fact::DEFINITELY_TRUE);
            }
        }
        Operation::Drop { .. } => {}
    }

    results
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
