use std::collections::{HashMap, HashSet};

use crate::datastructures::context::{Context, ModuleState, ScopeId, SymbolId, Ty};
use crate::datastructures::ir::legacy::ast::{
    Expression, FunctionDefinition, Item, LocatedExpression, Location, ModuleAst, NodeId, Operator,
};
use crate::utils::fmt::oir;
use crate::datastructures::ir::legacy::oir::{
    CallArgument, CallResult, CallResultEffect, ControlFlowPrimitive, FunctionOir,
    LocatedOperation, Operation, OperationId, RuntimeCheck, RuntimeCheckKind,
};
use crate::datastructures::ir::legacy::oir::place_tree::loan::{Loan, LoanId};
use crate::datastructures::ir::legacy::oir::place_tree::place::{Index, NodeOrEos, PointInTime, PlaceOverlap, PlacePath, Projection};
use crate::datastructures::ir::legacy::oir::place_tree::place_tree::PlaceTree;
use crate::utils::diagnostics::{
    Diagnostic, DiagnosticKind, DropLocation, ErrorKind, InitializationLocation, EscapingBorrow, MoveLocation,
    OwnershipTransfer, ObligationError, HBCRuntimeInstrumentationInfoKind, RuntimeBorrowLocation,
    RuntimePermissionBorrow
};
use std::path::PathBuf;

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

fn contains_place(parent: &PlacePath, child: &PlacePath) -> bool {
    parent.base == child.base
        && !parent
            .projections
            .contains(&Projection::Index(Index::Dynamic))
        && child.projections.starts_with(&parent.projections)
        && !child.projections[parent.projections.len()..].contains(&Projection::Deref)
}

fn may_overlap_place(left: &PlacePath, right: &PlacePath) -> bool {
    if left.base != right.base {
        return false;
    }

    for (left, right) in left.projections.iter().zip(&right.projections) {
        if left != right
            && !matches!(
                (left, right),
                (Projection::Index(Index::Dynamic), Projection::Index(_))
                    | (Projection::Index(_), Projection::Index(Index::Dynamic))
            )
        {
            return false;
        }
    }

    let common = left.projections.len().min(right.projections.len());

    !left.projections[common..].contains(&Projection::Deref)
        && !right.projections[common..].contains(&Projection::Deref)
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub enum UnavailableCause {
    Uninitialized,
    Moved {
        operation: OperationId,
        source: Option<NodeId>,
        path: PlacePath,
    },
    Transferred {
        operation: OperationId,
        from: PlacePath,
        to: PlacePath,
        affected: PlacePath,
    },
    Dropped {
        source: NodeId,
        scope: Option<ScopeId>,
        path: PlacePath,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AnalysisState {
    availability: HashMap<PlacePath, Fact>,
    unavailable_causes: HashMap<PlacePath, HashSet<UnavailableCause>>,
    initializations: HashMap<PlacePath, HashMap<OperationId, Fact>>,
    active_loans: HashMap<LoanId, Fact>,
    // captured at loan creation: reassigning a reference does not retarget a reborrow.
    loan_outlives_function: HashMap<LoanId, Fact>,
    loan_owners: HashMap<LoanId, HashSet<PlacePath>>,
    loan_ancestors: HashMap<LoanId, HashSet<LoanId>>,
    reference_targets: HashMap<PlacePath, ReferenceTargets>,
}

impl AnalysisState {
    pub fn new() -> AnalysisState {
        AnalysisState {
            availability: HashMap::new(),
            unavailable_causes: HashMap::new(),
            initializations: HashMap::new(),
            active_loans: HashMap::new(),
            loan_outlives_function: HashMap::new(),
            loan_owners: HashMap::new(),
            loan_ancestors: HashMap::new(),
            reference_targets: HashMap::new(),
        }
    }

    fn inherited_availability(&self, path: &PlacePath) -> Fact {
        self.availability
            .iter()
            .filter(|(parent, _)| contains_place(parent, path))
            .max_by_key(|(parent, _)| parent.projections.len())
            .map(|(_, fact)| *fact)
            .unwrap_or(Fact::DEFINITELY_FALSE)
    }

    pub fn availability(&self, path: &PlacePath) -> Fact {
        let mut available = self.inherited_availability(path);
        let mut descendants = Fact::DEFINITELY_TRUE;

        for (other, fact) in &self.availability {
            if contains_place(other, path) {
                continue;
            }

            if contains_place(path, other) {
                // reading an aggregate requires all of its tracked subplaces.
                descendants.may &= fact.may;
                descendants.must &= fact.must;
            } else if may_overlap_place(path, other) {
                // a dynamic index may select either this element or another one
                available.may |= fact.may;
                available.must &= fact.must;
            }
        }

        Fact {
            may: available.may && descendants.may,
            must: available.must && descendants.must,
        }
    }

    pub fn set_availability(&mut self, path: PlacePath, mut fact: Fact) {
        let dynamic = path
            .projections
            .contains(&Projection::Index(Index::Dynamic));

        if dynamic {
            // a write through an unknown index cannot initialize the whole array
            if fact.may {
                fact = self.availability(&path).join(fact);
            }

            for (other, previous) in &mut self.availability {
                if !contains_place(other, &path) && may_overlap_place(&path, other) {
                    *previous = previous.join(fact);
                }
            }
        } else {
            // replacing a slot clears its subplaces, including an old pointee.
            self.unavailable_causes.retain(|other, _| {
                !(other.base == path.base && other.projections.starts_with(&path.projections))
            });

            self.availability.retain(|other, _| {
                !(other.base == path.base && other.projections.starts_with(&path.projections))
            });
        }

        self.availability.insert(path, fact);
    }

    fn initializations(&self, path: &PlacePath) -> HashMap<OperationId, Fact> {
        self.initializations
            .iter()
            .filter(|(parent, _)| contains_place(parent, path))
            .max_by_key(|(parent, _)| parent.projections.len())
            .map(|(_, sites)| sites.clone())
            .unwrap_or_default()
    }

    fn initialize(&mut self, path: PlacePath, operation: OperationId) {
        self.set_availability(path.clone(), Fact::DEFINITELY_TRUE);
        if !path
            .projections
            .contains(&Projection::Index(Index::Dynamic))
        {
            self.initializations.retain(|other, _| {
                !(other.base == path.base && other.projections.starts_with(&path.projections))
            });
        }

        self.initializations
            .insert(path, HashMap::from([(operation, Fact::DEFINITELY_TRUE)]));
    }

    fn unavailable_causes(&self, path: &PlacePath) -> HashSet<UnavailableCause> {
        let mut causes = HashSet::new();
        let inherited = self
            .availability
            .iter()
            .filter(|(parent, _)| contains_place(parent, path))
            .max_by_key(|(parent, _)| parent.projections.len());

        match inherited {
            Some((parent, fact)) if !fact.must() => {
                causes.extend(
                    self.unavailable_causes
                        .get(parent)
                        .cloned()
                        .unwrap_or_else(|| HashSet::from([UnavailableCause::Uninitialized])),
                );
            }
            None => {
                causes.insert(UnavailableCause::Uninitialized);
            }
            _ => {}
        }

        for (child, fact) in &self.availability {
            if child != path && contains_place(path, child) && !fact.must() {
                causes.extend(
                    self.unavailable_causes
                        .get(child)
                        .cloned()
                        .unwrap_or_else(|| HashSet::from([UnavailableCause::Uninitialized])),
                );
            }
        }

        causes
    }

    fn invalidate(&mut self, path: &PlacePath, cause: UnavailableCause) {
        // an invalid second move must not replace the location of the first move.
        let causes = if self.availability(path).must() {
            HashSet::from([cause])
        } else {
            let mut causes = self.unavailable_causes(path);
            if self.availability(path).may() {
                causes.insert(cause);
            }

            causes
        };

        self.set_availability(path.clone(), Fact::DEFINITELY_FALSE);
        self.unavailable_causes.insert(path.clone(), causes);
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

    fn end_scope(&mut self, tree: &PlaceTree, scope: ScopeId, source: NodeId) {
        let locals: HashSet<_> = self
            .availability
            .keys()
            .filter(|path| {
                let end = tree.place(path.base).lifetime.hi;
                end.scope == scope
                    && matches!(end.node, NodeOrEos::EndOfScope)
                    && !tree.is_external(path.base)
            })
            .map(|path| path.base)
            .collect();

        for base in locals {
            let path = PlacePath { base, projections: vec![] };
            self.invalidate(
                &path,
                UnavailableCause::Dropped {
                    source,
                    scope: Some(scope),
                    path: path.clone(),
                },
            );
        }

        for loan in tree.loans() {
            if !self.has_live_reference_to(loan.id) {
                self.set_loan_activity(loan.id, Fact::DEFINITELY_FALSE);
            }
        }
    }

    pub fn join(&self, other: &AnalysisState) -> AnalysisState {
        let mut joined = AnalysisState::new();

        for path in self.availability.keys().chain(other.availability.keys()) {
            let left = self
                .availability
                .get(path)
                .copied()
                .unwrap_or_else(|| self.inherited_availability(path));

            let right = other
                .availability
                .get(path)
                .copied()
                .unwrap_or_else(|| other.inherited_availability(path));

            joined.availability.insert(path.clone(), left.join(right));
            let mut causes = HashSet::new();

            if !left.must() {
                causes.extend(self.unavailable_causes(path));
            }

            if !right.must() {
                causes.extend(other.unavailable_causes(path));
            }

            if !causes.is_empty() {
                joined.unavailable_causes.insert(path.clone(), causes);
            }
        }

        for path in self
            .initializations
            .keys()
            .chain(other.initializations.keys())
        {
            let left = self.initializations(path);
            let right = other.initializations(path);
            let mut sites = HashMap::new();

            for operation in left.keys().chain(right.keys()) {
                let left = left
                    .get(operation)
                    .copied()
                    .unwrap_or(Fact::DEFINITELY_FALSE);

                let right = right
                    .get(operation)
                    .copied()
                    .unwrap_or(Fact::DEFINITELY_FALSE);

                sites.insert(*operation, left.join(right));
            }

            joined.initializations.insert(path.clone(), sites);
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

        for (loan, owners) in self.loan_owners.iter().chain(&other.loan_owners) {
            joined
                .loan_owners
                .entry(*loan)
                .or_default()
                .extend(owners.iter().cloned());
        }

        for (loan, ancestors) in self.loan_ancestors.iter().chain(&other.loan_ancestors) {
            joined
                .loan_ancestors
                .entry(*loan)
                .or_default()
                .extend(ancestors.iter().copied());
        }

        // a loan absent from one branch contributes no possible referent there
        for (loan, left) in &self.loan_outlives_function {
            let fact = match other.loan_outlives_function.get(loan) {
                Some(right) => left.join(*right),
                None => *left,
            };

            joined.loan_outlives_function.insert(*loan, fact);
        }

        for (loan, right) in &other.loan_outlives_function {
            joined.loan_outlives_function.entry(*loan).or_insert(*right);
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
    Lifetime,
    Available,
    Permission,
    Bounds,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Verdict {
    ProvenSafe,
    EscapingReference(HashMap<LoanId, HashSet<PlacePath>>),
    Unavailable {
        causes: HashSet<UnavailableCause>,
        partially_moved: bool,
        initializations: HashMap<OperationId, Fact>,
    },
    BorrowConflict {
        loan: LoanId,
        access: AccessKind,
    },
    MoveWhileBorrowed {
        loan: LoanId,
        destination: Option<PlacePath>,
        callee: Option<String>,
    },
    RuntimeMoveWhileBorrowed {
        loans: Vec<LoanId>,
        destination: Option<PlacePath>,
        callee: Option<String>,
    },
    RuntimeUnavailable {
        causes: HashSet<UnavailableCause>,
        initializations: HashMap<OperationId, Fact>,
    },
    RuntimeEscapingReference(HashMap<LoanId, HashSet<PlacePath>>),
    RuntimePermission {
        action: String,
        loans: HashMap<LoanId, bool>,
        unknown_references: HashSet<PlacePath>,
    },
    BoundsViolation { index: i128, length: usize },
    RuntimeBounds { index: NodeId, length: usize },
    RequiresRuntimeCheck,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ObligationResult {
    pub kind: ObligationKind,
    pub path: PlacePath,
    pub verdict: Verdict,
    pub source: Option<NodeId>,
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
pub enum AccessKind {
    Read,
    Write,
    Move,
    Borrow,
    BorrowMut,
}

impl AccessKind {
    fn allowed_through_reference(self, mutable: bool) -> bool {
        match self {
            Self::Read | Self::Borrow => true,
            Self::Write | Self::BorrowMut => mutable,
            Self::Move => false,
        }
    }
}

pub fn check(ctx: &mut Context) {
    let mut analyses = HashMap::new();
    let mut invalid_lifetime_dependencies = HashSet::new();
    for module in &mut ctx.modules {
        let ModuleState::AstAndOir(_, oir) = &mut module.state else {
            continue;
        };

        for function in &mut oir.functions {
            let analysis = analyze_function(function, &ctx.types);
            if analysis
                .operations
                .iter()
                .flat_map(|operation| &operation.obligations)
                .any(|obligation| matches!(obligation.verdict, Verdict::EscapingReference(_)))
            {
                invalid_lifetime_dependencies.insert(function.symbol);
            }

            analyses.insert(function.symbol, analysis);
        }
    }

    loop {
        let previous_count = invalid_lifetime_dependencies.len();

        for module in &ctx.modules {
            let ModuleState::AstAndOir(_, oir) = &module.state else {
                continue;
            };

            for function in &oir.functions {
                if calls_invalid_function(
                    &function.control_flow_graph,
                    &invalid_lifetime_dependencies,
                ) {
                    invalid_lifetime_dependencies.insert(function.symbol);
                }
            }
        }

        if previous_count == invalid_lifetime_dependencies.len() {
            break;
        }
    }

    for module in &mut ctx.modules {
        let ModuleState::AstAndOir(ast, oir) = &mut module.state else {
            continue;
        };

        let mut source_locations: HashMap<NodeId, Location> = HashMap::new();
        let mut move_destinations = HashMap::new();
        collect_source_locations(ast, &mut source_locations, &mut move_destinations);

        let scope_ends: HashMap<ScopeId, Location> = ctx
            .scope_map
            .iter()
            .filter_map(|(node, scope)| {
                source_locations.get(node).map(|location| {
                    (
                        *scope,
                        Location {
                            lo: location.hi.saturating_sub(1),
                            hi: location.hi,
                        },
                    )
                })
            })
            .collect();

        let mut function_ends = HashMap::new();
        for item in &ast.items {
            let functions = match &item.node {
                Item::GlobalFunction(function) => std::slice::from_ref(function),
                Item::Extern(functions) => functions.as_slice(),
                _ => continue,
            };

            for function in functions {
                if let Some(body) = &function.node.body {
                    function_ends.insert(
                        function.node.name.node.as_str(),
                        Location {
                            lo: body.location.hi.saturating_sub(1),
                            hi: body.location.hi,
                        },
                    );
                }
            }
        }

        let mut diagnostics = Vec::new();
        for function in &mut oir.functions {
            let analysis = analyses
                .remove(&function.symbol)
                .expect("function was analyzed");
            
            // no need to emit runtime-annotation warnings for functions 
            // that are already invalid due to lifetime violations
            if !invalid_lifetime_dependencies.contains(&function.symbol) {
                diagnostics.extend(annotate_runtime_checks(
                    &mut function.control_flow_graph,
                    &analysis.operations,
                    &source_locations,
                    &module.source_path,
                    &move_destinations,
                    &function.place_tree,
                    &scope_ends,
                    function_ends.get(function.name.as_str()).copied(),
                ));
            }

            let operation_sources: HashMap<OperationId, NodeId> = analysis
                .operations
                .iter()
                .map(|operation| (operation.id, operation.source))
                .collect();

            for operation in analysis.operations {
                for obligation in operation.obligations {
                    let (verdict_msg, error) = match obligation.verdict {
                        Verdict::BoundsViolation { index, length } => {
                            let array =
                                oir::format_source_path(&function.place_tree, &obligation.path);

                            let declaration = match function
                                .place_tree
                                .place(obligation.path.base)
                                .lifetime
                                .lo
                                .node
                            {
                                NodeOrEos::Node(node) => source_locations.get(&node).copied(),
                                NodeOrEos::EndOfScope => None,
                            };

                            (
                                format!("index {index} is outside the bounds of '{array}'"),
                                ObligationError::IndexOutOfBounds {
                                    array,
                                    length,
                                    declaration,
                                },
                            )
                        }
                        Verdict::EscapingReference(origins) => {
                            let tree = &function.place_tree;
                            let mut borrows = Vec::new();

                            for (id, owners) in origins {
                                let loan = &tree.loans()[id.0];
                                let borrow = operation_sources
                                    .get(&loan.created_at)
                                    .and_then(|node| source_locations.get(node))
                                    .copied();
                                
                                for owner in owners {
                                    let place = tree.place(owner.base);
                                    let owner_start = match place.lifetime.lo.node {
                                        NodeOrEos::Node(node) => {
                                            source_locations.get(&node).copied()
                                        }
                                        NodeOrEos::EndOfScope => None,
                                    };

                                    let owner_end = borrow_end_location(
                                        place.lifetime.hi,
                                        &source_locations,
                                        &scope_ends,
                                        function_ends.get(function.name.as_str()).copied(),
                                    );

                                    borrows.push(EscapingBorrow {
                                        borrowed: oir::format_source_path(tree, &loan.origin),
                                        owner: oir::format_source_path(tree, &owner),
                                        borrow,
                                        owner_start,
                                        owner_end,
                                    });
                                }
                            }

                            borrows.sort_by_key(|borrow| {
                                (
                                    borrow.borrow.map(|location| location.lo),
                                    borrow.owner.clone(),
                                )
                            });

                            (
                                String::from("returned reference outlives its owner"),
                                ObligationError::EscapingReference {
                                    function: function.name.clone(),
                                    borrows,
                                },
                            )
                        }
                        Verdict::Unavailable {
                            causes,
                            partially_moved,
                            initializations,
                        } => {
                            let tree = &function.place_tree;
                            let name = oir::format_source_path(tree, &obligation.path);
                            let declaration =
                                match tree.place(obligation.path.base).lifetime.lo.node {
                                    NodeOrEos::Node(node) => source_locations.get(&node).copied(),
                                    NodeOrEos::EndOfScope => None,
                                };

                            let mut initialization_locations: Vec<_> = initializations
                                .iter()
                                .filter_map(|(operation, fact)| {
                                    let node = operation_sources.get(operation)?;
                                    Some(InitializationLocation {
                                        location: *source_locations.get(node)?,
                                        definite: fact.must(),
                                    })
                                })
                                .collect();

                            initialization_locations
                                .sort_by_key(|site| (site.location.lo, site.location.hi));

                            initialization_locations
                                .dedup_by_key(|site| (site.location.lo, site.location.hi));

                            let mut moves: Vec<_> = causes
                                .iter()
                                .filter_map(|cause| {
                                    let UnavailableCause::Moved {
                                        operation: id,
                                        source,
                                        path,
                                    } = cause
                                    else {
                                        return None;
                                    };

                                    let node =
                                        source.as_ref().or_else(|| operation_sources.get(id))?;

                                    Some(MoveLocation {
                                        name: oir::format_source_path(tree, path),
                                        source: *source_locations.get(node)?,
                                        destination: move_destinations.get(node).cloned(),
                                    })
                                })
                                .collect();

                            moves.sort_by_key(|location| (location.source.lo, location.source.hi));
                            moves.dedup_by_key(|location| (location.source.lo, location.source.hi));

                            let mut transfers: Vec<_> = causes
                                .iter()
                                .filter_map(|cause| {
                                    let UnavailableCause::Transferred {
                                        operation,
                                        from,
                                        to,
                                        affected,
                                    } = cause
                                    else {
                                        return None;
                                    };

                                    let node = operation_sources.get(operation)?;
                                    Some(OwnershipTransfer {
                                        location: *source_locations.get(node)?,
                                        from: oir::format_source_path(tree, from),
                                        to: oir::format_source_path(tree, to),
                                        affected: oir::format_source_path(tree, affected),
                                    })
                                })
                                .collect();

                            transfers.sort_by_key(|transfer| {
                                (transfer.location.lo, transfer.location.hi)
                            });

                            let uninitialized = causes.contains(&UnavailableCause::Uninitialized);
                            let drops = drop_locations(&causes, tree, &source_locations, &scope_ends);
                            let dropped = causes.iter().any(|cause| {
                                matches!(cause, UnavailableCause::Dropped { .. })
                            });
                            
                            let message = if uninitialized && moves.is_empty() && !dropped {
                                format!("'{name}' is used here but has never been initialized")
                            } else if !uninitialized && !moves.is_empty() && !dropped {
                                if partially_moved {
                                    format!("use of '{name}' while partially moved")
                                } else {
                                    format!("use after move")
                                }
                            } else if dropped && !uninitialized && moves.is_empty() {
                                format!("'{name}' is used here after it's pointee has been dropped")
                            } else {
                                let mut reasons = Vec::new();

                                if uninitialized {
                                    reasons.push("has never been initialized");
                                }

                                if !moves.is_empty() {
                                    reasons.push("has been moved from");
                                }

                                if dropped {
                                    reasons.push("has been dropped");
                                }

                                format!("'{name}' is used here but {}", reasons.join(" or "))
                            };

                            (
                                message,
                                ObligationError::UnavailableValue {
                                    name,
                                    declaration_name: tree.place(obligation.path.base).name.clone(),
                                    transfers,
                                    declaration,
                                    moves,
                                    drops,
                                    initializations: if uninitialized {
                                        initialization_locations
                                    } else {
                                        Vec::new()
                                    },
                                },
                            )
                        }
                        Verdict::BorrowConflict { loan, access } => {
                            let tree = &function.place_tree;
                            let loan = &tree.loans()[loan.0];
                            let declaration =
                                match tree.place(obligation.path.base).lifetime.lo.node {
                                    NodeOrEos::Node(node) => source_locations.get(&node).copied(),
                                    NodeOrEos::EndOfScope => None,
                                };

                            let borrow = borrow_start_location(
                                loan,
                                operation_sources.get(&loan.created_at).copied(),
                                &source_locations,
                            );

                            let action = match access {
                                AccessKind::Read => "read",
                                AccessKind::Write => "write",
                                AccessKind::Move => "move",
                                AccessKind::Borrow => "borrow",
                                AccessKind::BorrowMut => "borrow mutably",
                            };

                            (
                                format!("{action} while borrowed"),
                                ObligationError::BorrowConflict {
                                    origin: oir::format_source_path(tree, &obligation.path),
                                    borrowed: oir::format_source_path(tree, &loan.origin),
                                    action: action.to_owned(),
                                    borrowed_mutably: loan.mutable,
                                    declaration,
                                    borrow,
                                    borrow_end: borrow_end_location(
                                        loan.lifetime.hi,
                                        &source_locations,
                                        &scope_ends,
                                        function_ends.get(function.name.as_str()).copied(),
                                    ),
                                },
                            )
                        }
                        Verdict::MoveWhileBorrowed {
                            loan,
                            destination,
                            callee,
                        } => {
                            let tree = &function.place_tree;
                            let loan = &tree.loans()[loan.0];
                            let declaration =
                                match tree.place(obligation.path.base).lifetime.lo.node {
                                    NodeOrEos::Node(node) => source_locations.get(&node).copied(),
                                    NodeOrEos::EndOfScope => None,
                                };

                            let borrow = borrow_start_location(
                                loan,
                                operation_sources.get(&loan.created_at).copied(),
                                &source_locations,
                            );

                            (
                                String::from("move while borrowed"),
                                ObligationError::MoveWhileBorrowed {
                                    callee,
                                    origin: oir::format_source_path(tree, &obligation.path),
                                    borrowed: oir::format_source_path(tree, &loan.origin),
                                    destination: destination
                                        .as_ref()
                                        .map(|path| oir::format_source_path(tree, path)),
                                    declaration,
                                    borrow,
                                    borrow_end: borrow_end_location(
                                        loan.lifetime.hi,
                                        &source_locations,
                                        &scope_ends,
                                        function_ends.get(function.name.as_str()).copied(),
                                    ),
                                },
                            )
                        }
                        Verdict::ProvenSafe | Verdict::RequiresRuntimeCheck | Verdict::RuntimeMoveWhileBorrowed { .. } | Verdict::RuntimeEscapingReference(_) | Verdict::RuntimeUnavailable { .. } | Verdict::RuntimePermission { .. } | Verdict::RuntimeBounds { .. } => continue,
                    };

                    let location = match source_locations
                        .get(&obligation.source.unwrap_or(operation.source))
                    {
                        Some(location) => *location,
                        None => Location { lo: 0, hi: 0 },
                    };

                    // println!("{:#?}", obligation);

                    diagnostics.push(Diagnostic {
                        msg: verdict_msg.to_owned(),
                        loc: location,
                        mod_path: module.source_path.clone(),
                        kind: DiagnosticKind::Error(ErrorKind::ObligationError(error)),
                    });
                }
            }
        }

        module.diagnostics.extend(diagnostics);
    }
}

fn calls_invalid_function(
    primitives: &[ControlFlowPrimitive],
    invalid: &HashSet<SymbolId>,
) -> bool {
    primitives.iter().any(|primitive| match primitive {
        ControlFlowPrimitive::Call { callee, .. } => invalid.contains(&callee.symbol),
        ControlFlowPrimitive::Loop { body } => {
            calls_invalid_function(std::slice::from_ref(body), invalid)
        }
        ControlFlowPrimitive::Condition { branches } => calls_invalid_function(branches, invalid),
        ControlFlowPrimitive::Block { facts } => calls_invalid_function(facts, invalid),
        _ => false,
    })
}

fn drop_locations(
    causes: &HashSet<UnavailableCause>,
    tree: &PlaceTree,
    source_locations: &HashMap<NodeId, Location>,
    scope_ends: &HashMap<ScopeId, Location>,
) -> Vec<DropLocation> {
    let mut drops: Vec<_> = causes
        .iter()
        .filter_map(|cause| {
            let UnavailableCause::Dropped { source, scope, path } = cause else {
                return None;
            };

            let location = if let Some(scope) = scope {
                scope_ends.get(scope).copied().or_else(|| {
                    let location = source_locations.get(source)?;
                    Some(Location {
                        lo: location.hi.saturating_sub(1),
                        hi: location.hi,
                    })
                })?
            } else {
                *source_locations.get(source)?
            };

            Some(DropLocation {
                name: oir::format_source_path(tree, path),
                location,
            })
        })
        .collect();

    drops.sort_by(|left, right| {
        (left.location.lo, left.location.hi, &left.name)
            .cmp(&(right.location.lo, right.location.hi, &right.name))
    });

    drops.dedup_by(|left, right| {
        left.location.lo == right.location.lo
            && left.location.hi == right.location.hi
            && left.name == right.name
    });

    drops
}

fn borrow_start_location(
    loan: &Loan,
    operation_source: Option<NodeId>,
    source_locations: &HashMap<NodeId, Location>,
) -> Option<Location> {
    let source = operation_source.or_else(|| match loan.lifetime.lo.node {
        NodeOrEos::Node(node) => Some(node),
        NodeOrEos::EndOfScope => None,
    })?;
    source_locations.get(&source).copied()
}

fn borrow_end_location(
    end: PointInTime,
    source_locations: &HashMap<NodeId, Location>,
    scope_ends: &HashMap<ScopeId, Location>,
    function_end: Option<Location>,
) -> Option<Location> {
    match end.node {
        NodeOrEos::Node(node) => source_locations.get(&node).copied(),
        NodeOrEos::EndOfScope => scope_ends.get(&end.scope).copied().or(function_end),
    }
}

pub fn apply_operation(
    tree: &PlaceTree,
    state: &mut AnalysisState,
    located: &LocatedOperation,
) -> Vec<ObligationResult> {
    let mut results = Vec::new();

    match &located.operation {
        Operation::EndScope { scope } => state.end_scope(tree, *scope, located.source),
        Operation::BoundsCheck {
            array,
            index,
            length,
            constant,
        } => {
            let verdict = match constant {
                Some(value) if usize::try_from(*value).is_ok_and(|value| value < *length) => {
                    Verdict::ProvenSafe
                }
                Some(value) => Verdict::BoundsViolation {
                    index: *value,
                    length: *length,
                },
                None => Verdict::RuntimeBounds {
                    index: *index,
                    length: *length,
                },
            };

            results.push(ObligationResult {
                kind: ObligationKind::Bounds,
                path: array.clone(),
                source: Some(*index),
                verdict,
            });
        }
        Operation::Allocate { to } => {
            if let Some(to) = to {
                results.push(permission_obligation(tree, state, to, AccessKind::Write));
                state.remove_reference_targets(to);
                state.initialize(to.clone(), located.id);

                let mut pointee = to.clone();
                pointee.projections.push(Projection::Deref);
                state.initialize(pointee, located.id);
            }
        }
        Operation::Read { from } => {
            if let Some(from) = from {
                results.push(availability_obligation(tree, state, from));
                results.push(permission_obligation(tree, state, from, AccessKind::Read));
            }
        }
        Operation::Write { to } => {
            if let Some(to) = to {
                results.push(permission_obligation(tree, state, to, AccessKind::Write));
                state.remove_reference_targets(to);
                state.initialize(to.clone(), located.id);
            }
        }
        Operation::Move { from, to } => {
            let targets = from
                .as_ref()
                .map(|from| state.reference_targets(from))
                .unwrap_or_else(ReferenceTargets::none);
            
            // capture subplace facts before invalidating the source or replacing the destinatin
            // this includes pointees and partially mved fields
            let mut transferred = Vec::new();
            let mut transferred_causes = Vec::new();

            if let (Some(from), Some(to)) = (from, to) {
                for (path, fact) in &state.availability {
                    if path.base == from.base
                        && path.projections.starts_with(&from.projections)
                        && path.projections.len() > from.projections.len()
                    {
                        let mut destination = to.clone();
                        destination
                            .projections
                            .extend_from_slice(&path.projections[from.projections.len()..]);

                        if let Some(causes) = state.unavailable_causes.get(path) {
                            let mut causes = causes.clone();
                            if causes
                                .iter()
                                .any(|cause| matches!(cause, UnavailableCause::Moved { .. }))
                            {
                                causes.insert(UnavailableCause::Transferred {
                                    operation: located.id,
                                    from: from.clone(),
                                    to: to.clone(),
                                    affected: destination.clone(),
                                });
                            }

                            transferred_causes.push((destination.clone(), causes));
                        }

                        transferred.push((destination, *fact));
                    }
                }
            }

            if let Some(from) = from {
                results.push(availability_obligation(tree, state, from));
                let mut permission = permission_obligation(tree, state, from, AccessKind::Move);

                if let Verdict::BorrowConflict { loan, .. } = permission.verdict {
                    permission.verdict = Verdict::MoveWhileBorrowed {
                        loan,
                        destination: to.clone(),
                        callee: None,
                    };
                } else {
                    describe_move_permission(&mut permission.verdict, tree, state, from, to.clone(), None);
                }

                results.push(permission);
                state.invalidate(
                    from,
                    UnavailableCause::Moved {
                        operation: located.id,
                        source: None,
                        path: from.clone(),
                    },
                );
            }
            if let Some(to) = to {
                results.push(permission_obligation(tree, state, to, AccessKind::Write));
                state.initialize(to.clone(), located.id);
                state.replace_reference_targets(to.clone(), targets);

                // insert the snapshot together so a parent can not erase a child's fact
                state.availability.extend(transferred);
                state.unavailable_causes.extend(transferred_causes);
            }
        }
        Operation::Copy { from, to } => {
            let targets = match from {
                Some(from) => {
                    results.push(availability_obligation(tree, state, from));
                    results.push(permission_obligation(tree, state, from, AccessKind::Read));
                    state.reference_targets(from)
                }
                None => ReferenceTargets::none(),
            };

            if let Some(to) = to {
                results.push(permission_obligation(tree, state, to, AccessKind::Write));
                state.initialize(to.clone(), located.id);
                state.replace_reference_targets(to.clone(), targets);
            }
        }
        Operation::Borrow { from, to, is_mut } => {
            if let Some(from) = from {
                results.push(availability_obligation(tree, state, from));

                let access = if *is_mut {
                    AccessKind::BorrowMut
                } else {
                    AccessKind::Borrow
                };

                results.push(permission_obligation(tree, state, from, access));
            }

            let loan = tree.loan_created_at(located.id);
            if let Some(loan) = loan {
                capture_loan_provenance(tree, state, loan);
            }

            if let Some(to) = to {
                results.push(permission_obligation(tree, state, to, AccessKind::Write));
                state.initialize(to.clone(), located.id);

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
                results.push(availability_obligation(tree, state, from));
                results.push(permission_obligation(tree, state, from, AccessKind::Write));
                state.invalidate(from, UnavailableCause::Dropped {
                    source: located.source,
                    scope: None,
                    path: from.clone(),
                });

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

pub fn analyze_function(function: &mut FunctionOir, types: &[Ty]) -> ControlFlowAnalysis {
    discover_loans(function);

    let mut initial_state = AnalysisState::new();
    // global initializers run before function entry
    for place in function
        .place_tree
        .global_places()
        .iter()
        .chain(&function.parameter_places)
    {
        initial_state.set_availability(place.clone(), Fact::DEFINITELY_TRUE);
        let mut ty = &types[function.place_tree.place(place.base).ty.0];
        let mut pointee = place.clone();

        // owning pointers enter with initialized pointees
        while let Ty::Pointer{base: target, is_mut: _} = ty {
            pointee.projections.push(Projection::Deref);
            initial_state.set_availability(pointee.clone(), Fact::DEFINITELY_TRUE);
            ty = target;
        }
    }

    // reference parameters start with a synthetic loan from their external referent
    // that external place is available on function entry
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
                argument_sources,
                result,
                callee,
                ..
            } => {
                let obligations = apply_call(
                    tree,
                    &mut state,
                    *id,
                    arguments,
                    argument_sources,
                    result.as_ref(),
                    &callee.name,
                );

                operations.push(CheckedOperation {
                    id: *id,
                    source: *source,
                    obligations,
                });
            }
            ControlFlowPrimitive::Return {
                id,
                source,
                reference,
                ..
            } => {
                let obligations = reference
                    .iter()
                    .map(|path| return_lifetime_obligation(&state, path))
                    .collect();

                operations.push(CheckedOperation {
                    id: *id,
                    source: *source,
                    obligations,
                });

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
                arguments,
                result,
                ..
            } => {
                for argument in arguments {
                    if let CallArgument::Borrow {
                        from, is_mut, operation, destination,
                    } = argument {
                        borrows.push((*operation, from.clone(), destination.clone(), *is_mut));
                    }
                }

                if let Some(CallResult {
                    place,
                    effect: CallResultEffect::Borrowed {
                        possible_origins, is_mut,
                    },
                }) = result {
                    for origin in possible_origins {
                        borrows.push((*id, origin.clone(), place.clone(), *is_mut));
                    }
                }
            }
            ControlFlowPrimitive::Return { .. } => {}
        }
    }
}

fn apply_call(
    tree: &PlaceTree,
    state: &mut AnalysisState,
    id: OperationId,
    arguments: &[CallArgument],
    argument_sources: &[NodeId],
    result: Option<&CallResult>,
    callee: &str,
) -> Vec<ObligationResult> {
    let mut obligations = Vec::new();
    let mut argument_loans = Vec::new();

    assert_eq!(arguments.len(), argument_sources.len());
    for (argument, source) in arguments.iter().zip(argument_sources) {
        let first_obligation = obligations.len();

        match argument {
            CallArgument::Copy(Some(from)) => {
                obligations.push(availability_obligation(tree, state, from));
                obligations.push(permission_obligation(tree, state, from, AccessKind::Read));
            }
            CallArgument::Move(Some(from)) => {
                obligations.push(availability_obligation(tree, state, from));

                let mut permission = permission_obligation(tree, state, from, AccessKind::Move);
                if let Verdict::BorrowConflict { loan, .. } = permission.verdict {
                    permission.verdict = Verdict::MoveWhileBorrowed {
                        loan,
                        destination: None,
                        callee: Some(callee.to_owned()),
                    };
                } else {
                    describe_move_permission(&mut permission.verdict, tree, state, from, None, Some(callee.to_owned()));
                }

                obligations.push(permission);
                state.invalidate(
                    from,
                    UnavailableCause::Moved {
                        operation: id,
                        source: Some(*source),
                        path: from.clone(),
                    },
                );
            }
            CallArgument::Copy(None) | CallArgument::Move(None) => {}
            CallArgument::Borrow {
                from, is_mut, operation, ..
            } => {
                obligations.push(availability_obligation(tree, state, from));

                let access = if *is_mut {
                    AccessKind::BorrowMut
                } else {
                    AccessKind::Borrow
                };

                obligations.push(permission_obligation(tree, state, from, access));
                let loan = tree
                    .loan_created_at(*operation)
                    .expect("borrowed call argument must have a loan");

                capture_loan_provenance(tree, state, loan);
                state.set_loan_activity(loan.id, Fact::DEFINITELY_TRUE);
                argument_loans.push(loan.id);
            }
        }
        for obligation in &mut obligations[first_obligation..] {
            obligation.source = Some(*source);
        }
    }

    // argument loans are call-scoped
    // returned references receive their own loans below
    for loan in argument_loans {
        state.set_loan_activity(loan, Fact::DEFINITELY_FALSE);
    }

    let Some(result) = result else {
        return obligations;
    };

    state.initialize(result.place.clone(), id);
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
                            capture_loan_provenance(tree, state, loan);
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

fn place_availability(
    tree: &PlaceTree,
    state: &AnalysisState,
    path: &PlacePath,
    visited: &mut HashSet<LoanId>,
) -> Fact {
    let Some(index) = path
        .projections
        .iter()
        .position(|p| *p == Projection::Deref)
    else {
        return state.availability(path);
    };

    let reference = PlacePath {
        base: path.base,
        projections: path.projections[..index].to_vec(),
    };

    let available = state.availability(&reference);
    let targets = match state.reference_targets(&reference) {
        ReferenceTargets::Known(loans) if loans.is_empty() => {
            if state.availability.keys().any(|parent| contains_place(parent, path)) {
                state.availability(path)
            } else {
                Fact::MAYBE
            }
        }
        ReferenceTargets::Known(loans) => loans
            .into_iter()
            .map(|id| {
                if !visited.insert(id) {
                    return Fact::MAYBE;
                }

                let fact = loan_target_paths(tree, state, id, &path.projections[index + 1..])
                    .iter()
                    .map(|origin| place_availability(tree, state, origin, visited))
                    .reduce(Fact::join)
                    .unwrap_or(Fact::MAYBE);

                visited.remove(&id);
                fact
            })
            .reduce(Fact::join)
            .unwrap_or(Fact::MAYBE),
        ReferenceTargets::Unknown { .. } => Fact::MAYBE,
    };
    Fact {
        may: available.may() && targets.may(),
        must: available.must() && targets.must(),
    }
}

// dereferencing changes the storage owner.
// fields and indices within that storage keep its lifetime.
// deeper indirection needs further provenance.
fn place_outlives_function(tree: &PlaceTree, state: &AnalysisState, path: &PlacePath) -> Fact {
    if let Some(index) = path
        .projections
        .iter()
        .position(|p| *p == Projection::Deref)
    {
        if path.projections[index + 1..].contains(&Projection::Deref) {
            return Fact::MAYBE;
        }

        let reference = PlacePath {
            base: path.base,
            projections: path.projections[..index].to_vec(),
        };

        return reference_outlives_function(state, &reference);
    }

    if tree.is_external(path.base) {
        Fact::DEFINITELY_TRUE
    } else {
        Fact::DEFINITELY_FALSE
    }
}

fn capture_loan_provenance(tree: &PlaceTree, state: &mut AnalysisState, loan: &Loan) {
    let outlives = place_outlives_function(tree, state, &loan.origin);
    let owners = borrowed_owners(state, &loan.origin);
    let mut ancestors = HashSet::new();

    if let Some(index) = loan
        .origin
        .projections
        .iter()
        .position(|p| *p == Projection::Deref)
    {
        let reference = PlacePath {
            base: loan.origin.base,
            projections: loan.origin.projections[..index].to_vec(),
        };

        if let ReferenceTargets::Known(parents) = state.reference_targets(&reference) {
            for parent in parents {
                ancestors.insert(parent);
                if let Some(inherited) = state.loan_ancestors.get(&parent) {
                    ancestors.extend(inherited.iter().copied());
                }
            }
        }
    }

    state.loan_outlives_function.insert(loan.id, outlives);
    state.loan_owners.insert(loan.id, owners);
    state.loan_ancestors.insert(loan.id, ancestors);
}

// access through a reborrow must also use the permissions of its original parent loans.
fn authorize_loan_ancestors(
    state: &AnalysisState,
    loan: LoanId,
    visited: &mut HashSet<LoanId>,
) -> Vec<LoanId> {
    state
        .loan_ancestors
        .get(&loan)
        .into_iter()
        .flatten()
        .copied()
        .filter(|ancestor| visited.insert(*ancestor))
        .collect()
}

fn borrowed_owners(state: &AnalysisState, path: &PlacePath) -> HashSet<PlacePath> {
    if let Some(index) = path
        .projections
        .iter()
        .position(|projection| *projection == Projection::Deref)
    {
        let reference = PlacePath {
            base: path.base,
            projections: path.projections[..index].to_vec(),
        };

        if let ReferenceTargets::Known(loans) = state.reference_targets(&reference) {
            let mut owners = HashSet::new();

            for loan in loans {
                if let Some(targets) = state.loan_owners.get(&loan) {
                    for target in targets {
                        let mut owner = target.clone();
                        owner
                            .projections
                            .extend_from_slice(&path.projections[index + 1..]);

                        owners.insert(owner);
                    }
                }
            }

            if !owners.is_empty() {
                return owners;
            }
        }
    }

    HashSet::from([path.clone()])
}

fn loan_target_paths(
    tree: &PlaceTree,
    state: &AnalysisState,
    loan: LoanId,
    projections: &[Projection],
) -> Vec<PlacePath> {
    let owners = state
        .loan_owners
        .get(&loan)
        .cloned()
        .unwrap_or_else(|| HashSet::from([tree.loans()[loan.0].origin.clone()]));

    owners
        .into_iter()
        .map(|mut owner| {
            owner.projections.extend_from_slice(projections);
            owner
        })
        .collect()
}

fn reference_outlives_function(state: &AnalysisState, path: &PlacePath) -> Fact {
    let ReferenceTargets::Known(loans) = state.reference_targets(path) else {
        return Fact::MAYBE;
    };

    loans
        .iter()
        .map(|loan| {
            state
                .loan_outlives_function
                .get(loan)
                .copied()
                .unwrap_or(Fact::MAYBE)
        })
        .reduce(Fact::join)
        .unwrap_or(Fact::MAYBE)
}

fn return_lifetime_obligation(state: &AnalysisState, path: &PlacePath) -> ObligationResult {
    let outlives = reference_outlives_function(state, path);
    let verdict = if outlives.must() {
        Verdict::ProvenSafe
    } else if outlives.may() {
        let mut origins = HashMap::new();
        if let ReferenceTargets::Known(loans) = state.reference_targets(path) {
            for loan in loans {
                if !state
                    .loan_outlives_function
                    .get(&loan)
                    .copied()
                    .unwrap_or(Fact::MAYBE)
                    .must()
                {
                    origins.insert(
                        loan,
                        state.loan_owners.get(&loan).cloned().unwrap_or_default(),
                    );
                }
            }
        }
        Verdict::RuntimeEscapingReference(origins)
    } else {
        let mut origins = HashMap::new();

        if let ReferenceTargets::Known(loans) = state.reference_targets(path) {
            for loan in loans {
                origins.insert(
                    loan,
                    state.loan_owners.get(&loan).cloned().unwrap_or_default(),
                );
            }
        }

        Verdict::EscapingReference(origins)
    };

    ObligationResult {
        kind: ObligationKind::Lifetime,
        path: path.clone(),
        source: None,
        verdict,
    }
}

fn place_unavailable_causes(
    tree: &PlaceTree,
    state: &AnalysisState,
    path: &PlacePath,
    visited: &mut HashSet<LoanId>,
) -> HashSet<UnavailableCause> {
    if let Some(index) = path
        .projections
        .iter()
        .position(|p| *p == Projection::Deref)
    {
        let reference = PlacePath {
            base: path.base,
            projections: path.projections[..index].to_vec(),
        };

        if !state.availability(&reference).may() {
            return state.unavailable_causes(&reference);
        }

        if let ReferenceTargets::Known(loans) = state.reference_targets(&reference) {
            if !loans.is_empty() {
                let mut causes = HashSet::new();
                for id in loans {
                    if !visited.insert(id) {
                        continue;
                    }
                    
                    for origin in loan_target_paths(tree, state, id, &path.projections[index + 1..]) {
                        causes.extend(place_unavailable_causes(tree, state, &origin, visited));
                    }

                    visited.remove(&id);
                }

                return causes;
            }
        }
    }

    state.unavailable_causes(path)
}

fn place_is_partially_moved(
    tree: &PlaceTree,
    state: &AnalysisState,
    path: &PlacePath,
    visited: &mut HashSet<LoanId>,
) -> bool {
    if let Some(index) = path
        .projections
        .iter()
        .position(|p| *p == Projection::Deref)
    {
        let reference = PlacePath {
            base: path.base,
            projections: path.projections[..index].to_vec(),
        };

        if !state.availability(&reference).must() {
            return false;
        }

        if let ReferenceTargets::Known(loans) = state.reference_targets(&reference) {
            if !loans.is_empty() {
                return loans.into_iter().all(|id| {
                    if !visited.insert(id) {
                        return false;
                    }

                    let partial = loan_target_paths(tree, state, id, &path.projections[index + 1..])
                        .iter()
                        .all(|origin| place_is_partially_moved(tree, state, origin, visited));
                    
                    visited.remove(&id);
                    
                    partial
                });
            }
        }
    }

    // the aggregate itself is initialized: a strict subplace was moved out.
    state.inherited_availability(path).must()
        && state.availability.iter().any(|(child, fact)| {
            child != path
                && contains_place(path, child)
                && !fact.may()
                && state
                    .unavailable_causes(child)
                    .iter()
                    .any(|cause| matches!(cause, UnavailableCause::Moved { .. }))
        })
}

fn availability_obligation(
    tree: &PlaceTree,
    state: &AnalysisState,
    path: &PlacePath,
) -> ObligationResult {
    let fact = place_availability(tree, state, path, &mut HashSet::new());
    let verdict = if fact.must() {
        Verdict::ProvenSafe
    } else if fact.may() {
        Verdict::RuntimeUnavailable {
            causes: place_unavailable_causes(tree, state, path, &mut HashSet::new()),
            initializations: state.initializations(path),
        }
    } else {
        Verdict::Unavailable {
            causes: place_unavailable_causes(tree, state, path, &mut HashSet::new()),
            partially_moved: place_is_partially_moved(tree, state, path, &mut HashSet::new()),
            initializations: state.initializations(path),
        }
    };

    ObligationResult {
        kind: ObligationKind::Available,
        path: path.clone(),
        source: None,
        verdict,
    }
}

fn permission_obligation(
    tree: &PlaceTree,
    state: &AnalysisState,
    path: &PlacePath,
    access: AccessKind,
) -> ObligationResult {
    let mut verdict = permission_verdict(tree, state, path, access, &mut HashSet::new());
    if verdict == Verdict::RequiresRuntimeCheck {
        let mut loans = HashMap::new();
        let mut unknown_references = HashSet::new();
        permission_context(
            tree,
            state,
            path,
            access,
            &mut HashSet::new(),
            &mut loans,
            &mut unknown_references,
        );

        let action = match access {
            AccessKind::Read => "reading",
            AccessKind::Write => "writing to",
            AccessKind::Move => "moving from",
            AccessKind::Borrow => "borrowing",
            AccessKind::BorrowMut => "mutably borrowing",
        };

        verdict = Verdict::RuntimePermission {
            action: format!("{action} '{}'", oir::format_source_path(tree, path)),
            loans,
            unknown_references,
        };
    }

    ObligationResult {
        kind: ObligationKind::Permission,
        path: path.clone(),
        source: None,
        verdict,
    }
}

// follow the same referent paths as permission_verdict, retaining evidence only.
fn permission_context(
    tree: &PlaceTree,
    state: &AnalysisState,
    path: &PlacePath,
    access: AccessKind,
    visited: &mut HashSet<LoanId>,
    loans: &mut HashMap<LoanId, bool>,
    unknown_references: &mut HashSet<PlacePath>,
) {
    if let Some(index) = path
        .projections
        .iter()
        .position(|projection| *projection == Projection::Deref)
    {
        let reference = PlacePath {
            base: path.base,
            projections: path.projections[..index].to_vec(),
        };

        if let ReferenceTargets::Known(targets) = state.reference_targets(&reference) {
            if !targets.is_empty() {
                for id in targets {
                    if !visited.insert(id) {
                        continue;
                    }

                    let ancestors = authorize_loan_ancestors(state, id, visited);
                    for origin in loan_target_paths(tree, state, id, &path.projections[index + 1..]) {
                        permission_context(
                            tree,
                            state,
                            &origin,
                            access,
                            visited,
                            loans,
                            unknown_references,
                        );
                    }

                    for ancestor in ancestors {
                        visited.remove(&ancestor);
                    }

                    visited.remove(&id);
                }

                return;
            }
        }
    }

    for (reference, targets) in &state.reference_targets {
        if let ReferenceTargets::Unknown { mutable } = targets {
            if state.availability(reference).may()
                && (!matches!(access, AccessKind::Read | AccessKind::Borrow) || *mutable)
            {
                unknown_references.insert(reference.clone());
            }
        }
    }

    for loan in tree.loans() {
        let activity = state.loan_activity(loan.id);
        if activity.may()
            && !(visited.contains(&loan.id) && access.allowed_through_reference(loan.mutable))
            && (!matches!(access, AccessKind::Read | AccessKind::Borrow) || loan.mutable)
            && loan_owner_overlap(tree, state, path, loan.id)
                != PlaceOverlap::DefinitelyNot
        {
            loans.insert(loan.id, !activity.must());
        }
    }
}

fn describe_move_permission(
    verdict: &mut Verdict,
    tree: &PlaceTree,
    state: &AnalysisState,
    path: &PlacePath,
    destination: Option<PlacePath>,
    callee: Option<String>,
) {
    if let Verdict::RuntimePermission {
        action,
        loans,
        unknown_references,
    } = verdict
    {
        if unknown_references.is_empty() {
            let specific =
                runtime_move_borrow_context(tree, state, path, destination.clone(), callee.clone());

            if matches!(&specific, Verdict::RuntimeMoveWhileBorrowed { loans: specific_loans, .. } if specific_loans.len() == loans.len())
            {
                *verdict = specific;
                return;
            }
        }

        let target = if let Some(callee) = callee {
            format!(" into '{callee}'")
        } else if let Some(destination) = destination {
            format!(" to '{}'", oir::format_source_path(tree, &destination))
        } else {
            String::new()
        };

        *action = format!(
            "moving from '{}'{target}",
            oir::format_source_path(tree, path)
        );
    }
}

fn loan_owner_overlap(
    tree: &PlaceTree,
    state: &AnalysisState,
    path: &PlacePath,
    loan: LoanId,
) -> PlaceOverlap {
    loan_target_paths(tree, state, loan, &[])
        .into_iter()
        .map(|origin| loan_overlap(tree, state, path, &origin, &mut HashSet::from([loan])))
        .reduce(|left, right| {
            if left == right {
                left
            } else {
                PlaceOverlap::Maybe
            }
        })
        .unwrap_or(PlaceOverlap::Maybe)
}

fn loan_overlap(
    tree: &PlaceTree,
    state: &AnalysisState,
    path: &PlacePath,
    origin: &PlacePath,
    visited: &mut HashSet<LoanId>,
) -> PlaceOverlap {
    if let Some(index) = origin
        .projections
        .iter()
        .position(|p| *p == Projection::Deref)
    {
        let reference = PlacePath {
            base: origin.base,
            projections: origin.projections[..index].to_vec(),
        };

        if let ReferenceTargets::Known(loans) = state.reference_targets(&reference) {
            if !loans.is_empty() {
                return loans
                    .into_iter()
                    .map(|id| {
                        if !visited.insert(id) {
                            return PlaceOverlap::Maybe;
                        }

                        let targets =
                            loan_target_paths(tree, state, id, &origin.projections[index + 1..]);

                        let overlap = targets
                            .into_iter()
                            .map(|target| loan_overlap(tree, state, path, &target, visited))
                            .reduce(|left, right| {
                                if left == right {
                                    left
                                } else {
                                    PlaceOverlap::Maybe
                                }
                            })
                            .unwrap_or(PlaceOverlap::Maybe);

                        visited.remove(&id);
                        overlap
                    })
                    .reduce(|left, right| {
                        if left == right {
                            left
                        } else {
                            PlaceOverlap::Maybe
                        }
                    })
                    .unwrap();
            }
        }
    }
    tree.do_places_overlap(path, origin)
}

fn permission_verdict(
    tree: &PlaceTree,
    state: &AnalysisState,
    path: &PlacePath,
    access: AccessKind,
    visited: &mut HashSet<LoanId>,
) -> Verdict {
    if let Some(index) = path
        .projections
        .iter()
        .position(|p| *p == Projection::Deref)
    {
        let reference = PlacePath {
            base: path.base,
            projections: path.projections[..index].to_vec(),
        };

        if let ReferenceTargets::Known(loans) = state.reference_targets(&reference) {
            if !loans.is_empty() {
                return loans
                    .into_iter()
                    .map(|id| {
                        if !visited.insert(id) {
                            return Verdict::RequiresRuntimeCheck;
                        }

                        let ancestors = authorize_loan_ancestors(state, id, visited);
                        let targets =
                            loan_target_paths(tree, state, id, &path.projections[index + 1..]);

                        let verdict = targets
                            .into_iter()
                            .map(|origin| permission_verdict(tree, state, &origin, access, visited))
                            .reduce(|left, right| {
                                if left == right {
                                    left
                                } else {
                                    Verdict::RequiresRuntimeCheck
                                }
                            })
                            .unwrap_or(Verdict::RequiresRuntimeCheck);

                        for ancestor in ancestors {
                            visited.remove(&ancestor);
                        }

                        visited.remove(&id);
                        verdict
                    })
                    .reduce(|left, right| {
                        if left == right {
                            left
                        } else {
                            Verdict::RequiresRuntimeCheck
                        }
                    })
                    .unwrap();
            }
        }
    }

    let mut verdict = Verdict::ProvenSafe;

    for (reference, targets) in &state.reference_targets {
        let ReferenceTargets::Unknown { mutable } = targets else {
            continue;
        };

        if !state.availability(reference).may() {
            continue;
        }

        if matches!(access, AccessKind::Read | AccessKind::Borrow) && !mutable {
            continue;
        }

        verdict = Verdict::RequiresRuntimeCheck;
        break;
    }

    for loan in tree.loans() {
        let activity = state.loan_activity(loan.id);
        if !activity.may()
            || (visited.contains(&loan.id) && access.allowed_through_reference(loan.mutable))
        {
            continue;
        }

        if matches!(access, AccessKind::Read | AccessKind::Borrow) && !loan.mutable {
            continue;
        }

        let overlap = loan_owner_overlap(tree, state, path, loan.id);
        if overlap == PlaceOverlap::DefinitelyNot {
            continue;
        }

        if activity.must() && overlap == PlaceOverlap::Definitely {
            verdict = Verdict::BorrowConflict {
                loan: loan.id,
                access,
            };
            break;
        }

        verdict = Verdict::RequiresRuntimeCheck;
    }

    verdict
}

// capture only loans whose activity is conditional and whose overlap is certain
fn runtime_move_borrow_context(
    tree: &PlaceTree,
    state: &AnalysisState,
    path: &PlacePath,
    destination: Option<PlacePath>,
    callee: Option<String>,
) -> Verdict {
    let loans: Vec<_> = tree
        .loans()
        .iter()
        .filter(|loan| {
            let activity = state.loan_activity(loan.id);
            activity.may()
                && !activity.must()
                && loan_owner_overlap(tree, state, path, loan.id)
                    == PlaceOverlap::Definitely
        })
        .map(|loan| loan.id)
        .collect();

    if loans.is_empty() {
        Verdict::RequiresRuntimeCheck
    } else {
        Verdict::RuntimeMoveWhileBorrowed {
            loans,
            destination,
            callee,
        }
    }
}

fn annotate_runtime_checks(
    primitives: &mut [ControlFlowPrimitive],
    operations: &[CheckedOperation],
    source_locations: &HashMap<NodeId, Location>,
    mod_path: &PathBuf,
    move_destinations: &HashMap<NodeId, (String, Location)>,
    tree: &PlaceTree,
    scope_ends: &HashMap<ScopeId, Location>,
    function_end: Option<Location>,
) -> Vec<Diagnostic> {
    let mut diagnostics: Vec<Diagnostic> = Vec::new();
    let mut checks_by_operation = HashMap::new();
    let mut source_text = None;

    for operation in operations {
        let mut checks = Vec::new();
        for obligation in &operation.obligations {
            if !matches!(
                obligation.verdict,
                Verdict::RequiresRuntimeCheck
                    | Verdict::RuntimeMoveWhileBorrowed { .. }
                    | Verdict::RuntimeEscapingReference(_)
                    | Verdict::RuntimeUnavailable { .. }
                    | Verdict::RuntimePermission { .. }
                    | Verdict::RuntimeBounds { .. }
            ) {
                continue;
            }

            let kind = match obligation.kind {
                ObligationKind::Available => RuntimeCheckKind::Availability,
                ObligationKind::Lifetime => RuntimeCheckKind::Lifetime,
                ObligationKind::Permission => RuntimeCheckKind::Permission,
                ObligationKind::Bounds => {
                    let Verdict::RuntimeBounds { index, length } = obligation.verdict else { unreachable!("bounds obligation must retain its index"); };
                    RuntimeCheckKind::Bounds { index, length }
                }
            };

            checks.push(RuntimeCheck {
                kind,
                path: obligation.path.clone(),
            });

            let kind = match obligation.kind {
                ObligationKind::Available => "availability",
                ObligationKind::Lifetime => "lifetime",
                ObligationKind::Permission => "permission",
                ObligationKind::Bounds => "bounds",
            };

            let (message, warning) = if let Verdict::RuntimeMoveWhileBorrowed {
                loans,
                destination,
                callee,
            } = &obligation.verdict
            {
                let origin = oir::format_source_path(tree, &obligation.path);
                let target = if let Some(callee) = callee {
                    format!(" into '{callee}'")
                } else if let Some(destination) = destination {
                    format!(" to '{}'", oir::format_source_path(tree, destination))
                } else {
                    String::new()
                };

                let borrows = loans
                    .iter()
                    .map(|id| {
                        let loan = &tree.loans()[id.0];
                        let borrow = borrow_start_location(
                            loan,
                            operations.iter()
                                .find(|operation| operation.id == loan.created_at)
                                .map(|operation| operation.source),
                            source_locations,
                        );

                        RuntimeBorrowLocation {
                            name: oir::format_source_path(tree, &loan.origin),
                            borrow,
                            end: borrow_end_location(
                                loan.lifetime.hi,
                                source_locations,
                                scope_ends,
                                function_end,
                            ),
                        }
                    })
                    .collect();

                (
                    format!(
                        "moving from '{origin}'{target} may conflict with an active borrow of '{origin}'"
                    ),
                    HBCRuntimeInstrumentationInfoKind::MoveWhilePossiblyBorrowed { borrows },
                )
            } else if let Verdict::RuntimeEscapingReference(origins) = &obligation.verdict {
                let mut borrows = Vec::new();
                for (id, owners) in origins {
                    let loan = &tree.loans()[id.0];
                    for owner in owners {
                        let place = tree.place(owner.base);
                        let owner_start = match place.lifetime.lo.node {
                            NodeOrEos::Node(node) => source_locations.get(&node).copied(),
                            NodeOrEos::EndOfScope => None,
                        };

                        borrows.push(EscapingBorrow {
                            borrowed: oir::format_source_path(tree, &loan.origin),
                            owner: oir::format_source_path(tree, owner),
                            borrow: None,
                            owner_start,
                            owner_end: borrow_end_location(
                                place.lifetime.hi,
                                source_locations,
                                scope_ends,
                                function_end,
                            ),
                        });
                    }
                }

                borrows.sort_by_key(|borrow| {
                    (
                        borrow.owner_start.map(|location| location.lo),
                        borrow.owner.clone(),
                    )
                });

                borrows.dedup_by(|left, right| {
                    left.owner == right.owner
                        && left.owner_start.map(|location| (location.lo, location.hi))
                            == right.owner_start.map(|location| (location.lo, location.hi))
                        && left.owner_end.map(|location| (location.lo, location.hi))
                            == right.owner_end.map(|location| (location.lo, location.hi))
                });

                let owners = borrows
                    .iter()
                    .map(|borrow| format!("'{}'", borrow.owner))
                    .collect::<Vec<_>>()
                    .join(" or ");

                let message = if owners.is_empty() {
                    String::from("returned reference may outlive its owner and become dangling")
                } else {
                    format!("returned reference may point to {owners} and become dangling",)
                };

                (message, HBCRuntimeInstrumentationInfoKind::PossiblyEscapingReference { borrows })
            } else if let Verdict::RuntimeUnavailable {
                causes,
                initializations,
            } = &obligation.verdict
            {
                let name = oir::format_source_path(tree, &obligation.path);
                let source_of = |id: &OperationId| {
                    operations
                        .iter()
                        .find(|operation| operation.id == *id)
                        .map(|operation| operation.source)
                };

                let mut moves: Vec<_> = causes
                    .iter()
                    .filter_map(|cause| {
                        let UnavailableCause::Moved {
                            operation,
                            source,
                            path,
                        } = cause
                        else {
                            return None;
                        };

                        let node = source.as_ref().copied().or_else(|| source_of(operation))?;
                        Some(MoveLocation {
                            name: oir::format_source_path(tree, path),
                            source: *source_locations.get(&node)?,
                            destination: move_destinations.get(&node).cloned(),
                        })
                    })
                    .collect();

                moves.sort_by_key(|site| (site.source.lo, site.source.hi));
                moves.dedup_by_key(|site| (site.source.lo, site.source.hi));

                let mut transfers: Vec<_> = causes
                    .iter()
                    .filter_map(|cause| {
                        let UnavailableCause::Transferred {
                            operation,
                            from,
                            to,
                            affected,
                        } = cause
                        else {
                            return None;
                        };

                        let node = source_of(operation)?;
                        Some(OwnershipTransfer {
                            location: *source_locations.get(&node)?,
                            from: oir::format_source_path(tree, from),
                            to: oir::format_source_path(tree, to),
                            affected: oir::format_source_path(tree, affected),
                        })
                    })
                    .collect();

                transfers.sort_by_key(|site| (site.location.lo, site.location.hi));
                let uninitialized = causes.contains(&UnavailableCause::Uninitialized);

                let mut initialization_locations: Vec<_> = if uninitialized {
                    initializations
                        .iter()
                        .filter_map(|(operation, fact)| {
                            Some(InitializationLocation {
                                location: *source_locations.get(&source_of(operation)?)?,
                                definite: fact.must(),
                            })
                        })
                        .collect()
                } else {
                    Vec::new()
                };

                initialization_locations.sort_by_key(|site| (site.location.lo, site.location.hi));
                initialization_locations.dedup_by_key(|site| (site.location.lo, site.location.hi));

                let mut reasons = Vec::new();
                if uninitialized {
                    reasons.push("may not have been initialized");
                }

                if causes
                    .iter()
                    .any(|cause| matches!(cause, UnavailableCause::Moved { .. }))
                {
                    reasons.push("may have been moved");
                }

                if causes.iter().any(|cause| matches!(cause, UnavailableCause::Dropped { .. })) {
                    reasons.push("may have been dropped");
                }

                let message = if reasons.is_empty() {
                    format!(
                        "'{name}' is used here, but its initialization and ownership state cannot be determined statically"
                    )
                } else {
                    format!("'{name}' is used here but {}", reasons.join(" or "))
                };

                (
                    message,
                    HBCRuntimeInstrumentationInfoKind::PossiblyUnavailableValue {
                        name,
                        moves,
                        drops: drop_locations(causes, tree, source_locations, scope_ends),
                        transfers,
                        initializations: initialization_locations,
                    },
                )
            } else if let Verdict::RuntimePermission {
                action,
                loans,
                unknown_references,
            } = &obligation.verdict
            {
                let mut borrows: Vec<_> = loans
                    .iter()
                    .map(|(id, conditional)| {
                        let loan = &tree.loans()[id.0];
                        RuntimePermissionBorrow {
                            name: oir::format_source_path(tree, &loan.origin),
                            mutable: loan.mutable,
                            conditional: *conditional,
                            borrow: borrow_start_location(
                                loan,
                                operations.iter()
                                    .find(|operation| operation.id == loan.created_at)
                                    .map(|operation| operation.source),
                                source_locations,
                            ),
                            end: borrow_end_location(
                                loan.lifetime.hi,
                                source_locations,
                                scope_ends,
                                function_end,
                            ),
                        }
                    })
                    .collect();
                
                borrows.sort_by_key(|borrow| {
                    (
                        borrow.borrow.map(|location| location.lo),
                        borrow.name.clone(),
                    )
                });

                let mut references: Vec<_> = unknown_references
                    .iter()
                    .map(|reference| {
                        let location = match tree.place(reference.base).lifetime.lo.node {
                            NodeOrEos::Node(node) => source_locations.get(&node).copied(),
                            NodeOrEos::EndOfScope => None,
                        };
                        (oir::format_source_path(tree, reference), location)
                    })
                    .collect();

                references.sort_by_key(|reference| reference.0.clone());

                let reason = if !borrows.is_empty() {
                    "may conflict with an active borrow"
                } else {
                    "cannot be proven safe because reference targets are unknown"
                };

                (
                    format!("{action} {reason}"),
                    HBCRuntimeInstrumentationInfoKind::PossiblyConflictingAccess {
                        borrows,
                        references,
                    },
                )
            } else if let Verdict::RuntimeBounds { index, length } = &obligation.verdict {
                let array = oir::format_source_path(tree, &obligation.path);
                let declaration = match tree.place(obligation.path.base).lifetime.lo.node {
                    NodeOrEos::Node(node) => source_locations.get(&node).copied(),
                    NodeOrEos::EndOfScope => None,
                };
                
                let source = source_text.get_or_insert_with(|| std::fs::read_to_string(mod_path).unwrap_or_default());
                let index = source_locations.get(index)
                    .and_then(|location| source.get(location.lo..location.hi))
                    .map(|expression| format!("'{}'", expression.split_whitespace().collect::<Vec<_>>().join(" ")))
                    .unwrap_or_else(|| String::from("index"));
                
                (format!("{index} may be outside the bounds of '{array}'"),
                    HBCRuntimeInstrumentationInfoKind::BoundsCheck { array, length: *length, declaration })
            } else {
                (
                    format!("requires runtime {} check", kind),
                    HBCRuntimeInstrumentationInfoKind::RequiresRuntimeCheck,
                )
            };

            diagnostics.push(Diagnostic {
                msg: message,
                loc: source_locations
                    .get(&obligation.source.unwrap_or(operation.source))
                    .unwrap()
                    .clone(),
                mod_path: mod_path.clone(),
                kind: DiagnosticKind::Info(warning),
            })
        }

        checks_by_operation.insert(operation.id, checks);
    }

    annotate_primitives(primitives, &checks_by_operation);
    diagnostics
}

fn annotate_primitives(
    primitives: &mut [ControlFlowPrimitive],
    checks_by_operation: &HashMap<OperationId, Vec<RuntimeCheck>>,
) {
    for primitive in primitives {
        match primitive {
            ControlFlowPrimitive::Loop { body } => {
                annotate_primitives(std::slice::from_mut(body.as_mut()), checks_by_operation);
            }
            ControlFlowPrimitive::Condition { branches } => {
                annotate_primitives(branches, checks_by_operation);
            }
            ControlFlowPrimitive::Block { facts } => {
                annotate_primitives(facts, checks_by_operation);
            }
            ControlFlowPrimitive::Call {
                id, runtime_checks, ..
            }
            | ControlFlowPrimitive::Return {
                id, runtime_checks, ..
            } => {
                *runtime_checks = match checks_by_operation.get(id) {
                    Some(checks) => checks.clone(),
                    None => Vec::new(),
                };
            }
            ControlFlowPrimitive::Operation(operation) => {
                operation.runtime_checks = match checks_by_operation.get(&operation.id) {
                    Some(checks) => checks.clone(),
                    None => Vec::new(),
                };
            }
        }
    }
}

fn collect_source_locations(
    ast: &ModuleAst,
    locations: &mut HashMap<NodeId, Location>,
    move_destinations: &mut HashMap<NodeId, (String, Location)>,
) {
    for item in &ast.items {
        match &item.node {
            Item::GlobalFunction(function) => {
                collect_function_locations(&function.node, locations, move_destinations)
            }
            Item::Extern(functions) => {
                for function in functions {
                    collect_function_locations(&function.node, locations, move_destinations);
                }
            }
            Item::GlobalVariable(variable) => {
                locations.insert(variable.node.dtype.node_id, variable.node.dtype.location);
                if let Some(value) = &variable.node.value {
                    collect_expression_locations(value, locations, move_destinations);
                }
            }
            Item::Use { .. } | Item::ProductType { .. } => {}
        }
    }
}

fn collect_function_locations(
    function: &FunctionDefinition,
    locations: &mut HashMap<NodeId, Location>,
    move_destinations: &mut HashMap<NodeId, (String, Location)>,
) {
    for parameter in &function.parameters {
        locations.insert(
            parameter.node.dtype.node_id,
            Location {
                lo: parameter.node.dtype.location.lo,
                hi: parameter.node.name.location.hi,
            },
        );

        if let Some(value) = &parameter.node.value {
            collect_expression_locations(value, locations, move_destinations);
        }
    }

    if let Some(body) = &function.body {
        collect_expression_locations(body, locations, move_destinations);
    }
}

fn collect_expression_locations(
    expression: &LocatedExpression,
    locations: &mut HashMap<NodeId, Location>,
    move_destinations: &mut HashMap<NodeId, (String, Location)>,
) {
    locations.insert(expression.node_id, expression.location);

    match &*expression.node {
        Expression::Unsafe(inner) => {
            collect_expression_locations(inner, locations, move_destinations)
        }
        Expression::List(elements) | Expression::Block(elements, _) => {
            for element in elements {
                collect_expression_locations(element, locations, move_destinations);
            }
        }
        Expression::ListInitializer { init_elem, .. } => {
            collect_expression_locations(init_elem, locations, move_destinations);
        }
        Expression::Unary { operator, operand } => {
            collect_operator_locations(&operator.node, locations, move_destinations);
            collect_expression_locations(operand, locations, move_destinations);
        }
        Expression::Binary {
            left,
            operator,
            right,
        } => {
            if matches!(operator.node, Operator::Assignment) {
                if let Expression::Identifier(name) = &*left.node {
                    move_destinations.insert(right.node_id, (name.clone(), left.location));
                }
            }
            
            collect_expression_locations(left, locations, move_destinations);
            collect_operator_locations(&operator.node, locations, move_destinations);
            collect_expression_locations(right, locations, move_destinations);
        }
        Expression::LocalVariable(variable) => {
            locations.insert(
                variable.dtype.node_id,
                Location {
                    lo: variable.dtype.location.lo,
                    hi: variable.name.location.hi,
                },
            );
            
            if let Some(value) = &variable.value {
                move_destinations.insert(
                    value.node_id,
                    (variable.name.node.clone(), variable.name.location),
                );

                collect_expression_locations(value, locations, move_destinations);
            }
        }
        Expression::Conditional {
            conditional_branches,
            else_branch,
        } => {
            for branch in conditional_branches {
                collect_expression_locations(&branch.node.condition, locations, move_destinations);
                collect_expression_locations(&branch.node.expression, locations, move_destinations);
            }
            if let Some(else_branch) = else_branch {
                collect_expression_locations(else_branch, locations, move_destinations);
            }
        }
        Expression::Loop { condition, body } => {
            collect_expression_locations(condition, locations, move_destinations);
            collect_expression_locations(body, locations, move_destinations);
        }
        Expression::Return(value) => {
            if let Some(value) = value {
                collect_expression_locations(value, locations, move_destinations);
            }
        }
        Expression::Literal(_) | Expression::Identifier(_) => {}
    }
}

fn collect_operator_locations(
    operator: &Operator,
    locations: &mut HashMap<NodeId, Location>,
    move_destinations: &mut HashMap<NodeId, (String, Location)>,
) {
    match operator {
        Operator::Call(arguments) => {
            for argument in arguments {
                collect_expression_locations(argument, locations, move_destinations);
            }
        }
        Operator::Subscript(index) => {
            collect_expression_locations(index, locations, move_destinations)
        }
        _ => {}
    }
}
