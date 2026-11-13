use crate::datastructures::context::{ScopeId, SymbolId, TypeId};
use crate::datastructures::ir::legacy::ast::NodeId;
use crate::datastructures::ir::legacy::oir::place_tree::{
    place::{PlacePath, Projection},
    place_tree::PlaceTree,
};

#[derive(Debug, Clone)]
pub struct ModuleOir {
    pub functions: Vec<FunctionOir>,
}

#[derive(Debug, Clone)]
pub struct FunctionOir {
    pub symbol: SymbolId,
    pub name: String,
    pub parameters: Vec<String>,
    pub parameter_places: Vec<PlacePath>,
    pub return_type: TypeId,
    pub return_place: Option<PlacePath>,
    pub summary: FunctionSummary,
    pub control_flow_graph: Vec<ControlFlowPrimitive>,
    pub place_tree: PlaceTree,
}

#[derive(Debug, Clone, Eq, PartialEq)]
pub struct FunctionSummary {
    pub return_provenance: Option<ReturnProvenance>,
}

#[derive(Debug, Clone, Eq, PartialEq)]
pub enum ReturnProvenance {
    Owned,
    Borrowed {
        possible_origins: Vec<ArgumentOrigin>,
        is_mut: bool,
    },
    UnknownBorrow {
        is_mut: bool,
    },
}

#[derive(Debug, Clone, Eq, PartialEq, Hash)]
pub struct ArgumentOrigin {
    pub argument: usize,
    pub projections: Vec<Projection>,
}

#[derive(Debug, Clone)]
pub struct FunctionReference {
    pub symbol: SymbolId,
    pub name: String,
}

#[derive(Debug, Clone)]
pub enum CallArgument {
    Copy(Option<PlacePath>),
    Move(Option<PlacePath>),
    Borrow {
        from: PlacePath,
        is_mut: bool,
        operation: OperationId,
        destination: PlacePath,
    },
}

#[derive(Debug, Clone)]
pub struct CallResult {
    pub place: PlacePath,
    pub effect: CallResultEffect,
}

#[derive(Debug, Clone, Eq, PartialEq)]
pub enum CallResultEffect {
    Unresolved,
    Owned,
    Borrowed {
        possible_origins: Vec<PlacePath>,
        is_mut: bool,
    },
    UnknownBorrow {
        is_mut: bool,
    },
}

#[derive(Debug, Clone)]
pub enum ControlFlowPrimitive {
    Loop {
        body: Box<ControlFlowPrimitive>,
    },
    Condition {
        branches: Vec<ControlFlowPrimitive>,
    },
    Block {
        facts: Vec<ControlFlowPrimitive>,
    },
    Call {
        id: OperationId,
        source: NodeId,
        callee: FunctionReference,
        arguments: Vec<CallArgument>,
        argument_sources: Vec<NodeId>,
        result: Option<CallResult>,
        runtime_checks: Vec<RuntimeCheck>,
    },
    Return {
        id: OperationId,
        source: NodeId,
        reference: Option<PlacePath>,
        runtime_checks: Vec<RuntimeCheck>,
    },
    Operation(LocatedOperation),
}

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct OperationId(pub usize);

#[derive(Debug, Clone)]
pub struct LocatedOperation {
    pub id: OperationId,
    pub source: NodeId,
    pub operation: Operation,
    pub runtime_checks: Vec<RuntimeCheck>,
}

#[derive(Debug, Clone, Eq, PartialEq)]
pub struct RuntimeCheck {
    pub kind: RuntimeCheckKind,
    pub path: PlacePath,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum RuntimeCheckKind {
    Availability,
    Permission,
    Lifetime,
    Bounds { index: NodeId, length: usize },
}

#[derive(Debug, Clone)]
pub enum Operation {
    EndScope {
        scope: ScopeId,
    },
    BoundsCheck {
        array: PlacePath,
        index: NodeId,
        length: usize,
        constant: Option<i128>,
    },
    Allocate {
        to: Option<PlacePath>,
    },
    Move {
        from: Option<PlacePath>,
        to: Option<PlacePath>,
    },
    Copy {
        from: Option<PlacePath>,
        to: Option<PlacePath>,
    },
    Borrow {
        from: Option<PlacePath>,
        to: Option<PlacePath>,
        is_mut: bool,
    },
    Read {
        from: Option<PlacePath>,
    },
    Write {
        to: Option<PlacePath>,
    },
    Drop {
        from: Option<PlacePath>,
    },
}
