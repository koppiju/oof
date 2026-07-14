use crate::datastructures::place_tree::{ place::PlaceId, place_tree::PlaceTree };

#[derive(Debug, Clone)]
pub struct ModuleOir {
    pub functions: Vec<FunctionOir>
}

#[derive(Debug, Clone)]
pub struct FunctionOir {
    pub control_flow_graph: Vec<ControlFlowPrimitive>,
    pub place_tree: PlaceTree
}

#[derive(Debug, Clone)]
pub enum ControlFlowPrimitive {
    Loop { body: Box<ControlFlowPrimitive> },
    Condition { branches: Vec<ControlFlowPrimitive> },
    Block { facts: Vec<ControlFlowPrimitive> },
    Operation (Operation)
}

#[derive(Debug, Clone)]
pub enum Operation {
    Move{ from: Option<PlaceId>, to: Option<PlaceId> },
    Borrow{ from: Option<PlaceId>, to: Option<PlaceId>, is_mut: bool },
    Read{ from: Option<PlaceId> },
    Write{ to: Option<PlaceId> },   
    Drop{ from: Option<PlaceId> }
}