use crate::datastructures::place_tree::{place::PlacePath, place_tree::PlaceTree};

#[derive(Debug, Clone)]
pub struct ModuleOir {
    pub functions: Vec<FunctionOir>,
}

#[derive(Debug, Clone)]
pub struct FunctionOir {
    pub name: String,
    pub parameters: Vec<String>,
    pub control_flow_graph: Vec<ControlFlowPrimitive>,
    pub place_tree: PlaceTree,
}

#[derive(Debug, Clone)]
pub enum ControlFlowPrimitive {
    Loop { body: Box<ControlFlowPrimitive> },
    Condition { branches: Vec<ControlFlowPrimitive> },
    Block { facts: Vec<ControlFlowPrimitive> },
    Operation(Operation),
}

#[derive(Debug, Clone)]
pub enum Operation {
    Move {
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
