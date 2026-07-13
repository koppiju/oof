use crate::datastructures::place_tree::place::PlaceId;

struct ModuleOir {
    functions: Vec<FunctionOir>
}

struct FunctionOir {
    graph: Vec<ControlFlowPrimitive>
}


enum ControlFlowPrimitive {
    Loop { body: Box<ControlFlowPrimitive> },
    Condition { branches: Vec<ControlFlowPrimitive> },
    Block { facts: Vec<ControlFlowPrimitive> },
    Fact (Operation)
}

enum Operation {
    Move{ from: Option<PlaceId>, to: Option<PlaceId> },
    Borrow{ from: Option<PlaceId>, to: Option<PlaceId>, is_mut: bool },
    Read{ from: Option<PlaceId> },
    Write{ to: Option<PlaceId> } ,   
    Drop{ from: Option<PlaceId> }
}