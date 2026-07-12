use std::thread::Scope;

use crate::datastructures::context::context::{ TypeId, ScopeId };
use crate::datastructures::ir::ast::NodeId;

struct PointInTime {
    scope: ScopeId,
    node: NodeId
}

struct Lifetime {
    lo: PointInTime,
    hi: PointInTime
}
enum PlaceState {} // placeholder

struct Place {
    ty: TypeId,
    lifetime: Lifetime,
    state: PlaceState,
    children: Vec<Place>,
    is_mut: bool
}

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct PlaceId(pub usize);
