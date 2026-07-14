use std::thread::Scope;

use crate::datastructures::context::context::{ TypeId, ScopeId };
use crate::datastructures::ir::ast::NodeId;

#[derive(Copy, Clone, Debug)]
pub struct PointInTime {
    scope: ScopeId,
    node: NodeId
}

#[derive(Copy, Clone, Debug)]
pub struct Lifetime {
    lo: PointInTime,
    hi: PointInTime
}

#[derive(Debug, Clone)]
pub struct Place {
    pub name: String,
    pub ty: TypeId,
    pub lifetime: Lifetime,
    pub available: bool,            // false if: moved from / not initialized
    pub children: Vec<PlaceId>,
    pub parent: Option<PlaceId>,
    pub is_mut: bool
}

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct PlaceId(pub usize);


impl Place {
    pub fn add_child(&mut self, place_id: PlaceId) {
        self.children.push(place_id);
    }
}
