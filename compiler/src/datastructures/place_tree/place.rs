use std::thread::Scope;

use crate::datastructures::context::context::{ TypeId, ScopeId };
use crate::datastructures::ir::ast::NodeId;

#[derive(Copy, Clone)]
pub struct PointInTime {
    scope: ScopeId,
    node: NodeId
}

#[derive(Copy, Clone)]
pub struct Lifetime {
    lo: PointInTime,
    hi: PointInTime
}

#[derive(PartialEq, Eq)]
pub enum PlaceState {
    Empty,          // uninitialzied / moved from
    Available,      // initialized / moved to
    Shared,         // shared readably borrowed
    MutableBorrowed // exclusively mutably borrowed
} 

pub struct Place {
    pub name: String,
    pub ty: TypeId,
    pub lifetime: Lifetime,
    pub state: PlaceState,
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

    pub fn state_transition(&mut self, to: PlaceState) {
        // forbidden state transitions
        assert!(self.state != to);
        assert!(!(self.state == PlaceState::Empty && to == PlaceState::Shared));
        assert!(!(self.state == PlaceState::Empty && to == PlaceState::MutableBorrowed));
        assert!(!(self.state == PlaceState::Shared && to == PlaceState::MutableBorrowed));
        assert!(!(self.state == PlaceState::Shared && to == PlaceState::Empty));
        assert!(!(self.state == PlaceState::MutableBorrowed && to == PlaceState::Shared));
        assert!(!(self.state == PlaceState::MutableBorrowed && to == PlaceState::Empty));

        self.state = to;
    }
}
