use std::thread::Scope;

use crate::datastructures::context::context::{ScopeId, TypeId};
use crate::datastructures::ir::ast::NodeId;

#[derive(Copy, Clone, Debug)]
pub enum NodeOrEos {
    Node(NodeId),
    EndOfScope,
}

#[derive(Copy, Clone, Debug)]
pub struct PointInTime {
    pub scope: ScopeId,
    pub node: NodeOrEos,
}

#[derive(Copy, Clone, Debug)]
pub struct Lifetime {
    pub lo: PointInTime,
    pub hi: PointInTime,
}

#[derive(Debug, Clone)]
pub struct Place {
    pub name: String,
    pub ty: TypeId,
    pub lifetime: Lifetime,
    pub available: bool, // false if: moved from / not initialized
    pub children: Vec<PlaceId>,
    pub parent: Option<PlaceId>,
    pub is_mut: bool,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct PlaceId(pub usize);

impl Place {
    pub fn add_child(&mut self, place_id: PlaceId) {
        self.children.push(place_id);
    }
}

#[derive(Debug, Clone, Eq, PartialEq, Hash)]
pub enum Projection {
    Field(String),
    Index(Index),
    Deref,
}

#[derive(Debug, Clone, Eq, PartialEq, Hash)]
pub enum Index {
    Constant(usize),
    Dynamic,
}

#[derive(Debug, Clone, Eq, PartialEq, Hash)]
pub struct PlacePath {
    pub base: PlaceId,
    pub projections: Vec<Projection>,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum PlaceOverlap {
    Definitely,
    DefinitelyNot,
    Maybe,
}
