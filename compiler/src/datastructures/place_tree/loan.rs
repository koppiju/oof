use crate::datastructures::place_tree::place::{ PlaceId, Lifetime };

#[derive(Copy, Clone, Debug)]
pub struct Loan {
    pub mutable: bool, 
    pub from: PlaceId,
    pub to: PlaceId,
    pub lifetime: Lifetime
}

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct LoandId(pub usize);
