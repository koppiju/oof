use crate::datastructures::place_tree::place::{Lifetime, PlacePath};

#[derive(Clone, Debug)]
pub struct Loan {
    pub id: LoanId,
    pub mutable: bool,
    pub origin: PlacePath,
    pub destination: PlacePath,
    pub lifetime: Lifetime,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct LoanId(pub usize);
