//! The numeric marker traits `num`, `int`, `signed`, `unsigned` and `float` of `cix.num`
//! (`docs/language-reference/src/stdlib/numeric-bounds.md`).
//!
//! They are implemented by the compiler for exactly the machine number types (closed membership) and cannot be
//! implemented by hand. A type parameter bounded by one of them may use the built-in operators, literals and `as`
//! conversions of its members in a generic body; after monomorphization these are ordinary primitive operations.

use super::def::DefId;
use super::ty::{FloatTy, IntTy, TyKind};

/// A numeric marker trait: the class of machine numbers it stands for.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum NumClass {
    /// `num`: every integer and float type
    Num,
    /// `int`: every integer type
    Int,
    /// `signed`: the signed integer types
    Signed,
    /// `unsigned`: the unsigned integer types
    Unsigned,
    /// `float`: `f32` and `f64`
    Float,
}

const SIGNED: [IntTy; 5] = [IntTy::I8, IntTy::I16, IntTy::I32, IntTy::I64, IntTy::Isize];
const UNSIGNED: [IntTy; 5] = [IntTy::U8, IntTy::U16, IntTy::U32, IntTy::U64, IntTy::Usize];
const FLOATS: [FloatTy; 2] = [FloatTy::F32, FloatTy::F64];

impl NumClass {
    /// Every class, from the weakest to the strongest bound.
    pub const ALL: [NumClass; 5] =
        [NumClass::Num, NumClass::Int, NumClass::Signed, NumClass::Unsigned, NumClass::Float];

    /// The trait's name in `cix.num`.
    pub fn name(self) -> &'static str {
        match self {
            NumClass::Num => "num",
            NumClass::Int => "int",
            NumClass::Signed => "signed",
            NumClass::Unsigned => "unsigned",
            NumClass::Float => "float",
        }
    }

    /// Whether every member of `self` is a member of `other` (`signed` implies `int` and `num`).
    pub fn implies(self, other: NumClass) -> bool {
        use NumClass::*;
        self == other || matches!((self, other), (Int | Signed | Unsigned | Float, Num) | (Signed | Unsigned, Int))
    }

    /// Whether the primitive type `ty` is a member.
    pub fn admits(self, ty: &TyKind) -> bool {
        match ty {
            TyKind::Int(i) => match self {
                NumClass::Num | NumClass::Int => true,
                NumClass::Signed => i.is_signed(),
                NumClass::Unsigned => !i.is_signed(),
                NumClass::Float => false,
            },
            TyKind::Float(_) => matches!(self, NumClass::Num | NumClass::Float),
            _ => false,
        }
    }

    /// The member types, integers first.
    pub fn members(self) -> Vec<TyKind> {
        let ints = SIGNED.iter().chain(&UNSIGNED).map(|i| TyKind::Int(*i));
        let floats = FLOATS.iter().map(|f| TyKind::Float(*f));
        ints.chain(floats).filter(|t| self.admits(t)).collect()
    }

    /// Whether the members are integers (`%`, bitwise operators, shifts).
    pub fn is_int(self) -> bool {
        self.implies(NumClass::Int)
    }

    /// Whether every member has negative values (unary `-`): `signed` and `float`.
    pub fn is_negatable(self) -> bool {
        matches!(self, NumClass::Signed | NumClass::Float)
    }
}

/// The definitions of the marker traits in `cix.num` (`None` if the program does not load it).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct NumMarkers {
    pub num: Option<DefId>,
    pub int: Option<DefId>,
    pub signed: Option<DefId>,
    pub unsigned: Option<DefId>,
    pub float: Option<DefId>,
}

impl NumMarkers {
    /// The definition of the marker trait of `class`.
    pub fn def(&self, class: NumClass) -> Option<DefId> {
        match class {
            NumClass::Num => self.num,
            NumClass::Int => self.int,
            NumClass::Signed => self.signed,
            NumClass::Unsigned => self.unsigned,
            NumClass::Float => self.float,
        }
    }

    /// The class of the trait `tr`, if it is a marker trait.
    pub fn class_of(&self, tr: DefId) -> Option<NumClass> {
        NumClass::ALL.into_iter().find(|c| self.def(*c) == Some(tr))
    }

    /// The strongest class among the bounds `bounds` of a type parameter (`None` without a marker bound). Two
    /// bounds that no type satisfies together (`signed + float`) keep the first.
    pub fn strongest(&self, bounds: &[DefId]) -> Option<NumClass> {
        let mut best: Option<NumClass> = None;
        for c in bounds.iter().filter_map(|b| self.class_of(*b)) {
            best = match best {
                Some(b) if !c.implies(b) => Some(b),
                _ => Some(c),
            };
        }
        best
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn classes_imply_their_supersets() {
        assert!(NumClass::Signed.implies(NumClass::Int));
        assert!(NumClass::Signed.implies(NumClass::Num));
        assert!(NumClass::Float.implies(NumClass::Num));
        assert!(!NumClass::Float.implies(NumClass::Int));
        assert!(!NumClass::Int.implies(NumClass::Signed));
    }

    #[test]
    fn membership_is_closed() {
        assert_eq!(NumClass::Num.members().len(), 12);
        assert_eq!(NumClass::Signed.members().len(), 5);
        assert!(!NumClass::Int.admits(&TyKind::Char));
        assert!(!NumClass::Num.admits(&TyKind::Bool));
    }

    #[test]
    fn the_strongest_bound_wins() {
        let m = NumMarkers { num: Some(DefId(1)), int: Some(DefId(2)), signed: Some(DefId(3)), ..Default::default() };
        assert_eq!(m.strongest(&[DefId(1), DefId(3)]), Some(NumClass::Signed));
        assert_eq!(m.strongest(&[DefId(2)]), Some(NumClass::Int));
        assert_eq!(m.strongest(&[DefId(9)]), None);
    }
}
