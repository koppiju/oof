//! The marks of heap storage: who may have links into it that the running function does not follow ([`Marks`]).

use std::collections::BTreeSet;

use super::link_flow::Tgt;

/// The marks ([`Tgt::is_mark`]) of the heap storage a value owns. No marks mean that the storage is *private*: only
/// links the function follows point into it. That is a claim, which the code that makes it must be able to prove. So
/// there is no default value: what is not known is [`Marks::unknown`], and [`Marks::private`] stands for a proof.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Marks(BTreeSet<Tgt>);

impl Marks {
    /// Only links the function follows point into the storage.
    pub(super) fn private() -> Marks {
        Marks(BTreeSet::new())
    }

    /// Anyone may link into the storage.
    pub(crate) fn unknown() -> Marks {
        Marks::of(Tgt::Exposed)
    }

    /// Storage with this one mark.
    pub(super) fn of(mark: Tgt) -> Marks {
        debug_assert!(mark.is_mark(), "{mark:?} is a target");
        Marks([mark].into())
    }

    pub(super) fn is_private(&self) -> bool {
        self.0.is_empty()
    }

    /// Whether links nobody accounts for may point into the storage (not only links behind a parameter).
    pub(super) fn is_exposed(&self) -> bool {
        self.0.contains(&Tgt::Exposed)
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = Tgt> + '_ {
        self.0.iter().copied()
    }
}

/// The marks of a value made of values with these marks (private if it is made of none).
impl FromIterator<Marks> for Marks {
    fn from_iter<I: IntoIterator<Item = Marks>>(parts: I) -> Marks {
        Marks(parts.into_iter().flat_map(|m| m.0).collect())
    }
}
