//! The order facts of a state of the range analysis ([`super::State::orders`]): pairs `(a, b)` of locals with
//! `a <= b`, as a sorted vector without repetitions.
//!
//! The analysis clones its state for every block and every branch edge, and drops the facts about a local wherever
//! the local is assigned. The facts relate the few locals that comparisons and copies tie together, so the sets are
//! small: one allocation copied whole, and a filter in one pass over it, cost less than the nodes of a tree.

use crate::datastructures::ir::mir::Local;

/// A set of order facts `(a, b)`, iterated in increasing order.
#[derive(Debug, Clone, Default, PartialEq)]
pub(super) struct Orders(Vec<(Local, Local)>);

impl Orders {
    pub(super) fn len(&self) -> usize {
        self.0.len()
    }

    pub(super) fn contains(&self, o: &(Local, Local)) -> bool {
        self.0.binary_search(o).is_ok()
    }

    pub(super) fn insert(&mut self, o: (Local, Local)) {
        if let Err(i) = self.0.binary_search(&o) {
            self.0.insert(i, o);
        }
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = &(Local, Local)> + '_ {
        self.0.iter()
    }

    /// The locals `y` of the facts `(x, y)`, in increasing order.
    pub(super) fn above(&self, x: Local) -> impl Iterator<Item = Local> + '_ {
        let start = self.0.partition_point(|(a, _)| *a < x);
        self.0[start..].iter().take_while(move |(a, _)| *a == x).map(|(_, y)| *y)
    }

    /// Keeps the facts for which `keep` holds.
    pub(super) fn retain(&mut self, mut keep: impl FnMut(&(Local, Local)) -> bool) {
        self.0.retain(|o| keep(o));
    }
}

impl Extend<(Local, Local)> for Orders {
    fn extend<I: IntoIterator<Item = (Local, Local)>>(&mut self, iter: I) {
        iter.into_iter().for_each(|o| self.insert(o));
    }
}

#[cfg(test)]
mod tests {
    use super::Orders;
    use crate::datastructures::ir::mir::Local;

    #[test]
    fn facts_are_sorted_without_repetitions_and_listed_by_their_lower_local() {
        let mut orders = Orders::default();
        orders.extend([(3, 1), (1, 4), (1, 2), (3, 1), (2, 1)].map(|(a, b)| (Local(a), Local(b))));
        assert_eq!(orders.len(), 4);
        assert!(orders.contains(&(Local(1), Local(4))) && !orders.contains(&(Local(4), Local(1))));
        assert_eq!(orders.above(Local(1)).collect::<Vec<_>>(), [Local(2), Local(4)]);
        assert_eq!(orders.above(Local(4)).count(), 0);
        orders.retain(|(a, b)| *a != Local(1) && *b != Local(1));
        assert_eq!(orders.iter().count(), 0);
    }
}
