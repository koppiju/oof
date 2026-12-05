//! The dataflow state of count fusion: which slots hold the same link, and which of these links have a count
//! that differs from the fully instrumented program's (*tokens*).

use std::collections::{BTreeMap, BTreeSet};

use super::slots::Slot;
use crate::datastructures::ir::mir::Local;
use crate::datastructures::types::def::DefId;
use crate::passes::hbc::types::TySet;

/// A statement of a body.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) struct Loc {
    pub def: DefId,
    pub block: u32,
    pub stmt: u32,
}

/// One end of a fused pair: a count update that fusion removes if everything it is linked with can go as well.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum Item {
    /// a retain statement
    Retain(Loc),
    /// the release of one link (by the index of its link path) of one member of a destruction group
    Release(Loc, u32, u32),
    /// the link parameter (by index) of a function arrives without its count: the callers do not retain the
    /// argument and the function does not release the parameter
    Param(DefId, u32),
    /// the link a function returns comes without its count: the function does not retain it and the callers do
    /// not release it
    Result(DefId),
}

/// A link whose count differs by one from the count in the fully instrumented program.
#[derive(Debug, Clone, PartialEq)]
pub(crate) struct Token {
    /// the count is one too low (a retain was left out and its release is still to come); otherwise one too high
    /// (a release was left out and a retain of the same link is still to come)
    pub deficit: bool,
    /// of a deficit: the slots of which one holds the link that was not counted. As long as none of them is
    /// released, overwritten or moved to where the analysis cannot see it, the root has at least this one link
    /// more in the fully instrumented program, so its count here is not negative
    pub carriers: BTreeSet<Slot>,
    /// the count updates left out so far
    pub items: BTreeSet<Item>,
    /// the root types the link may point into
    pub roots: TySet,
}

/// Slots that hold the same link, with the token of that link.
#[derive(Debug, Clone, PartialEq, Default)]
pub(crate) struct Class {
    pub members: BTreeSet<Slot>,
    pub token: Option<Token>,
}

#[derive(Debug, Clone, PartialEq, Default)]
pub(crate) struct State {
    /// disjoint classes; kept sorted, without the classes that say nothing (see [`State::normalize`])
    pub classes: Vec<Class>,
    /// slots known to hold `none`
    pub none: BTreeSet<Slot>,
    /// slots known to hold a link that is counted here as in the fully instrumented program, and that is the
    /// carrier of no token: a local whose retain stays, a parameter that arrives with its count, a slot in memory
    /// whose link was read while no carrier could be the same storage. A token whose class has such a slot is
    /// *covered*: the count of its root is not zero, with or without the updates left out
    pub counted: BTreeSet<Slot>,
    /// the counted slots whose retain stays only because the class had a deficit when it ran. Leaving out their
    /// release would wait for a retain that is not to come; it stays as well, so that both can be fused once the
    /// other deficit is known to be none
    pub second: BTreeSet<Slot>,
    /// `u1` locals holding the result of `is_some` on a slot
    pub tests: BTreeMap<Local, Slot>,
}

impl State {
    pub fn class_of(&self, slot: &Slot) -> Option<usize> {
        self.classes.iter().position(|c| c.members.contains(slot))
    }

    /// The class of the slot, created if the slot is in none.
    pub fn class_for(&mut self, slot: &Slot) -> usize {
        self.class_of(slot).unwrap_or_else(|| {
            self.classes.push(Class { members: BTreeSet::from([slot.clone()]), token: None });
            self.classes.len() - 1
        })
    }

    /// Records that `dest` now holds the link `source` holds.
    pub fn equate(&mut self, dest: &Slot, source: &Slot) {
        if self.none.contains(source) {
            self.none.insert(dest.clone());
        } else {
            let class = self.class_for(source);
            self.classes[class].members.insert(dest.clone());
        }
    }

    /// Forgets what the slot holds.
    pub fn forget(&mut self, slot: &Slot) {
        self.none.remove(slot);
        self.counted.remove(slot);
        self.second.remove(slot);
        for class in &mut self.classes {
            class.members.remove(slot);
        }
    }

    /// Whether the token of the class is covered: a slot of the class other than its carriers holds a counted link.
    pub fn covered(&self, class: usize) -> bool {
        let class = &self.classes[class];
        let carrier = |slot: &Slot| class.token.as_ref().is_some_and(|t| t.carriers.contains(slot));
        class.members.iter().any(|m| self.counted.contains(m) && !carrier(m))
    }

    /// The index of the class whose deficit token has the slot among its carriers.
    pub fn carried_by(&self, slot: &Slot) -> Option<usize> {
        self.classes.iter().position(|c| c.token.as_ref().is_some_and(|t| t.carriers.contains(slot)))
    }

    /// Drops the classes that say nothing (fewer than two members and no token) and sorts the rest. Returns the
    /// tokens that lost their class: the link they stand for is in no slot any more.
    pub fn normalize(&mut self) -> Vec<Token> {
        let mut lost = Vec::new();
        self.classes.retain_mut(|c| {
            if c.members.is_empty() {
                lost.extend(c.token.take());
            }
            c.members.len() > 1 || c.token.is_some()
        });
        self.classes.sort_by(|a, b| a.members.cmp(&b.members));
        lost
    }

    /// The state that holds on both `self` and `other` (a join of control flow). Slots stay in a class if they
    /// hold the same link on both sides; a token stays if both sides have one for that link, or if the link is
    /// `none` on the other side (where no count was left out, because `none` has none). Returns the state and the
    /// tokens of either side that did not stay.
    ///
    /// The carriers of a token that stays are those of both sides: a carrier of one side need not hold the
    /// token's link on the paths of the other, where it may hold any link. The slots of the class hold the link
    /// on every path. So only the release of a slot of the class can settle a deficit (`Walker::release`).
    pub fn meet(&self, other: &State) -> (State, Vec<Token>) {
        let mut out = State::default();
        let (mut used_a, mut used_b) = (vec![false; self.classes.len()], vec![false; other.classes.len()]);
        for (i, a) in self.classes.iter().enumerate() {
            for (j, b) in other.classes.iter().enumerate() {
                let members: BTreeSet<Slot> = a.members.intersection(&b.members).cloned().collect();
                if members.is_empty() {
                    continue;
                }
                let token = match (&a.token, &b.token) {
                    (Some(t), Some(u)) if t.deficit == u.deficit && !used_a[i] && !used_b[j] => {
                        (used_a[i], used_b[j]) = (true, true);
                        let mut roots = t.roots.clone();
                        roots.extend(&u.roots);
                        Some(Token {
                            deficit: t.deficit,
                            carriers: t.carriers.union(&u.carriers).cloned().collect(),
                            items: t.items.union(&u.items).copied().collect(),
                            roots,
                        })
                    }
                    _ => None,
                };
                out.classes.push(Class { members, token });
            }
        }
        // a link that is `none` on one side: its class and token on the other side stay
        let mut vacuous = |classes: &[Class], none: &BTreeSet<Slot>, used: &mut [bool]| {
            for (i, c) in classes.iter().enumerate() {
                let members: BTreeSet<Slot> = c.members.intersection(none).cloned().collect();
                if !members.is_empty() {
                    let token = c.token.clone().filter(|_| !std::mem::replace(&mut used[i], true));
                    out.classes.push(Class { members, token });
                }
            }
        };
        vacuous(&self.classes, &other.none, &mut used_a);
        vacuous(&other.classes, &self.none, &mut used_b);
        out.none = self.none.intersection(&other.none).cloned().collect();
        out.counted = self.counted.intersection(&other.counted).cloned().collect();
        out.second = self.second.union(&other.second).filter(|s| out.counted.contains(*s)).cloned().collect();
        out.tests = self.tests.iter().filter(|(l, s)| other.tests.get(l) == Some(s)).map(|(l, s)| (*l, s.clone())).collect();
        let unused = |classes: &[Class], used: &[bool]| -> Vec<Token> {
            classes.iter().zip(used).filter(|(_, u)| !**u).filter_map(|(c, _)| c.token.clone()).collect()
        };
        let mut lost = unused(&self.classes, &used_a);
        lost.extend(unused(&other.classes, &used_b));
        lost.extend(out.normalize());
        (out, lost)
    }
}
