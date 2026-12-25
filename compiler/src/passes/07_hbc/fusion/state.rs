//! The dataflow state of count fusion: which slots hold the same link, and which of these links have a count
//! that differs from the fully instrumented program's (*tokens*).

use std::collections::{BTreeMap, BTreeSet};

use super::owned::Owned;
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

/// Slots that hold the same link, with the tokens of that link: any number of deficits, or one surplus.
///
/// The carriers of the deficits of a state are pairwise disjoint, and on every path that reaches the state each
/// deficit has a carrier of its own that holds the link without its count. So a link with `n` deficits has at
/// least `n` links more in the fully instrumented program, and its count here is not negative.
#[derive(Debug, Clone, PartialEq, Default)]
pub(crate) struct Class {
    pub members: BTreeSet<Slot>,
    pub tokens: Vec<Token>,
}

impl Class {
    fn carries(&self, slot: &Slot) -> bool {
        self.tokens.iter().any(|t| t.carriers.contains(slot))
    }
}

/// The value of a slot, apart from the name of the slot: a write may change what the name stands for.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Held {
    /// `none`, or a link without a count ([`State::none`])
    None,
    /// the link of the class, by its index (valid until [`State::normalize`])
    Class(usize),
}

#[derive(Debug, Clone, PartialEq, Default)]
pub(crate) struct State {
    /// disjoint classes; kept sorted, without the classes that say nothing (see [`State::normalize`])
    pub classes: Vec<Class>,
    /// slots known to hold a value without a count: `none`, or a link created into a local that carries no header
    /// (its root is null, so the runtime does nothing when it is retained or released)
    pub none: BTreeSet<Slot>,
    /// slots known to hold a link that is counted here as in the fully instrumented program, and that is the
    /// carrier of no token: a local whose retain stays, a parameter that arrives with its count, a slot in memory
    /// whose link was read while no carrier could be the same storage. A token whose class has such a slot is
    /// *covered*: the count of its root is not zero, with or without the updates left out
    pub counted: BTreeSet<Slot>,
    /// the counted slots whose retain stays only to cover the deficits its class had when it ran. Leaving out
    /// their release would wait for a retain that is not to come; it stays as well, so that both can be fused
    /// once the other deficits are known to be none
    pub second: BTreeSet<Slot>,
    /// `u1` locals holding the result of `is_some` on a slot
    pub tests: BTreeMap<Local, Slot>,
    /// the heap objects that locals of the body own
    pub owned: Owned,
}

/// Takes the tokens satisfying `pred` out of the list.
fn take_where(tokens: &mut Vec<Token>, pred: impl Fn(&Token) -> bool) -> Vec<Token> {
    let (taken, kept) = std::mem::take(tokens).into_iter().partition(pred);
    *tokens = kept;
    taken
}

impl State {
    pub fn class_of(&self, slot: &Slot) -> Option<usize> {
        self.classes.iter().position(|c| c.members.contains(slot))
    }

    /// The class of the slot, created if the slot is in none.
    pub fn class_for(&mut self, slot: &Slot) -> usize {
        self.class_of(slot).unwrap_or_else(|| {
            self.classes.push(Class { members: BTreeSet::from([slot.clone()]), tokens: Vec::new() });
            self.classes.len() - 1
        })
    }

    /// What is known about the link in the slot; a slot in no class gets one of its own.
    pub fn held_by(&mut self, slot: &Slot) -> Held {
        match self.none.contains(slot) {
            true => Held::None,
            false => Held::Class(self.class_for(slot)),
        }
    }

    /// Records that the slot holds the link from now on, and no longer the one it was known to hold.
    pub fn hold(&mut self, slot: &Slot, held: Held) {
        self.forget(slot);
        match held {
            Held::None => _ = self.none.insert(slot.clone()),
            Held::Class(class) => _ = self.classes[class].members.insert(slot.clone()),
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

    /// The tokens of all classes.
    pub fn tokens(&self) -> impl Iterator<Item = &Token> {
        self.classes.iter().flat_map(|c| &c.tokens)
    }

    /// Whether the tokens of the class are covered: a slot of the class that carries none of them holds a counted
    /// link.
    pub fn covered(&self, class: usize) -> bool {
        let class = &self.classes[class];
        class.members.iter().any(|m| self.counted.contains(m) && !class.carries(m))
    }

    /// The deficit that has the slot among its carriers: the indices of its class and of the token in it.
    pub fn carried_by(&self, slot: &Slot) -> Option<(usize, usize)> {
        let carried = |c: &Class| c.tokens.iter().position(|t| t.carriers.contains(slot));
        self.classes.iter().enumerate().find_map(|(i, c)| Some((i, carried(c)?)))
    }

    /// Takes out the tokens satisfying `pred`.
    pub fn take_tokens(&mut self, pred: impl Fn(&Token) -> bool) -> Vec<Token> {
        self.classes.iter_mut().flat_map(|c| take_where(&mut c.tokens, &pred)).collect()
    }

    /// Takes out the tokens of one class that satisfy `pred`.
    pub fn take_class_tokens(&mut self, class: usize, pred: impl Fn(&Token) -> bool) -> Vec<Token> {
        take_where(&mut self.classes[class].tokens, pred)
    }

    /// Takes out the deficits that share a carrier with another one: which of them the slot carries is not known.
    pub fn take_overlapping(&mut self) -> Vec<Token> {
        let (mut seen, mut twice) = (BTreeSet::new(), BTreeSet::new());
        for carrier in self.tokens().flat_map(|t| &t.carriers) {
            if !seen.insert(carrier) {
                twice.insert(carrier.clone());
            }
        }
        if twice.is_empty() {
            return Vec::new();
        }
        self.take_tokens(|t| !t.carriers.is_disjoint(&twice))
    }

    /// Drops the classes that say nothing (fewer than two members and no token) and sorts the rest. Returns the
    /// tokens that lost their class: the link they stand for is in no slot any more.
    pub fn normalize(&mut self) -> Vec<Token> {
        let mut lost = Vec::new();
        self.classes.retain_mut(|c| {
            if c.members.is_empty() {
                lost.append(&mut c.tokens);
            }
            c.tokens.sort_by(|a, b| (&a.carriers, &a.items).cmp(&(&b.carriers, &b.items)));
            c.members.len() > 1 || !c.tokens.is_empty()
        });
        self.classes.sort_by(|a, b| a.members.cmp(&b.members));
        lost
    }

    /// The state that holds on both `self` and `other` (a join of control flow). Slots stay in a class if they
    /// hold the same link on both sides. A token stays if both sides have one for that link ([`merged`]), or if
    /// the link is `none` on the other side (where no count was left out, because `none` has none). Returns the
    /// state and the tokens of either side that did not stay.
    ///
    /// The carriers of a merged token are those of both sides, so a carrier need not hold the token's link on
    /// every path. The slots of the class do; this is why only the release of a slot of the class can settle a
    /// deficit (`Walker::release`).
    pub fn meet(&self, other: &State) -> (State, Vec<Token>) {
        let mut out = State::default();
        let unused = |classes: &[Class]| -> Vec<Vec<bool>> { classes.iter().map(|c| vec![false; c.tokens.len()]).collect() };
        let (mut used_a, mut used_b) = (unused(&self.classes), unused(&other.classes));
        for (i, a) in self.classes.iter().enumerate() {
            for (j, b) in other.classes.iter().enumerate() {
                let members: BTreeSet<Slot> = a.members.intersection(&b.members).cloned().collect();
                if !members.is_empty() {
                    let tokens = merged(&a.tokens, &b.tokens, &mut used_a[i], &mut used_b[j]);
                    out.classes.push(Class { members, tokens });
                }
            }
        }
        out.classes.extend(vacuous(&self.classes, &other.none, &mut used_a));
        out.classes.extend(vacuous(&other.classes, &self.none, &mut used_b));
        out.none = self.none.intersection(&other.none).cloned().collect();
        out.counted = self.counted.intersection(&other.counted).cloned().collect();
        out.second = self.second.union(&other.second).filter(|s| out.counted.contains(*s)).cloned().collect();
        out.tests = self.tests.iter().filter(|(l, s)| other.tests.get(l) == Some(s)).map(|(l, s)| (*l, s.clone())).collect();
        out.owned = self.owned.meet(&other.owned);
        let mut lost = left_over(&self.classes, &used_a);
        lost.extend(left_over(&other.classes, &used_b));
        lost.extend(out.take_overlapping());
        lost.extend(out.normalize());
        (out, lost)
    }
}

/// The tokens that no class of the joined state took.
fn left_over(classes: &[Class], used: &[Vec<bool>]) -> Vec<Token> {
    let free = |(c, used): (&Class, &Vec<bool>)| -> Vec<Token> {
        c.tokens.iter().zip(used).filter(|(_, u)| !**u).map(|(t, _)| t.clone()).collect()
    };
    classes.iter().zip(used).flat_map(free).collect()
}

/// The classes of the links of one side of a join that are `none` on the other side, with the tokens of that side
/// that are still free: a link that is `none` has no count, so nothing was left out for it there.
fn vacuous(classes: &[Class], none: &BTreeSet<Slot>, used: &mut [Vec<bool>]) -> Vec<Class> {
    let mut out = Vec::new();
    for (c, used) in classes.iter().zip(used) {
        let members: BTreeSet<Slot> = c.members.intersection(none).cloned().collect();
        if !members.is_empty() {
            let free = c.tokens.iter().zip(used.iter_mut()).filter_map(|(t, u)| (!std::mem::replace(u, true)).then(|| t.clone()));
            out.push(Class { members, tokens: free.collect() });
        }
    }
    out
}

/// One token for the count that `t` stands for on one side of a join and `u` on the other.
fn union(t: &Token, u: &Token) -> Token {
    let mut roots = t.roots.clone();
    roots.extend(&u.roots);
    Token {
        deficit: t.deficit,
        carriers: t.carriers.union(&u.carriers).cloned().collect(),
        items: t.items.union(&u.items).copied().collect(),
        roots,
    }
}

/// The tokens that the classes of one link have on both sides of a join (`a` on one side, `b` on the other;
/// `used` marks the tokens already taken). Two tokens of the same kind are one token after the join if they share
/// a carrier and neither shares one with a third token, or if they are the only tokens left on their sides. Which
/// tokens are paired does not matter for the counts (each side has as many deficits after the join as were
/// paired); it matters for the carriers, which must stay apart ([`State::take_overlapping`] drops what does not).
fn merged(a: &[Token], b: &[Token], used_a: &mut [bool], used_b: &mut [bool]) -> Vec<Token> {
    let shares = |t: &Token, u: &Token| t.deficit == u.deficit && !t.carriers.is_disjoint(&u.carriers);
    let mut out = Vec::new();
    let mut pair = |p: usize, q: usize, used_a: &mut [bool], used_b: &mut [bool]| {
        (used_a[p], used_b[q]) = (true, true);
        out.push(union(&a[p], &b[q]));
    };
    for p in (0..a.len()).filter(|p| !used_a[*p]).collect::<Vec<_>>() {
        let partners: Vec<usize> = (0..b.len()).filter(|q| !used_b[*q] && shares(&a[p], &b[*q])).collect();
        let [q] = partners.as_slice() else { continue };
        let rivals = (0..a.len()).filter(|r| !used_a[*r] && shares(&a[*r], &b[*q])).count();
        if rivals == 1 {
            pair(p, *q, used_a, used_b);
        }
    }
    let only = |used: &[bool]| {
        let mut free = (0..used.len()).filter(|k| !used[*k]);
        free.next().filter(|_| free.next().is_none())
    };
    if let (Some(p), Some(q)) = (only(used_a), only(used_b))
        && a[p].deficit == b[q].deficit
    {
        pair(p, q, used_a, used_b);
    }
    out
}
