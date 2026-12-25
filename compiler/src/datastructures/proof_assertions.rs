//! What the static proofs of hybrid borrow checking claim, in a form the interpreter can test while a program runs
//! (`oofc run --interpret --assert-proofs`, a testing mode of the compiler).
//!
//! A static proof removes a runtime check. Whether the proof is right shows only when its claim is false on some
//! run, and then often only as memory corruption long after the wrong step. This mode tests the claims themselves:
//!
//! - every check the analysis removed ([`ProofAssertions::proven`]) runs anyway, from the full instrumentation; when
//!   one fails, the proof that removed it was wrong;
//! - every object invariant the analysis proved ([`Invariant`]) is evaluated over the objects of the heap at the
//!   sync points where the analysis assumes it: when a function with a window of its own is entered, and when a
//!   call returns whose return is a sync point;
//! - the facts it proved of functions ([`EntryFact`], [`ReturnFact`]) are evaluated when those functions are
//!   entered and return.
//!
//! An assertion that fails is a wrong proof even where no removed check would have failed yet.

use std::collections::BTreeSet;

use super::ir::mir::{InstrId, Local};
use super::types::def::DefId;
use super::types::ty::TyId;

/// A field of a struct: the struct and the field's number.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Field {
    pub strukt: TyId,
    pub field: u32,
}

/// An object invariant the analysis proved. "Object" means a value of a struct type in the heap: an object of its
/// own (`new`), or a struct stored in one (in a field, or as an element of a growable or fixed array in a field).
/// An object *holds* another one if one of its owner fields owns it (directly, or as an element of an array of
/// owners in the field), or if it stores it as a struct value. *Below* is the transitive closure of *held by*.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Invariant {
    /// `when == none ⇒ then == none` in every object of `strukt`
    NoneTogether { strukt: TyId, when: u32, then: u32 },
    /// the target of every `holder` link has `target == none`
    End { holder: Field, target: Field },
    /// no two objects hold a pointer to the same object in the field
    Unique(Field),
    /// an object `m` whose `back` points to `p` is what `p.forward` points to
    Mirror { back: Field, forward: Field },
    /// an object `m` whose `back` points to `p` (a `forward` struct) is what one of the owner fields `fields` of
    /// `p` points to
    MirrorAny { back: Field, forward: TyId, fields: Vec<u32> },
    /// the target of the link is below the object holding the link
    Owned(Field),
    /// an object that some object holds has `none` in the field or a link to its holder
    Up(Field),
    /// an object that no object holds has `none` in the field (but for the objects passed on at the sync point: the
    /// arguments of the function entered, the result of the one returning)
    Detached(Field),
    /// the target of the link is below the object holding the link, or no object holds it
    OwnedOrFree(Field),
    /// every link in the index field (a growable array of links, or of such arrays) points below its object
    ElemOwned(Field),
    /// no two links in one bucket of the index field (of a flat index: in the array) point to objects with equal
    /// values in the scalar field `key`
    ElemDistinct { index: Field, key: u32 },
    /// no two elements of the growable array of owners own objects with equal values in the scalar field `key`
    ArrDistinct { array: Field, key: u32 },
    /// every link in the flat index field `index` of an object that is an element of the array of owners `array`
    /// of some object points to an element of that object's array of owners `into`
    ElemIn { index: Field, array: Field, into: Field },
    /// `x` links to `y` in the flat index field `fwd` as often as `y` links to `x` in `back`
    ElemMirror { fwd: Field, back: Field },
    /// every element `k` of every bag of the type `bag` (a growable array of links that lives in variables) links
    /// to an object whose `usize` field `pos` holds `k`, and no object is an element of two bags
    BackIndex { bag: TyId, pos: Field },
    /// an object whose `link` is set is held in the `holder` field of an object that owns the link's target in its
    /// `target` field
    Beside { link: Field, holder: Field, target: Field },
    /// an object whose `link` is set is an element of the owning index `index` of an object that has the link's
    /// target among the elements of that index too
    BesideIn { link: Field, index: Field },
    /// the link of an object, if set, points to an element of the object's own owning index `index`
    OwnedIn { link: Field, index: Field },
}

/// A fact about a function's parameters when it is entered.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum EntryFact {
    /// the object the parameter points to has `none` in the field
    None { param: Local, field: u32 },
    /// a link in `below` points below the object `holder` denotes (the struct it holds, or its pointer's target)
    Below { below: Local, holder: Local },
}

/// A fact about a function's result when it returns.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum ReturnFact {
    /// the object the result points to has `none` in the field
    None { field: u32 },
    /// the object the result points to holds in the scalar field the value of the scalar parameter
    Key { field: u32, param: Local },
    /// the link the function returns points below the object the parameter denotes
    Below { holder: Local },
    /// every link of the class to the object the result owns is held by the object the parameter denotes, or by
    /// an object it is below
    Linked { class: Field, param: Local },
}

/// The claims of the static proofs of a program ([`self`]).
#[derive(Debug, Clone, Default)]
pub struct ProofAssertions {
    /// the runtime checks the analysis removed
    pub proven: BTreeSet<InstrId>,
    /// the object invariants the analysis proved
    pub invariants: Vec<Invariant>,
    /// the functions whose entry is a sync point: the invariants and the entry facts hold when they are entered
    pub entered_synced: BTreeSet<DefId>,
    /// the functions whose return is a sync point: the invariants and the return facts hold when they return
    /// (a function that every caller executes through is none: no window starts behind its calls, and the analysis
    /// neither assumes nor establishes its return facts)
    pub returned_synced: BTreeSet<DefId>,
    /// the facts of functions at their entries (of the functions in `entered_synced` only: elsewhere the analysis
    /// does not assume them)
    pub entry_facts: Vec<(DefId, EntryFact)>,
    /// the facts of functions at their returns (likewise of the functions in `returned_synced` only)
    pub return_facts: Vec<(DefId, ReturnFact)>,
    /// the kinds of proven facts this mode does not evaluate, each with the reason
    pub unevaluated: Vec<String>,
}

impl ProofAssertions {
    /// The types the claims name.
    pub fn types(&self) -> BTreeSet<TyId> {
        let mut out = BTreeSet::new();
        for inv in &self.invariants {
            let fields = match inv {
                Invariant::NoneTogether { strukt, .. } => {
                    out.insert(*strukt);
                    Vec::new()
                }
                Invariant::End { holder, target } => vec![*holder, *target],
                Invariant::Unique(f)
                | Invariant::Owned(f)
                | Invariant::Up(f)
                | Invariant::Detached(f)
                | Invariant::OwnedOrFree(f)
                | Invariant::ElemOwned(f) => vec![*f],
                Invariant::Mirror { back, forward } => vec![*back, *forward],
                Invariant::MirrorAny { back, forward, .. } => {
                    out.insert(*forward);
                    vec![*back]
                }
                Invariant::ElemDistinct { index: f, .. } | Invariant::ArrDistinct { array: f, .. } => vec![*f],
                Invariant::ElemIn { index, array, into } => vec![*index, *array, *into],
                Invariant::ElemMirror { fwd, back } => vec![*fwd, *back],
                Invariant::BackIndex { bag, pos } => {
                    out.insert(*bag);
                    vec![*pos]
                }
                Invariant::Beside { link, holder, target } => vec![*link, *holder, *target],
                Invariant::BesideIn { link, index } | Invariant::OwnedIn { link, index } => vec![*link, *index],
            };
            out.extend(fields.iter().map(|f| f.strukt));
        }
        for (_, fact) in &self.return_facts {
            if let ReturnFact::Linked { class, .. } = fact {
                out.insert(class.strukt);
            }
        }
        out
    }
}
