//! The proven invariants and facts as claims the interpreter tests while the program runs
//! ([`crate::datastructures::proof_assertions`]).

use super::{Candidate, Candidates, Fact, FieldRef, Slots, field_set};
use crate::datastructures::ir::mir::Body;
use crate::datastructures::proof_assertions::{EntryFact, Field, Invariant, ProofAssertions, ReturnFact};
use crate::datastructures::types::def::DefId;
use crate::utils::fx_hash::FxHashMap;

impl Candidates {
    /// The claims of the proven invariants and facts, with the sync points of the functions of `bodies`. The
    /// removed checks ([`ProofAssertions::proven`]) are the caller's to add.
    pub(crate) fn assertions(&self, bodies: &FxHashMap<DefId, Body>) -> ProofAssertions {
        let mut out = ProofAssertions::default();
        let mut placed = false;
        for c in &self.set {
            match invariant(c) {
                Some(i) => out.invariants.push(i),
                None => placed = true,
            }
        }
        if placed {
            out.unevaluated.push("the placement of index elements (`ElemPlaced`): it calls the placement function".into());
        }
        // (without invariants the window check does nothing: it neither assumes nor establishes facts)
        if self.is_empty() {
            return out;
        }
        // (a call of a stable function, or of `swap_remove` on an index, is a statement of the caller's window: the
        // caller establishes nothing for it)
        let statement = |f: &DefId| self.indexes.stable.contains(f) || self.indexes.swap_remove.contains(f);
        out.entered_synced = bodies.keys().copied().filter(|f| self.hold_at_entry(*f) && !statement(f)).collect();
        out.returned_synced = bodies.keys().copied().filter(|f| self.hold_behind(*f)).collect();
        let mut loop_heads = false;
        let mut index_returns = false;
        for fact in self.contracts.facts.values().flat_map(|facts| facts.iter()) {
            match *fact {
                Fact::EntryNone(f, param, field) => out.entry_facts.push((f, EntryFact::None { param, field })),
                Fact::Entry(f, r) => out.entry_facts.push((f, EntryFact::Below { below: r.below, holder: r.holder })),
                Fact::ReturnNone(f, field) => out.return_facts.push((f, ReturnFact::None { field })),
                Fact::ReturnKey(f, field, param) => out.return_facts.push((f, ReturnFact::Key { field, param })),
                Fact::Return(f, holder) => out.return_facts.push((f, ReturnFact::Below { holder })),
                Fact::ReturnLinked(f, class, param) => {
                    out.return_facts.push((f, ReturnFact::Linked { class: field(class), param }));
                }
                Fact::ReturnIx(..) => index_returns = true,
                Fact::Head(..) | Fact::HeadField(..) | Fact::View(..) | Fact::HeadIx(..) => loop_heads = true,
            }
        }
        if loop_heads {
            out.unevaluated.push(
                "the facts of loop heads: their blocks are those of the bodies as the analysis executes them, with \
                 the callees it executes through copied in, not those the program runs"
                    .into(),
            );
        }
        if index_returns {
            out.unevaluated.push("the facts of returns about index contents (`ReturnIx`)".into());
        }
        out.entry_facts.sort();
        out.return_facts.sort();
        out
    }
}

fn field(f: FieldRef) -> Field {
    Field { strukt: f.strukt, field: f.field }
}

/// The claim of a proven candidate, if the interpreter evaluates it.
fn invariant(c: &Candidate) -> Option<Invariant> {
    Some(match *c {
        Candidate::NoneTogether { strukt, when, then } => Invariant::NoneTogether { strukt, when, then },
        Candidate::End { holder, target } => Invariant::End { holder: field(holder), target: field(target) },
        Candidate::Unique(f) => Invariant::Unique(field(f)),
        Candidate::Mirror { back, forward } => Invariant::Mirror { back: field(back), forward: field(forward) },
        Candidate::MirrorAny { back, forward, fields } => {
            Invariant::MirrorAny { back: field(back), forward, fields: field_set(fields).collect() }
        }
        Candidate::Owned(f) => Invariant::Owned(field(f)),
        Candidate::Up(f) => Invariant::Up(field(f)),
        Candidate::Detached(f) => Invariant::Detached(field(f)),
        Candidate::OwnedOrFree(f) => Invariant::OwnedOrFree(field(f)),
        Candidate::ElemOwned(f) => Invariant::ElemOwned(field(f)),
        Candidate::ElemDistinct { index, key } => Invariant::ElemDistinct { index: field(index), key },
        Candidate::BackIndex { bag, pos } => Invariant::BackIndex { bag, pos: field(pos) },
        Candidate::Beside { link, holder, target, slots: Slots::Owner } => {
            Invariant::Beside { link: field(link), holder: field(holder), target: field(target) }
        }
        // (`holder == target`: one index holds both)
        Candidate::Beside { link, holder, slots: Slots::Index, .. } => Invariant::BesideIn { link: field(link), index: field(holder) },
        Candidate::OwnedIn { link, index } => Invariant::OwnedIn { link: field(link), index: field(index) },
        Candidate::ArrDistinct { array, key } => Invariant::ArrDistinct { array: field(array), key },
        Candidate::ElemIn { index, array, into } => {
            Invariant::ElemIn { index: field(index), array: field(array), into: field(into) }
        }
        Candidate::ElemMirror { fwd, back } => Invariant::ElemMirror { fwd: field(fwd), back: field(back) },
        Candidate::ElemPlaced { .. } => return None,
    })
}
