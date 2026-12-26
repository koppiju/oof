//! The test of the claims of static proofs while the program runs (`oofc run --interpret --assert-proofs`,
//! [`crate::datastructures::proof_assertions`]).
//!
//! The run is one of the full instrumentation. A check the analysis removed that fails here is a wrong proof
//! ([`Machine::check_failed`]). The proven object invariants are evaluated over a snapshot of the heap
//! ([`heap`]) when a function whose entry is a sync point is entered and when a call whose return is a sync point
//! returns; the facts of functions when they are entered and return. A claim that does not hold stops the run with
//! [`Stop::WrongProof`].
//!
//! Not at the sync points inside a destruction (a destructor the runtime calls, and what it calls): a structure
//! that is being destroyed is half gone, and the analysis judges destructions as a whole.
//!
//! The evaluation walks the heap, so it costs time in the number of objects at every sync point. To keep a run
//! within a constant factor of its time without the test, a sync point is skipped while the work spent on the test
//! exceeds a budget that grows with the steps the program executes ([`WORK_PER_STEP`], [`FIRST_WORK`]).

mod claims;
mod heap;

use self::heap::Heap;

use std::sync::Arc;

use super::Machine;
use crate::datastructures::ir::mir::{Body, InstrId, Local, RETURN_PLACE};
use crate::datastructures::proof_assertions::{EntryFact, Field, ProofAssertions, ReturnFact};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::interpreter::limits::{Run, Stop};
use crate::interpreter::memory::Addr;
use crate::utils::fx_hash::FxHashMap;
use crate::utils::items;

/// The work (values visited, objects times the claims) the test may spend before the program has executed any
/// step: a small program is tested at every sync point. (A unit of work costs a few steps' time.)
const FIRST_WORK: u64 = 5_000_000;

/// The work the test may spend more for every step the program executes.
const WORK_PER_STEP: u64 = 2;

/// The state of the test of the claims during a run.
#[derive(Debug)]
pub(crate) struct Proofs {
    pub(crate) claims: Arc<ProofAssertions>,
    /// the objects of their own the program allocated, by allocation, with their types
    pub(crate) allocated: FxHashMap<u32, TyId>,
    /// the claimed facts, by function
    entry_facts: FxHashMap<DefId, Vec<EntryFact>>,
    return_facts: FxHashMap<DefId, Vec<ReturnFact>>,
    /// the work spent on the test so far ([`WORK_PER_STEP`])
    work: u64,
    /// how the snapshot walks the values of each type met so far
    shapes: FxHashMap<TyId, heap::Shape>,
    /// the locals of each function met so far whose struct values may hold objects, with their offsets and types
    struct_locals: FxHashMap<DefId, std::rc::Rc<[(u64, TyId)]>>,
}

impl Proofs {
    pub(crate) fn new(claims: Arc<ProofAssertions>) -> Proofs {
        let mut entry_facts: FxHashMap<DefId, Vec<_>> = FxHashMap::default();
        for (f, fact) in &claims.entry_facts {
            entry_facts.entry(*f).or_default().push(*fact);
        }
        let mut return_facts: FxHashMap<DefId, Vec<_>> = FxHashMap::default();
        for (f, fact) in &claims.return_facts {
            return_facts.entry(*f).or_default().push(*fact);
        }
        Proofs {
            claims,
            allocated: FxHashMap::default(),
            entry_facts,
            return_facts,
            work: 0,
            shapes: FxHashMap::default(),
            struct_locals: FxHashMap::default(),
        }
    }

    /// Whether the check `id` was removed by a static proof.
    pub(crate) fn proven(&self, id: InstrId) -> bool {
        self.claims.proven.contains(&id)
    }
}

/// Where a claim is evaluated.
#[derive(Debug, Clone, Copy)]
pub(crate) enum At {
    Entry(DefId),
    Return(DefId),
}

impl<'a> Machine<'a> {
    /// Records the object of type `ty` that `new` allocated at `object`.
    pub(crate) fn proofs_allocated(&mut self, object: Addr, ty: TyId) {
        if let Some(p) = &mut self.proofs {
            p.allocated.insert(object.alloc(), ty);
        }
    }

    /// The run of a removed check that fails: the proof that removed it is wrong.
    pub(crate) fn wrong_check_proof(&self, id: InstrId, failure: &Stop) -> Option<Stop> {
        let proofs = self.proofs.as_ref()?;
        if !proofs.proven(id) {
            return None;
        }
        let item = items::item_path(self.program, id.item);
        Some(Stop::WrongProof(format!(
            "the check {id} in `{item}` was removed by a static proof, but fails here:\n{}",
            failure.message().trim_end()
        )))
    }

    /// The claims at the entry of the function of `body`, whose parameters hold their arguments, if its entry is a
    /// sync point: its entry facts and the invariants. Only for a call of the program.
    pub(crate) fn proofs_at_entry(&mut self, body: &'a Body) -> Run<()> {
        let f = body.owner;
        // (a claimed fact holds at every entry, also of a function whose calls are no sync points: a fact that no
        // call establishes shows here)
        let facts = self.proofs.as_ref().and_then(|p| p.entry_facts.get(&f).cloned()).unwrap_or_default();
        let tested = |c: &ProofAssertions| !facts.is_empty() || c.entered_synced.contains(&f);
        let Some(heap) = self.sync_point(body, tested, body.args().collect()) else { return Ok(()) };
        for fact in &facts {
            self.entry_fact(body, &heap, *fact)?;
        }
        match &self.proofs {
            Some(p) if p.claims.entered_synced.contains(&f) => self.invariants_hold(At::Entry(f), &heap),
            _ => Ok(()),
        }
    }

    /// The claims at a return of the function of `body`, before its frame is gone, if its return is a sync point:
    /// its return facts and the invariants. Only for a call of the program.
    pub(crate) fn proofs_at_return(&mut self, body: &'a Body) -> Run<()> {
        if self.frame().return_to.is_none() {
            return Ok(());
        }
        let f = body.owner;
        let Some(heap) = self.sync_point(body, |c| c.returned_synced.contains(&f), vec![RETURN_PLACE]) else {
            return Ok(());
        };
        let facts = self.proofs.as_ref().and_then(|p| p.return_facts.get(&f).cloned()).unwrap_or_default();
        for fact in facts {
            self.return_fact(body, &heap, fact)?;
        }
        self.invariants_hold(At::Return(f), &heap)
    }

    /// The snapshot of the heap at a sync point of the frame of `body`, whose locals `transit` hold what is passed
    /// on there; `None` if the point is none (`synced`), or the claims are not evaluated here or now
    /// ([`Self::evaluates_here`], [`WORK_PER_STEP`]).
    fn sync_point(&mut self, body: &Body, synced: impl Fn(&ProofAssertions) -> bool, transit: Vec<Local>) -> Option<Heap> {
        let evaluates = self.evaluates_here();
        let p = self.proofs.as_mut()?;
        if !evaluates || !synced(&p.claims) {
            return None;
        }
        if p.work > FIRST_WORK + WORK_PER_STEP * self.steps {
            return None;
        }
        let claims = p.claims.invariants.len() as u64 + 1;
        let mut heap = self.heap_snapshot();
        heap.transit = transit.into_iter().filter_map(|l| self.local_object(body, l)).collect();
        let p = self.proofs.as_mut()?;
        p.work += (p.allocated.len() + self.frames.len()) as u64 + heap.visits + heap.objects.len() as u64 * claims;
        Some(heap)
    }

    /// Whether claims are evaluated now: not inside a destruction or another call the runtime makes, and not while
    /// several tasks run (the invariants are not inferred for programs with threads).
    fn evaluates_here(&self) -> bool {
        self.tasks.len() == 1 && self.tasks[self.current].nested == 0
    }

    /// Evaluates the invariants over the heap at a sync point.
    fn invariants_hold(&mut self, at: At, heap: &Heap) -> Run<()> {
        let Some(p) = &self.proofs else { return Ok(()) };
        let claims = p.claims.clone();
        for inv in &claims.invariants {
            if let Some(why) = self.violation(heap, inv) {
                return Err(self.claim_fails(&format!("the invariant {}", self.describe(inv)), at, &why));
            }
        }
        Ok(())
    }

    /// The stop for a claim that does not hold `at`: `why` says how.
    fn claim_fails(&self, claim: &str, at: At, why: &str) -> Stop {
        let (verb, f) = match at {
            At::Entry(f) => ("is entered", f),
            At::Return(f) => ("returns", f),
        };
        let item = items::item_path(self.program, f);
        let (file, line, col) = items::location(self.program, self.frame().module, self.span.lo);
        Stop::WrongProof(format!("{claim} was proven, but does not hold when `{item}` {verb} ({file}:{line}:{col}): {why}"))
    }

    /// `Struct.field` as the program writes it.
    fn field_name(&self, f: Field) -> String {
        let strukt = self.layouts.ty_text(f.strukt);
        let name = match self.layouts.kind(f.strukt) {
            TyKind::Struct { def, .. } => self.typed.structs.get(def).and_then(|s| s.fields.get(f.field as usize)).map(|x| x.name.clone()),
            _ => None,
        };
        format!("{strukt}.{}", name.unwrap_or_else(|| f.field.to_string()))
    }

    /// The type of the field.
    fn field_ty(&self, f: Field) -> Option<TyId> {
        match self.layouts.kind(f.strukt) {
            TyKind::Struct { def, .. } => self.layouts.struct_field(*def, f.field as usize),
            _ => None,
        }
    }

    /// The address of the field of the object `o`.
    fn field_addr(&mut self, o: Addr, f: Field) -> Addr {
        o.offset_by(self.layouts.field_offset(f.strukt, f.field))
    }

    /// The pointer in the field of the object `o` ([`Machine::pointer_at`]).
    fn field_pointer(&mut self, o: Addr, f: Field) -> Option<Option<Addr>> {
        let ty = self.field_ty(f)?;
        let at = self.field_addr(o, f);
        self.pointer_at(at, ty)
    }

    /// The scalar in the field of the object `o`, if it is one.
    fn field_scalar(&mut self, o: Addr, f: Field) -> Option<u64> {
        let ty = self.field_ty(f)?;
        let scalar = self.layouts.scalar(ty)?;
        let at = self.field_addr(o, f);
        self.mem.read_uint(at, scalar.size).ok()
    }
}
