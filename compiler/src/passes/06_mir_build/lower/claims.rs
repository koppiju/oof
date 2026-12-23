//! Conditions proven where they are written (D215; book: `conditions.md`): the statement `ensure c` and loop
//! invariants. Both become [`StatementKind::CondObligation`]s that hybrid borrow checking proves (`hbc::conditions`);
//! they never generate code that checks them.
//!
//! - `ensure c` is an obligation where it is written; afterwards its conjuncts are facts.
//! - A loop invariant is an obligation on every edge into the loop's head: before the loop
//!   ([`InvariantSite::Entry`]) and where an iteration ends and the next one starts — the end of the body and every
//!   `continue`, after the scopes of the body are exited, so that their destructors have run
//!   ([`InvariantSite::Iteration`]). At the head it is assumed ([`InvariantSite::Head`]): nothing else enters the head,
//!   so it holds there whenever those obligations are proven (by induction over the iterations; a path that leaves
//!   the loop — `break`, `return`, an error — enters no head). The code after the loop is reached from the head (the
//!   loop's test failed) or by `break`, where only what holds at the `break` is known.
//! - The variable of a `for` loop over a range is, at the head, the counter: the value of the iteration about to
//!   start. An invariant that reads it is proven after the counter is incremented: every path into the next
//!   iteration runs the loop's latch itself, followed by the obligation (see [`CountLatch`]).
//!
//! A loop invariant written with `assume` (D-2026-12-21j) is checked at the head instead, on entry and after every
//! iteration, before the loop's test ([`Builder::assume_with`]). The obligations at the other sites stay, as
//! [`ObligationReason::Assumed`]: hybrid borrow checking only tries them, and proven they make the check redundant.
//!
//! Facts: a conjunct that reads no link target and no global and calls no function is evaluated and branched on, with
//! an unreachable `false` edge, as the conditions of variables after writes: every analysis learns it (bounds,
//! overflow and division checks). The C compiler drops the evaluation. Its arithmetic is evaluated without checks,
//! which [`Builder::fact`] allows only where a proof shows it defined (`hbc::conditions::terms`). The other
//! conjuncts are facts of the conditions analysis only (the obligation is one there).

use std::cell::RefCell;
use std::rc::Rc;

use super::Builder;
use super::loops::CountLatch;
use crate::datastructures::ir::hir::{Claim, ExprId, ExprKind, LocalId};
use crate::datastructures::ir::mir::{
    BlockId, CondObligation, InstrId, InvariantSite, Local, ObligationReason, Place, Projection, StatementKind,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::conditions::{CondExpr, Term, TermBase, TermStep};
use crate::datastructures::types::def::ModuleId;

/// The invariant of a loop being lowered, over the places of the body.
#[derive(Debug)]
pub(super) struct LoopInvariant {
    cond: CondExpr<Place>,
    text: String,
    declared: (ModuleId, Span),
    /// the latch of a counting loop whose invariant reads the loop's variable: every path into the next iteration
    /// runs it before the obligation
    count: Option<CountLatch>,
    /// the invariant as a condition checked at the head, if it is written with `assume`, with the variable of a
    /// counting loop and its counter, which the check reads for it
    check: Option<(ExprId, Option<(LocalId, Local)>)>,
    /// the sites of the check at the head (known once the head is lowered)
    sites: RefCell<Vec<InstrId>>,
}

impl LoopInvariant {
    /// Whether every path into the next iteration runs the loop's latch itself (see [`CountLatch`]).
    pub(super) fn runs_latch(&self) -> bool {
        self.count.is_some()
    }
}

impl Builder<'_, '_> {
    /// `ensure c`: the obligation, then the facts of `c`.
    pub(super) fn ensure(&mut self, claim: &Claim) {
        let cond = self.claim_cond(claim, None);
        let o = CondObligation { cond: cond.clone(), text: claim.cond.text.clone(), reason: ObligationReason::Ensure, written: Vec::new() };
        self.push(StatementKind::CondObligation(Box::new(o)));
        self.claim_facts(&cond);
    }

    /// The invariant `claim` of a loop, if it has one; `counter`: the variable of a counting loop with the latch
    /// that counts it (at the head the variable is the counter).
    pub(super) fn loop_invariant(
        &mut self,
        claim: Option<&Claim>,
        counter: Option<(LocalId, CountLatch)>,
    ) -> Option<Rc<LoopInvariant>> {
        let claim = claim?;
        let reads = |b: LocalId| claim.reads.iter().any(|r| matches!(self.hir.expr(*r).kind, ExprKind::Local(l) if l == b));
        let check = claim.check.map(|c| (c, counter.as_ref().map(|(b, latch)| (*b, latch.counter))));
        let (counted, count) = match counter {
            Some((b, latch)) if reads(b) => (Some((b, latch.counter)), Some(latch)),
            _ => (None, None),
        };
        let cond = self.claim_cond(claim, counted);
        let declared = (self.tcx.def_module(self.owner), claim.cond.span);
        let text = claim.cond.text.clone();
        Some(Rc::new(LoopInvariant { cond, text, declared, count, check, sites: RefCell::new(Vec::new()) }))
    }

    /// Enters the loop whose head is `header` from the current block: the obligation of the invariant `inv` (at the
    /// head of the loop, from the start of the loop, the current origin, to the end of the invariant), the jump to
    /// the head, and the head, where the invariant is checked if it is written with `assume` and holds.
    pub(super) fn enter_loop(&mut self, inv: Option<&LoopInvariant>, header: BlockId) {
        let Some(inv) = inv else {
            self.goto(header);
            self.cur = header;
            return;
        };
        let head = Span::new(self.origin.span.lo, inv.declared.1.hi.max(self.origin.span.lo));
        let entry = self.at_span(head, |this| this.invariant_obligation(inv, InvariantSite::Entry));
        self.goto(header);
        self.cur = header;
        if let Some((check, counted)) = inv.check {
            let bound: Vec<(LocalId, Place)> = counted.map(|(b, c)| (b, Place::local(c))).into_iter().collect();
            let sites = self.assume_with(check, &bound);
            self.set_assumed_sites(entry, sites.clone());
            *inv.sites.borrow_mut() = sites;
        }
        self.at_span(inv.declared.1, |this| {
            this.invariant_obligation(inv, InvariantSite::Head);
            this.claim_facts(&inv.cond);
        });
    }

    /// Ends an iteration of the loop with the invariant `inv` and starts the next one at `target` (the head, or the
    /// latch): at the end of the body or a `continue` (`by_continue`) at `at`. The scopes of the body are exited.
    pub(super) fn next_iteration(&mut self, inv: Option<&LoopInvariant>, at: Span, by_continue: bool, target: BlockId) {
        let Some(inv) = inv else { return self.goto(target) };
        let site = InvariantSite::Iteration { by_continue };
        match &inv.count {
            Some(latch) => {
                self.count_latch(latch);
                self.at_span(at, |this| this.invariant_obligation(inv, site));
                self.goto(latch.header);
            }
            None => {
                self.at_span(at, |this| this.invariant_obligation(inv, site));
                self.goto(target);
            }
        }
    }

    /// The block through which a loop with the invariant `inv` is left to `exit` without passing its head (after the
    /// last value of an included end): one that checks the invariant first if it is written with `assume`, as the
    /// head would (the code after the loop relies on it), else `exit` itself.
    pub(super) fn checked_exit(&mut self, inv: &LoopInvariant, exit: BlockId) -> BlockId {
        let Some((check, counted)) = inv.check else { return exit };
        let (saved, block) = (self.cur, self.new_block());
        self.cur = block;
        let at = self.at_span(inv.declared.1, |this| this.assumed_obligation(inv.cond.clone(), inv.text.clone()));
        let bound: Vec<(LocalId, Place)> = counted.map(|(b, c)| (b, Place::local(c))).into_iter().collect();
        let sites = self.assume_with(check, &bound);
        self.set_assumed_sites(at, sites);
        self.goto(exit);
        self.cur = saved;
        block
    }

    /// The span of the end of the loop body `body` (its closing brace), where an iteration ends.
    pub(super) fn end_of_body(&self, body: ExprId) -> Span {
        let span = self.hir.expr(body).span;
        Span::new(span.hi.saturating_sub(1).max(span.lo), span.hi)
    }

    /// The obligation of the invariant `inv` at the site `site`, only tried if the invariant is checked at the head
    /// (except at the head itself, where it is assumed); returns its location.
    fn invariant_obligation(&mut self, inv: &LoopInvariant, site: InvariantSite) -> (BlockId, usize) {
        let reason = match (&inv.check, site) {
            (Some(_), InvariantSite::Entry | InvariantSite::Iteration { .. }) => {
                ObligationReason::Assumed { sites: inv.sites.borrow().clone() }
            }
            _ => ObligationReason::Invariant { declared: inv.declared, site },
        };
        let o = CondObligation { cond: inv.cond.clone(), text: inv.text.clone(), reason, written: Vec::new() };
        self.push_obligation(o)
    }

    /// Pushes the obligation `o` and returns its location.
    pub(super) fn push_obligation(&mut self, o: CondObligation) -> (BlockId, usize) {
        self.push(StatementKind::CondObligation(Box::new(o)));
        (self.cur, self.body.blocks[self.cur.0 as usize].statements.len() - 1)
    }

    /// Pushes the obligation of the condition `cond` (written `text`) of an `assume`, before its checks; returns its
    /// location, where [`Self::set_assumed_sites`] sets the checks once they exist.
    pub(super) fn assumed_obligation(&mut self, cond: CondExpr<Place>, text: String) -> (BlockId, usize) {
        let reason = ObligationReason::Assumed { sites: Vec::new() };
        self.push_obligation(CondObligation { cond, text, reason, written: Vec::new() })
    }

    /// The condition of `claim` over the places of the body; `counted`: the variable of a counting loop, read as
    /// its counter.
    pub(super) fn claim_cond(&mut self, claim: &Claim, counted: Option<(LocalId, Local)>) -> CondExpr<Place> {
        let places: Vec<Place> = claim.reads.iter().map(|r| self.read_place(*r, counted)).collect();
        claim.cond.expr.map_terms(&mut |base, path, ty| {
            let place = match base {
                TermBase::Arg(i) => places[*i as usize].clone(),
                TermBase::Global(d) => Place::global(*d),
                TermBase::Var | TermBase::Result => unreachable!("a condition in a body reads locals and globals"),
            };
            Term::Place { base: place, path: path.to_vec(), ty }
        })
    }

    /// The place a condition in a body reads with the expression `e`: a local, possibly dereferenced (a lock binding,
    /// a variable a spawned block captures by link).
    fn read_place(&mut self, e: ExprId, counted: Option<(LocalId, Local)>) -> Place {
        match self.hir.expr(e).kind {
            ExprKind::Local(l) => match counted {
                Some((b, counter)) if b == l => Place::local(counter),
                _ => Place::local(self.local_of(l)),
            },
            ExprKind::Deref(x) => self.read_place(x, counted).project(Projection::Deref),
            _ => unreachable!("a condition in a body reads locals"),
        }
    }

    /// The facts of the condition `c` that every analysis learns (see the module documentation).
    fn claim_facts(&mut self, c: &CondExpr<Place>) {
        for conjunct in c.conjuncts().into_iter().filter(|c| reads_directly(c)) {
            self.fact(conjunct);
        }
    }
}

/// Whether the condition calls no function and reads neither a global nor through a link or owner: its evaluation
/// reads only locals of the body, which cannot need a check.
fn reads_directly(c: &CondExpr<Place>) -> bool {
    let mut direct = !c.has_calls();
    c.map_terms(&mut |base, path, ty| {
        direct &= base.global.is_none() && !base.projection.contains(&Projection::Deref) && !path.contains(&TermStep::Deref);
        Term::<()>::Place { base: (), path: Vec::new(), ty }
    });
    direct
}
