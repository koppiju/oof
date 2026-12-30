//! Whether a guard can change the value its `match` has tested (`mir_build::lower::guards`; book: `expr/match.md`,
//! "Guards").
//!
//! A check behind a guard ([`GuardClaim`]) is reached only if one of the places that the tests of the value read holds
//! another value than when the lifetime of the claim's local `start` began. It is **proven** if no statement or call on
//! any path from there to the check may write one of the places, or a pointer or an index on the way to it
//! ([`StorageWrites`]). Otherwise the check is **residual**, and its reason names the first such instruction found.
//!
//! In the same way the *view* a guard holds of the matched value while it links to a part of it is left out if nothing
//! between its registration and its release may write the value or the way to it ([`idle_views`]): no access can conflict
//! with it then.
//!
//! The paths to a check are followed backwards from it. Each one ends at the start of the lifetime; one that arrives at
//! the entry of the body instead (the start of the lifetime was not found) proves nothing.

use super::storage_writes::{BodyWrites, Kept, StorageWrites};
use crate::datastructures::instrumentation::{Reason, ReasonKind, Verdict, ViewHolder};
use crate::datastructures::ir::mir::{
    BlockId, Body, Callee, GuardClaim, InstrId, Place, RtOpKind, Statement, StatementKind, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::passes::mir_build::{predecessors, successors};
use crate::passes::resolver::Program;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};
use crate::utils::items::item_path;

/// The views of guards, with their releases, during which nothing may write what they protect. (The releases of one place
/// end the views of all guards on it: they stay if one of these does.)
pub(crate) fn idle_views(program: &Program, writes: &StorageWrites, bodies: &FxHashMap<DefId, Body>) -> Vec<InstrId> {
    let mut out = Vec::new();
    for (def, body) in bodies {
        let (mut enters, mut exits) = (Vec::new(), Vec::new());
        for (b, bb) in body.blocks.iter().enumerate() {
            for (k, st) in bb.statements.iter().enumerate() {
                let StatementKind::Rt(op) = &st.kind else { continue };
                match &op.kind {
                    RtOpKind::EnterView { place, part, holder: ViewHolder::Guard, .. } => {
                        enters.push((op.id, (b, k), place, part.as_ref().unwrap_or(place)));
                    }
                    RtOpKind::ExitView { place, holder: ViewHolder::Guard, .. } => exits.push((op.id, place)),
                    _ => {}
                }
            }
        }
        if enters.is_empty() {
            continue;
        }
        let changes = Changes::new(program, writes, *def, body);
        let busy = enters.iter().filter(|(_, at, root, part)| !changes.idle(*at, root, part));
        let busy: Vec<&Place> = busy.map(|(_, _, root, _)| *root).collect();
        let views = enters.iter().map(|(id, _, root, _)| (*id, *root)).chain(exits);
        out.extend(views.filter(|(_, root)| !busy.contains(root)).map(|(id, _)| id));
    }
    out
}

/// More views of guards on one place than this at the same time are not told apart.
const MAX_NESTED: usize = 4;

/// What the instructions of one body may change.
pub(crate) struct Changes<'r> {
    program: &'r Program,
    body: &'r Body,
    writes: BodyWrites<'r>,
    preds: Vec<Vec<usize>>,
}

impl<'r> Changes<'r> {
    pub fn new(program: &'r Program, writes: &'r StorageWrites<'r>, def: DefId, body: &'r Body) -> Changes<'r> {
        Changes { program, body, writes: writes.body(def), preds: predecessors(body) }
    }

    /// The verdict of the check of `claim` at the end of the block `block`.
    pub fn verdict(&self, block: usize, claim: &GuardClaim) -> Verdict {
        let Some(how) = self.change(block, claim) else { return Verdict::Proven };
        let detail = format!("the `match` has tested the value before the guard, and {how}");
        Verdict::Residual(vec![Reason::new(ReasonKind::GuardMayChange, detail)])
    }

    /// The first instruction found, from the end of the block `block` backwards, that may change a place of the claim.
    fn change(&self, block: usize, claim: &GuardClaim) -> Option<String> {
        let tested = self.writes.kept(&claim.tested);
        let mut visited = vec![false; self.body.blocks.len()];
        let mut work = vec![block];
        while let Some(b) = work.pop() {
            if std::mem::replace(&mut visited[b], true) {
                continue;
            }
            let starts = |st: &Statement| matches!(st.kind, StatementKind::StorageLive(l) if l == claim.start);
            let statements = &self.body.blocks[b].statements;
            let start = statements.iter().rposition(starts);
            let after = &statements[start.map_or(0, |k| k + 1)..];
            if after.iter().any(|st| self.writes.statement_writes(&st.kind, &tested)) {
                return Some("an assignment, a move or a destructor in the guard may change it".to_string());
            }
            if start.is_some() {
                continue;
            }
            if b == 0 {
                return Some("the compiler cannot follow the way from the test to this point".to_string());
            }
            for &p in &self.preds[b] {
                if self.terminator_changes(p, &tested) {
                    return Some(self.call_text(&self.body.blocks[p].terminator.kind));
                }
                work.push(p);
            }
        }
        None
    }

    /// Whether nothing may write `part` while the view of a guard on `root` is held that the statement `at` registers.
    fn idle(&self, at: (usize, usize), root: &Place, part: &Place) -> bool {
        let part = self.writes.kept(std::slice::from_ref(part));
        // blocks with the statement to go on from, and how many views on the place are held there
        let (mut work, mut visited) = (vec![(at.0, at.1 + 1, 1)], FxHashSet::default());
        'points: while let Some((b, from, mut held)) = work.pop() {
            let block = &self.body.blocks[b];
            for st in &block.statements[from..] {
                if self.writes.statement_writes(&st.kind, &part) {
                    return false;
                }
                let StatementKind::Rt(op) = &st.kind else { continue };
                match &op.kind {
                    RtOpKind::EnterView { place, holder: ViewHolder::Guard, .. } if place == root => held += 1,
                    RtOpKind::ExitView { place, holder: ViewHolder::Guard, .. } if place == root => held -= 1,
                    _ => {}
                }
                match held {
                    0 => continue 'points,
                    1..=MAX_NESTED => {}
                    _ => return false,
                }
            }
            if self.terminator_changes(b, &part) {
                return false;
            }
            let next = successors(&block.terminator.kind).map(|s| (s.0 as usize, 0, held));
            work.extend(next.filter(|&(s, _, held)| visited.insert((s, held))));
        }
        true
    }

    fn terminator_changes(&self, block: usize, tested: &Kept) -> bool {
        self.writes.terminator_writes(BlockId(block as u32), tested)
    }

    fn call_text(&self, t: &TerminatorKind) -> String {
        match t {
            TerminatorKind::Call { callee: Callee::Fn(f), .. } => {
                format!("the call of `{}` in the guard may change it", item_path(self.program, *f))
            }
            _ => "a call in the guard may change it".to_string(),
        }
    }
}
