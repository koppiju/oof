//! Whether the call of a precondition check is reached whenever its function runs. Only then is a condition that is false for
//! constants an error: elsewhere the program may keep itself from the call, by a branch or by not returning from a call
//! before it (`if n > 4 { process::exit(1) }`).
//!
//! The question becomes one about a whole function: the part of the body that leads to the call, with a `return` at the
//! call and no other one, must *always return* ([`Returns`]). So must every function that it calls on the way.
//!
//! What fails by a mistake of the program (an overflow, an index, another precondition, the lifetime check of a destruction,
//! memory that runs out) does not count as a way to keep the program from the call, and neither does a panic of the library,
//! such as that of `read_text` for a file that cannot be read. A panic that the program itself writes does.

use super::super::super::call_summaries::calls_and_destructions;
use super::super::super::summaries::destroyed_values;
use super::super::super::types::TypeRel;
use super::super::{checked_obligations, continuation};
use crate::datastructures::cix::CixOp;
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{Body, Callee, InstrId, StatementKind, TerminatorKind};
use crate::datastructures::types::def::DefId;
use crate::passes::mir_build::{MirOutput, reachable};
use crate::passes::report::termination::every_loop_ends;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};

/// Whether every run of its function reaches the call of the precondition check `check`.
pub(super) fn always(rel: &TypeRel, mir: &MirOutput, check: InstrId) -> bool {
    let body = &mir.bodies[&check.item];
    let Some((call, _)) = checked_obligations(body).find(|(_, id)| *id == check) else { return false };
    let mut returns = Returns { rel, mir, known: FxHashMap::default() };
    // (a function that calls itself on the way does not return from that call for sure)
    returns.known.insert(check.item, false);
    returns.body(&up_to(body, call), false)
}

/// The part of `body` that leads to the block `call`, which returns instead of what it does at its end. No other block
/// returns.
fn up_to(body: &Body, call: usize) -> Body {
    let mut part = body.clone();
    for (b, bb) in part.blocks.iter_mut().enumerate() {
        if b == call {
            bb.terminator.kind = TerminatorKind::Return;
        } else if matches!(bb.terminator.kind, TerminatorKind::Return) {
            bb.terminator.kind = TerminatorKind::Unreachable;
        }
    }
    let reached = reachable(&part);
    for (_, bb) in part.blocks.iter_mut().enumerate().filter(|(b, _)| !reached[*b]) {
        bb.statements.clear();
        bb.terminator.kind = TerminatorKind::Unreachable;
    }
    part
}

/// The functions that return from every call, as far as it shows: `false` stands for "may not return".
struct Returns<'a> {
    rel: &'a TypeRel<'a>,
    mir: &'a MirOutput,
    known: FxHashMap<DefId, bool>,
}

impl Returns<'_> {
    fn function(&mut self, f: DefId) -> bool {
        if let Some(known) = self.known.get(&f) {
            return *known;
        }
        // (the answer for a recursive call)
        self.known.insert(f, false);
        let (program, typed) = (self.rel.tcx.program, self.rel.tcx.typed);
        let library = program.module(program.def(f).module).is_library();
        let never = typed.fns.get(&f).is_some_and(|s| s.ret == typed.common.never);
        let returns = !never
            && match self.mir.bodies.get(&f) {
                Some(body) => self.body(body, library),
                // the foreign functions of the library return, unless their type says otherwise
                None => library,
            };
        self.known.insert(f, returns);
        returns
    }

    /// Whether every run of `body` returns; the loops of the `library` are taken to end, and its panics are failures.
    fn body(&mut self, body: &Body, library: bool) -> bool {
        let reached = reachable(body);
        let failed: FxHashSet<usize> =
            checked_obligations(body).filter_map(|(_, id)| Some(continuation(body, id)?.1.0 as usize)).collect();
        let blocks = body.blocks.iter().enumerate().filter(|(b, _)| reached[*b] && !failed.contains(b));
        let goes_on = |t: &TerminatorKind| match t {
            TerminatorKind::Panic(_) | TerminatorKind::PanicError { .. } | TerminatorKind::Unreachable => library,
            TerminatorKind::Call { callee, .. } => match callee {
                Callee::Fn(_) => true,
                Callee::Intrinsic { kind: Intrinsic::Join | Intrinsic::Cancel, .. } => false,
                Callee::Intrinsic { kind: Intrinsic::Cix(call), .. } => {
                    !matches!(call.op, CixOp::Trap | CixOp::DebugTrap | CixOp::Unreachable)
                }
                Callee::Intrinsic { .. } => true,
                // unknown code, and a task, which may be waited for at the end of its scope
                Callee::Indirect(_) | Callee::Spawn(_) => false,
            },
            _ => true,
        };
        blocks.clone().map(|(_, bb)| &bb.terminator.kind).all(goes_on)
            && (library || every_loop_ends(self.rel, body))
            && !blocks.flat_map(|(_, bb)| &bb.statements).any(|st| runs_unknown_code(self.rel, body, &st.kind))
            && calls_and_destructions(self.rel, body).into_iter().all(|(_, f, _)| self.function(f))
    }
}

/// Whether `st` destroys a value whose destructors are not known. (The known ones are among the calls of the body.)
fn runs_unknown_code(rel: &TypeRel, body: &Body, st: &StatementKind) -> bool {
    destroyed_values(st).into_iter().any(|p| rel.place_ty(&body.locals, p).is_none())
}
