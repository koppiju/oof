//! Measure checks (`decreases e`) that the facts of the joined state at the check do not prove, decided along the
//! paths into it and by the differences the measures are computed as.
//!
//! - **Paths.** The latch of a loop joins the paths of its body: after `if a[mid] < x { lo = mid + 1 } else { hi =
//!   mid }` one path raises `lo`, the other lowers `hi`, and the joined state knows neither. A check that the joined
//!   state does not prove is decided in the states of the paths into its block, followed back through up to
//!   [`DEPTH`] blocks (at most [`MAX_PATHS`] states): each path state is the state on the edge from a predecessor,
//!   computed from that predecessor's path states (or its in-state), together with the facts of the joined state.
//!   The check passes if it passes on every path.
//! - **Differences.** A measure `hi - lo` is a value `m` with the fact `m = hi - lo` (exact: checked arithmetic, or
//!   arithmetic proven exact). `hi1 - lo1 < hi0 - lo0` follows from `hi1 <= hi0 + k1` and `lo0 <= lo1 + k2` with
//!   `k1 + k2 < 0`, which are difference constraints the facts decide ([`difference_below`]); a measure that is no
//!   difference is the difference with 0.
//!
//! *Soundness.* Every execution reaching the check comes along one of the paths, and the state of a path holds on it:
//! the in-states of the predecessors hold whenever they are entered (the analysis is a fixpoint), the transfer of a
//! block is that of the analysis, and the facts of the joined state hold on every path into the block. The
//! difference rule is arithmetic over exact integers: `hi1 - lo1 <= (hi0 + k1) - (lo0 - k2) = hi0 - lo0 + k1 + k2`.

use super::super::facts::{Fact, Facts, State, Val};
use super::super::{Declared, known, statement, transfer};
use super::operand_val;
use crate::datastructures::ir::mir::Operand;
use crate::datastructures::types::conditions::ArithOp;
use crate::passes::mir_build::predecessors;

/// How many blocks back the paths into a measure check are followed.
const DEPTH: u32 = 3;

/// The most path states a measure check is decided in.
const MAX_PATHS: usize = 8;

/// The in-states of a body and its predecessors, to decide measure checks along paths.
pub(super) struct Paths<'a> {
    pub ins: &'a [Option<State>],
    pub preds: Vec<Vec<usize>>,
}

impl<'a> Paths<'a> {
    pub fn new(cx: &Facts, ins: &'a [Option<State>]) -> Paths<'a> {
        Paths { ins, preds: predecessors(cx.body) }
    }

    /// Whether the measure check `new < old`, the statement `at` of the block `b`, passes on every path into `b`.
    pub fn prove(&self, cx: &Facts, b: usize, at: usize, new: &Operand, old: &Operand) -> bool {
        let Some(joined) = &self.ins[b] else { return true };
        let Some(states) = self.entries(cx, b, DEPTH) else { return false };
        states.into_iter().all(|mut s| {
            s.extend(joined.iter().cloned());
            for st in &cx.body.blocks[b].statements[..at] {
                statement(cx, &mut s, st);
            }
            measure_below(cx, &s, new, old)
        })
    }

    /// The states on the paths into the block `b`, followed back `depth` blocks; `None` if there are more than
    /// [`MAX_PATHS`]. The entry block and the end of the search give the in-state.
    fn entries(&self, cx: &Facts, b: usize, depth: u32) -> Option<Vec<State>> {
        if depth == 0 || b == 0 || self.preds[b].is_empty() {
            return Some(self.ins[b].iter().cloned().collect());
        }
        let mut out = Vec::new();
        for &p in &self.preds[b] {
            for s in self.entries(cx, p, depth - 1)? {
                let edges = transfer(cx, p, &s).into_iter().filter(|(t, _)| t.0 as usize == b);
                out.extend(edges.filter_map(|(_, e)| e));
                if out.len() > MAX_PATHS {
                    return None;
                }
            }
        }
        Some(out)
    }
}

/// Whether the measure `new` is below `old` in the state `s`: by the order of the values, or as differences
/// (see the module).
pub(super) fn measure_below(cx: &Facts, s: &State, new: &Operand, old: &Operand) -> bool {
    super::below(cx, s, new, old, Declared::All) || difference_below(cx, s, new, old)
}

/// Whether `new < old` follows from the differences they are computed as (see the module).
fn difference_below(cx: &Facts, s: &State, new: &Operand, old: &Operand) -> bool {
    let (Some(new), Some(old)) = (operand_val(cx, s, new), operand_val(cx, s, old)) else { return false };
    let ((a, b), (c, d)) = (difference(s, &new), difference(s, &old));
    let vals = [a, b, c, d];
    let facts = known(cx, s, &vals.iter().collect::<Vec<_>>(), Declared::All);
    let Some(dist) = facts.distances(&vals) else { return true };
    // `a <= c + k1` and `d <= b + k2`
    matches!((dist[0][2], dist[3][1]), (Some(k1), Some(k2)) if k1.saturating_add(k2) < 0)
}

/// The operands of the exact difference `v` is (`v = a - b`), or `v - 0`.
fn difference(s: &State, v: &Val) -> (Val, Val) {
    let exact = s.iter().find_map(|f| match f {
        Fact::Op { d, op: ArithOp::Sub, a, b, checked: true } if d == v => Some((a.clone(), b.clone())),
        _ => None,
    });
    exact.unwrap_or_else(|| (v.clone(), Val::Int(0)))
}
