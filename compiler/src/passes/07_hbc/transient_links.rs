//! Links that live for one call (for [`super::bounds`]).
//!
//! A local whose own storage is linked (`&mut v`, or sliced: `a[..]` of an array or a growable array stored in it) may
//! change wherever a link to it may be used: the bounds analysis ends what it knows about such a local at every call
//! and every write through a link ([`super::lengths`], *addressed* locals). Often the only links to a local are the
//! arguments of single calls: `fill(&mut v)`, `zap(a[..])`, `v.sort()` with a `&mut Self` receiver. Each such link is a
//! temporary that exists from the statement creating it to the call it is passed to, and if the callee keeps nothing
//! derived from it, no link to the local exists after the call either. Such a local is *transiently linked*: it is
//! changed only by the statements that name it and by the calls that are given its links, like a local whose address is
//! never taken.
//!
//! **Rule.** A local `a` is transiently linked if it is addressed, it is not a `sync` local, and every link, slice or
//! raw address to its own storage ([`linked_in_place`]: `Rvalue::Link`, `Rvalue::SliceOf` or `Rvalue::RawAddr` of a
//! place rooted in `a` that reaches no pointer; a slice of an array or growable array stored in `a` points into `a`
//! like a link) is a link or slice (not a raw address) that is assigned to an unnamed temporary `t` such that:
//!
//! - `t` is assigned nowhere else, and the only other mention of `t` in the body is one whole argument of the call
//!   that ends the same block, to a function (`Callee::Fn`: not a call through a function pointer, an intrinsic or
//!   a context start), which does not also take `t` as its destination. The link count of `t` itself
//!   (`Retain`/`Release` of `t`), its storage markers and its destruction are no mentions: they do not read the
//!   target ([`Mentions`]: a use visitor over every statement and terminator, counted once per body);
//! - the callee's summaries say that it keeps nothing derived from the parameter: it forgets it
//!   (`Summaries::forgets`: it is a known function, no copy, no link derived from the parameter and no link found
//!   behind it outlives the call, in storage, a global or a task, and none is stored behind another parameter),
//!   and it returns no link into the parameter's target or into heap storage that target owns (`returns`: neither
//!   `direct` nor `owned`).
//!
//! **What the call may do.** Through the link the callee may change anything in the local: its values, and the
//! lengths of its growable arrays and slices, except those its length summary keeps ([`super::writes`]). A shared
//! link counts the same: unsafe code may cast it to a raw pointer and write through it (std `Atomic` does).
//!
//! *Soundness.* Before the statement that creates a transient link and after the call it is passed to, no link to
//! the local's own storage exists: `t` is the link's only holder, nothing but the call reads `t`, and the callee
//! keeps neither `t` nor a link derived from it, behind a parameter or in its result. Other code cannot obtain a link
//! that it was never given. Between the creation and the call only statements run, and none of them reads `t`. So at
//! every other point, only statements that name the local can change it, as for a local whose address is never
//! taken; at the call, the bounds analysis assumes the worst the summaries allow. A raw address may be copied and
//! turned back into a link anywhere, and a context, an intrinsic or a function pointer has no summary that bounds what
//! it keeps: each of those keeps the local addressed.

use std::collections::HashSet;

use super::lengths::linked_in_place;
use super::summaries::Summaries;
use super::types::TypeRel;
use crate::datastructures::ir::mir::{
    Body, Callee, Local, Operand, RtOpKind, Rvalue, StatementKind, Terminator, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::passes::mir_build::{effect_of, mentions_of_terminator};
use crate::utils::fx_hash::{FxHashMap, FxHashSet};

/// The transiently linked locals of a body, by the calls that are given their links (see the module documentation).
#[derive(Debug, Default)]
pub(crate) struct TransientLinks {
    /// per block whose terminator is a call: the transiently linked locals that the call is given a link or slice to
    at_calls: FxHashMap<usize, Vec<Local>>,
}

impl TransientLinks {
    /// The transiently linked locals of `body`, judged with the call summaries.
    pub fn find(rel: &TypeRel, body: &Body, summaries: &Summaries) -> TransientLinks {
        let mentions = Mentions::of(body);
        let mut transient: FxHashMap<Local, Vec<usize>> = FxHashMap::default();
        let mut lasting: FxHashSet<Local> = FxHashSet::default();
        for (b, bb) in body.blocks.iter().enumerate() {
            for st in &bb.statements {
                let Some(local) = linked_in_place(rel, body, &st.kind).map(|p| p.local) else { continue };
                let StatementKind::Assign(dest, rv) = &st.kind else { continue };
                let one_call = !matches!(rv, Rvalue::RawAddr { .. })
                    && !body.local(local).sync
                    && dest.whole_local().is_some_and(|t| {
                        body.local(t).name.is_none()
                            && mentions
                                .only_passed_to_its_call(body, t, b)
                                .is_some_and(|(f, i)| keeps_nothing(summaries, f, i))
                    });
                if one_call {
                    transient.entry(local).or_default().push(b);
                } else {
                    lasting.insert(local);
                }
            }
        }
        let mut at_calls: FxHashMap<usize, Vec<Local>> = FxHashMap::default();
        for (local, calls) in transient.into_iter().filter(|(l, _)| !lasting.contains(l)) {
            for b in calls {
                at_calls.entry(b).or_default().push(local);
            }
        }
        TransientLinks { at_calls }
    }

    /// The transiently linked locals.
    pub fn locals(&self) -> HashSet<Local> {
        self.at_calls.values().flatten().copied().collect()
    }

    /// The transiently linked locals that the call ending block `b` is given a link or slice to.
    pub fn at_call(&self, b: usize) -> &[Local] {
        self.at_calls.get(&b).map_or(&[], Vec::as_slice)
    }
}

/// Where the locals of a body are mentioned: how many statements read or assign each, and which terminators name
/// it. Counted in one pass over the body, so that judging every link temporary stays linear in the body's size.
struct Mentions {
    /// per local: the number of statements that mention it ([`statement_mentions`])
    statements: FxHashMap<Local, usize>,
    /// per local: the blocks whose terminator mentions it (also as the destination of a call)
    terminators: FxHashMap<Local, Vec<usize>>,
}

impl Mentions {
    fn of(body: &Body) -> Mentions {
        let mut statements: FxHashMap<Local, usize> = FxHashMap::default();
        let mut terminators: FxHashMap<Local, Vec<usize>> = FxHashMap::default();
        for (b, bb) in body.blocks.iter().enumerate() {
            for st in &bb.statements {
                for l in statement_mentions(&st.kind) {
                    *statements.entry(l).or_default() += 1;
                }
            }
            for l in terminator_mentions(&bb.terminator) {
                terminators.entry(l).or_default().push(b);
            }
        }
        Mentions { statements, terminators }
    }

    /// The callee and the argument position of the call that the temporary `t`, assigned a link or slice by a
    /// statement of block `b`, is passed to: `t` must be mentioned by no other statement than that assignment, and
    /// by no other terminator than the call to a function that ends block `b`, there once, as a whole argument.
    fn only_passed_to_its_call(&self, body: &Body, t: Local, b: usize) -> Option<(DefId, usize)> {
        let call = &body.blocks[b].terminator;
        let TerminatorKind::Call { callee: Callee::Fn(f), args, destination, .. } = &call.kind else { return None };
        let whole = |o: &Operand| o.place().is_some_and(|p| p.whole_local() == Some(t));
        let [i] = args.iter().enumerate().filter(|(_, a)| whole(a)).map(|(i, _)| i).collect::<Vec<_>>()[..] else {
            return None;
        };
        let in_call = mentions_of_terminator(call).into_iter().filter(|l| *l == t).count();
        let assigned_once = self.statements.get(&t) == Some(&1);
        let only_this_call = self.terminators.get(&t).is_some_and(|blocks| blocks[..] == [b]);
        (in_call == 1 && !destination.uses_local(t) && assigned_once && only_this_call).then_some((*f, i))
    }
}

/// The locals a statement reads or assigns, each once. Ending a local (its storage, its destruction, alone or in a
/// group) and updating the link count of the link a local holds do not read the link's target, so they are no
/// mentions of it.
pub(super) fn statement_mentions(st: &StatementKind) -> Vec<Local> {
    let (used, _) = effect_of(st);
    let count_update = match st {
        StatementKind::Rt(op) if op.test.is_none() => match &op.kind {
            RtOpKind::Retain { link } | RtOpKind::Release { link } => link.whole_local(),
            _ => None,
        },
        _ => None,
    };
    let assigned = match st {
        StatementKind::Assign(dest, _) => dest.whole_local(),
        _ => None,
    };
    let mut mentioned: Vec<Local> = used.into_iter().filter(|l| Some(*l) != count_update).chain(assigned).collect();
    mentioned.sort_unstable();
    mentioned.dedup();
    mentioned
}

/// The locals a terminator mentions (also as the destination of a call), each once.
pub(super) fn terminator_mentions(term: &Terminator) -> Vec<Local> {
    let mut mentioned = mentions_of_terminator(term);
    if let TerminatorKind::Call { destination, .. } = &term.kind
        && destination.global.is_none()
    {
        mentioned.push(destination.local);
    }
    mentioned.sort_unstable();
    mentioned.dedup();
    mentioned
}

/// Whether the function `f` keeps nothing derived from its parameter `i` by its summaries: it leaves no link into
/// its target, into heap storage the target owns or found there anywhere (`Summaries::forgets`), and returns no
/// link into the target or into heap storage the target owns.
fn keeps_nothing(summaries: &Summaries, f: DefId, i: usize) -> bool {
    let returned = summaries.returns(f, i);
    summaries.forgets(f, i) && !returned.direct && !returned.owned
}
