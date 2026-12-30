//! The window check next to a run of the program (`OOFC_FOLLOW`, a testing mode of the compiler).
//!
//! The states of a path say which object every place holds that they know. Whether that is true shows in the memory of
//! a real run. So the run is followed: at every step of a frame there are the states the check could be in (the
//! *tracks*), and those that contradict the memory are left out. What the check executes next are the same steps it
//! takes when it proves something ([`Window::advance`]).
//!
//! **What is tested:** at every step of the run some track agrees with the memory ([`matching`]). That is what the
//! proofs rest on: every state the program can be in is described by a state the check has judged. If no track is
//! left, a case split has left out an object that a place does hold, or a statement was executed wrongly.
//!
//! Every function is executed as it is, no callee through its caller, so the candidates must be those of a fixpoint
//! that was solved that way ([`super::super::Followed`]). A function that the check gives up is followed up to there.

mod matching;

use super::*;
use crate::datastructures::followed_run::{Follower, RealHeap};
use crate::datastructures::ir::mir::{BasicBlock, Statement};
use crate::datastructures::types::def::DefId;
use crate::utils::fx_hash::FxHashMap;
use matching::Names;

/// The tracks a frame may have; one that would need more is not followed on.
const MAX_TRACKS: usize = 256;

/// The case splits of one statement on all tracks.
const MAX_SPLITS: usize = 4_000;

/// A state the check may be in, with the addresses of what it names.
#[derive(Clone)]
struct Track {
    at: Point,
    names: Names,
}

/// A frame of the run.
#[derive(Default)]
struct Frame<'r> {
    /// `None` if the frame is not followed (any more)
    window: Option<Window<'r>>,
    /// the statement of the analysis that every statement of the run is ([`same_points`]), per block
    points: Vec<Vec<Option<usize>>>,
    /// the points behind the statement executed last, not compared with the memory yet
    tracks: Vec<Track>,
    /// the tracks with which each quiet loop was entered, behind its head: they stand for every way round
    entered: BTreeMap<usize, Vec<Track>>,
}

/// Follows a run with the candidates of a solution.
pub(crate) struct Following<'r> {
    rel: &'r TypeRel<'r>,
    inv: &'r Candidates,
    bodies: &'r FxHashMap<DefId, Through>,
    frames: Vec<Frame<'r>>,
    /// the steps compared
    pub(crate) steps: usize,
    /// why frames were followed no further, with how many
    pub(crate) unfollowed: BTreeMap<&'static str, usize>,
}

/// Why a frame is not followed on.
enum End {
    GaveUp(&'static str),
    /// no track agrees with the memory: what they contradict
    Wrong(String),
}

impl From<GaveUp> for End {
    fn from(gave_up: GaveUp) -> End {
        End::GaveUp(gave_up.why)
    }
}

impl<'r> Following<'r> {
    pub(in crate::passes::hbc::object_invariants) fn new(rel: &'r TypeRel<'r>, inv: &'r Candidates, bodies: &'r FxHashMap<DefId, Through>) -> Following<'r> {
        Following { rel, inv, bodies, frames: Vec::new(), steps: 0, unfollowed: BTreeMap::new() }
    }
}

impl Follower for Following<'_> {
    fn entered(&mut self, body: &Body, called: bool) {
        let judged = self.bodies.get(&body.owner).filter(|_| called);
        let found = judged.and_then(|t| Some((t, same_points(&t.body, body)?)));
        if called && found.is_none() {
            *self.unfollowed.entry("the run executes other code than the analysis").or_default() += 1;
        }
        let Some((through, points)) = found else { return self.frames.push(Frame::default()) };
        let links = through.known_frame_links().expect("asked for with the solution (`Followed::of`)");
        let window = Window::new(self.rel, through, links, self.inv);
        let start = Point { block: 0, statement: 0, arrives: true, st: Box::new(window.entry()) };
        let tracks = vec![Track { at: start, names: Names::default() }];
        self.frames.push(Frame { window: Some(window), points, tracks, entered: BTreeMap::new() });
    }

    fn left(&mut self) {
        self.frames.pop();
    }

    fn executes(&mut self, heap: &mut dyn RealHeap, block: usize, statement: usize) -> Result<(), String> {
        let Some(frame) = self.frames.last_mut() else { return Ok(()) };
        let Some(window) = &mut frame.window else { return Ok(()) };
        // (the terminator is behind the last statement)
        let Some(statement) = frame.points[block].get(statement).copied().unwrap_or(Some(window.body.blocks[block].statements.len())) else {
            return Ok(());
        };
        self.steps += 1;
        let tracks = std::mem::take(&mut frame.tracks);
        let next = reach(window, &mut frame.entered, tracks, heap, (block, statement))
            .and_then(|here| step(window, here, heap));
        match next {
            Ok(next) => frame.tracks = next,
            Err(End::GaveUp(why)) => {
                *self.unfollowed.entry(why).or_default() += 1;
                frame.window = None;
            }
            Err(End::Wrong(why)) => {
                let name = &self.rel.tcx.program.def(window.body.owner).name;
                return Err(format!("no state of the check of `{name}` agrees with the memory at block {block}, statement {statement}: {why}"));
            }
        }
        Ok(())
    }
}

/// For every statement of the body `run`, by block, the statement of `judged` that it is: the body as the invariant
/// check has seen it. Later passes only remove or add operations that change no value of the program, which are passed
/// over in both (`None`). The result is `None` if the bodies differ in more.
fn same_points(judged: &Body, run: &Body) -> Option<Vec<Vec<Option<usize>>>> {
    let changes_nothing = |st: &Statement| match st.kind {
        StatementKind::Rt(_) | StatementKind::Nop | StatementKind::EmptyObligation(_) | StatementKind::CondObligation(_) => true,
        StatementKind::ReleaseLocks { .. } | StatementKind::ReleaseInner { .. } | StatementKind::OverwriteEnd(_) => true,
        StatementKind::Assign(..)
        | StatementKind::StorageLive(_)
        | StatementKind::StorageDead(_)
        | StatementKind::SetNone(_)
        | StatementKind::Drop(_)
        | StatementKind::DestroyGroup { .. } => false,
    };
    let same = |a: &Statement, b: &Statement| match (&a.kind, &b.kind) {
        (StatementKind::Assign(p, _), StatementKind::Assign(q, _)) => p == q,
        (a, b) => std::mem::discriminant(a) == std::mem::discriminant(b),
    };
    if judged.blocks.len() != run.blocks.len() || judged.locals.len() != run.locals.len() {
        return None;
    }
    let of_block = |(judged, run): (&BasicBlock, &BasicBlock)| {
        if std::mem::discriminant(&judged.terminator.kind) != std::mem::discriminant(&run.terminator.kind) {
            return None;
        }
        let mut left = judged.statements.iter().enumerate().filter(|(_, st)| !changes_nothing(st));
        let mut points = Vec::new();
        for st in &run.statements {
            points.push(match changes_nothing(st) {
                true => None,
                false => Some(left.next().filter(|(_, other)| same(other, st))?.0),
            });
        }
        left.next().is_none().then_some(points)
    };
    judged.blocks.iter().zip(&run.blocks).map(of_block).collect()
}

/// The tracks that agree with the memory at the point `target` (block and statement), which the run has reached, with
/// everything done there that comes before the execution of the statement.
fn reach(
    window: &mut Window,
    entered: &mut BTreeMap<usize, Vec<Track>>,
    tracks: Vec<Track>,
    heap: &mut dyn RealHeap,
    target: (usize, usize),
) -> Result<Vec<Track>, End> {
    // (the tracks at other blocks took a branch the run did not take)
    let mut work: Vec<Track> = tracks.into_iter().filter(|t| t.at.block == target.0).collect();
    let mut wrong = BTreeSet::new();
    let mut fresh_entry = true;
    let mut here = Vec::new();
    let mut splits = 0;
    while let Some(mut track) = work.pop() {
        splits += 1;
        if splits > MAX_SPLITS || here.len() > MAX_TRACKS {
            return Err(End::GaveUp("too many states agree with the memory"));
        }
        if let Err(why) = compare(window, &track.at, &mut track.names, heap) {
            wrong.insert(why);
            continue;
        }
        if !window.starts(&mut track.at)? {
            continue;
        }
        if track.at.arrives {
            let round = window.quiet.get(&target.0).is_some_and(|blocks| track.at.st.came_from.is_some_and(|p| blocks.contains(&p)));
            if round {
                work.extend(entered.get(&target.0).into_iter().flatten().cloned());
                continue;
            }
            match window.arrive(&mut track.at)? {
                Arrival::GoesOn => track.at.arrives = false,
                Arrival::Ends => continue,
                Arrival::Forks(points) => {
                    work.extend(points.into_iter().map(|at| Track { at, names: track.names.clone() }));
                    continue;
                }
            }
            if window.quiet.contains_key(&target.0) {
                if std::mem::take(&mut fresh_entry) {
                    entered.insert(target.0, Vec::new());
                }
                entered.entry(target.0).or_default().push(track.clone());
            }
            work.push(track);
            continue;
        }
        if track.at.statement == target.1 && track.at.st.rare.pending.is_empty() {
            here.push(track);
            continue;
        }
        let next = window.advance(track.at)?;
        work.extend(next.into_iter().map(|at| Track { at, names: track.names.clone() }));
    }
    if here.is_empty() { Err(End::Wrong(contradictions(&wrong))) } else { Ok(here) }
}

/// The tracks behind the statement (or terminator) at which `here` are. Its case splits are of the state before it,
/// so they are compared with the memory before it.
fn step(window: &mut Window, here: Vec<Track>, heap: &mut dyn RealHeap) -> Result<Vec<Track>, End> {
    let mut work = here;
    let mut next = Vec::new();
    let mut splits = 0;
    let mut wrong = BTreeSet::new();
    while let Some(mut track) = work.pop() {
        splits += 1;
        if splits > MAX_SPLITS {
            return Err(End::GaveUp("too many states agree with the memory"));
        }
        if !window.starts(&mut track.at)? {
            continue;
        }
        let statement = track.at.statement;
        for at in window.advance(track.at)? {
            let mut names = track.names.clone();
            if at.arrives || at.statement != statement {
                next.push(Track { at, names });
            } else if let Err(why) = compare(window, &at, &mut names, heap) {
                wrong.insert(why);
            } else {
                work.push(Track { at, names });
            }
        }
    }
    // (a statement that fails in the run may be impossible in every state: that shows at the next step, if there is one)
    if next.is_empty() && !wrong.is_empty() { Err(End::Wrong(contradictions(&wrong))) } else { Ok(next) }
}

/// Compares the state of a point with the memory ([`Names::agree`]), if the memory there is what the state describes.
fn compare(window: &Window, at: &Point, names: &mut Names, heap: &mut dyn RealHeap) -> Result<(), String> {
    let block = &window.body.blocks[at.block].statements;
    let before = &block[..at.statement.min(block.len())];
    if is_element_moved_out(before) { Ok(()) } else { names.agree(window, &at.st, &destroyed(before), heap) }
}

/// Whether the statements move an element of an array out and don't write it again. An assignment to an element
/// does that to destroy the old value: for the state the element is empty then, the memory has its bytes until they are
/// overwritten.
fn is_element_moved_out(before: &[Statement]) -> bool {
    let is_element = |p: &Place| p.projection.iter().any(|x| matches!(x, Projection::Index(_) | Projection::ConstIndex(_)));
    before.iter().enumerate().any(|(k, st)| match &st.kind {
        StatementKind::Assign(_, Rvalue::Use(Operand::Move(p))) if is_element(p) => {
            !before[k + 1..].iter().any(|st| matches!(&st.kind, StatementKind::Assign(dest, _) if dest == p))
        }
        _ => false,
    })
}

/// The variables the statements destroy and don't write again. The run has emptied them, the state keeps their value
/// until their storage ends, but nothing reads it in between.
fn destroyed(before: &[Statement]) -> BTreeSet<Local> {
    let mut out = BTreeSet::new();
    for st in before {
        match &st.kind {
            StatementKind::DestroyGroup { places, .. } => out.extend(places.iter().filter_map(Place::whole_local)),
            StatementKind::Assign(dest, _) => {
                dest.whole_local().map(|l| out.remove(&l));
            }
            _ => {}
        }
    }
    out
}

/// What the tracks contradict in the memory, one part for each track that was left out.
fn contradictions(wrong: &BTreeSet<String>) -> String {
    if wrong.is_empty() {
        return "every path to this point is taken for impossible".to_string();
    }
    wrong.iter().map(String::as_str).collect::<Vec<_>>().join("; or ")
}
