//! The paths the window check has seen arrive at a block: a path that arrives at a block in the state of an earlier
//! path is not executed again from there ([`Seen::arrives`]).
//!
//! Only states without named objects are compared (states with objects differ too often to be worth it). Two such
//! states stand for each other only if they agree in **everything** a path knows: a path that is dropped because an
//! earlier one looked the same leaves what only it knew unjudged. The parts are taken from [`State`], [`Rare`] and
//! [`Pending`] by destructuring them completely, so that a new field does not compile until it is decided here
//! whether it tells states apart; each part that does not is named with the reason.

use std::collections::{BTreeMap, BTreeSet};

use super::super::state::{Bag, Buf, Carried, CellWrite, Ix, Nums, Pending, Rare, Shared, Slot, State, Sym, V};
use super::super::{Candidate, Fact, FieldIs, IxFact, Rel, View};
use crate::datastructures::ir::mir::Local;
use crate::datastructures::types::ty::TyId;
use crate::utils::fx_hash::FxHashMap;

/// The part of a state without objects that is hashed: the values of the locals, the locals that hold a value,
/// those a link was taken of or may be taken of, the facts still to be assumed, the view the path is behind, and
/// whether an owner was stored.
#[derive(PartialEq, Eq, Hash)]
struct Blank {
    locals: Vec<(Local, V)>,
    holding: Vec<Local>,
    linked: Vec<Local>,
    linker: Vec<(Local, Local)>,
    exposed: Vec<Local>,
    assume: Vec<Rel>,
    assume_none: Vec<(Local, u32)>,
    assume_transit: Vec<Local>,
    assume_fields: Vec<FieldIs>,
    assume_view: Option<View>,
    assume_carried: Vec<Carried>,
    assume_ix: Vec<IxFact>,
    viewed: Option<Fact>,
    owner_stored: bool,
}

/// The rest of what a state without objects knows, compared but not hashed: what the path knows of its scalars (a
/// length the path knew to be zero would make what follows the loop that fills the array unreachable), the arrays of
/// owners, the bags of links and the indexes it follows, the candidates it broke for objects it cannot name, the slots
/// and cells it lost track of and the types of cells for which that goes once they are named, the values it stored into
/// arrays it does not know, the structs an object of which may have left its holder unseen, the types of the owners it
/// moved without naming them, what emptied slots still point to, and where it stands in its window.
#[derive(PartialEq)]
struct Known {
    nums: Nums,
    bufs: Shared<Vec<Shared<Buf>>>,
    bags: Shared<Vec<Shared<Bag>>>,
    ixs: Shared<Vec<Shared<Ix>>>,
    violated: Shared<Vec<Candidate>>,
    in_cell: bool,
    lost: Shared<BTreeSet<Slot>>,
    cells: Shared<Vec<TyId>>,
    cells_lost: Shared<BTreeSet<CellWrite>>,
    blind: Shared<Vec<(TyId, V)>>,
    unseen_free: Shared<BTreeSet<TyId>>,
    moved_unnamed: Shared<BTreeSet<Option<TyId>>>,
    left: Shared<BTreeMap<Slot, V>>,
    transit_out: Vec<Sym>,
    synced_at: Option<(usize, usize)>,
    started: bool,
}

/// The two parts of a state without objects that tell it apart from others.
fn parts(st: &State) -> (Blank, Known) {
    let State {
        objs,
        locals,
        rare,
        // (the objects of the statement being executed: none between statements)
        scratch,
        // (where the window wrote which field: only for the report of a candidate it does not re-establish)
        writes: _,
        transit_out,
        viewed,
        holding,
        bufs,
        bags,
        synced_at,
        nums,
        // (the scalars of the statement being executed: none between statements)
        fresh_scalars,
        ixs,
        // (what was found of the rest of the state: a cache, no knowledge of its own)
        feasible_start: _,
        feasible_keyed: _,
        // (consumed where the path arrives, before the states are compared: a quiet loop head tells its entry from a
        // way round by it; every edge sets it anew)
        came_from: _,
        started,
        owner_stored,
        // (the statement being executed)
        at: _,
        // (which window it is: only the numbers of a state with objects or scalars depend on it, and those of the
        // scalars are compared)
        window: _,
    } = st;
    let Rare {
        within,
        within_start,
        moved_below,
        violated,
        lost,
        // (a path that has let go of a pointer goes no further)
        let_go: _,
        in_cell,
        pending,
        cells,
        cells_lost,
        linked,
        linker,
        exposed,
        blind,
        unseen_free,
        moved_unnamed,
        left,
        cuts,
        idents,
    } = &**rare;
    let Pending { assume, assume_none, assume_transit, assume_fields, assume_view, assume_carried, assume_ix } = &**pending;
    // the parts about named objects are empty in a state without them: objects are not removed within a window, and
    // these parts start empty with it
    debug_assert!(objs.is_empty());
    debug_assert!(scratch.is_empty() && fresh_scalars.is_empty());
    debug_assert!(within.is_empty() && within_start.is_empty() && moved_below.is_empty());
    debug_assert!(cuts.is_empty() && idents.is_empty());
    let blank = Blank {
        locals: locals.iter().map(|(l, v)| (l, *v)).collect(),
        holding: holding.iter().collect(),
        linked: linked.iter().copied().collect(),
        linker: linker.iter().map(|(h, l)| (*h, *l)).collect(),
        exposed: exposed.iter().copied().collect(),
        assume: assume.clone(),
        assume_none: assume_none.clone(),
        assume_transit: assume_transit.clone(),
        assume_fields: assume_fields.clone(),
        assume_view: *assume_view,
        assume_carried: assume_carried.clone(),
        assume_ix: assume_ix.clone(),
        viewed: *viewed,
        owner_stored: *owner_stored,
    };
    let known = Known {
        nums: nums.clone(),
        bufs: bufs.clone(),
        bags: bags.clone(),
        ixs: ixs.clone(),
        violated: violated.clone(),
        lost: lost.clone(),
        in_cell: in_cell.is_some(),
        cells: cells.clone(),
        cells_lost: cells_lost.clone(),
        blind: blind.clone(),
        unseen_free: unseen_free.clone(),
        moved_unnamed: moved_unnamed.clone(),
        left: left.clone(),
        transit_out: transit_out.clone(),
        synced_at: *synced_at,
        started: *started,
    };
    (blank, known)
}

/// The states without objects that have arrived at each block.
#[derive(Default)]
pub(super) struct Seen(FxHashMap<(usize, Blank), Vec<Known>>);

impl Seen {
    /// Whether a path that arrives at block `b` in `st` goes on: it has named objects, or no path arrived there in
    /// the same state before (which is recorded now).
    pub(super) fn arrives(&mut self, b: usize, st: &State) -> bool {
        if !st.objs.is_empty() {
            return true;
        }
        let (blank, known) = parts(st);
        let arrived = self.0.entry((b, blank)).or_default();
        if arrived.contains(&known) {
            return false;
        }
        arrived.push(known);
        true
    }
}
