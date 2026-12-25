//! Links into locals that are only passed to calls (see the documentation of `last_use`, "Links passed to calls").
//!
//! A *holder* is a local that may link into the storage of a temporary, its *source*: a link or slice `h = &a` taken
//! of `a`, or the result `d = f(.., h, ..)` of a call given a holder, if the result may hold links (the call
//! may return a link derived from `h`, as `x.trim()` returns a slice of what `h` points to). Holders are locals whose
//! destruction only releases links (an end the liveness need not see as a use: a destructor or a held view would
//! read the links). A holder is *closed* if nothing but its sources' liveness is needed to keep it valid: it is
//! assigned once, and otherwise only
//!
//! - counted or destroyed as a whole (`rt retain`/`release`, destruction groups of whole locals),
//! - linked to by a closed holder (`h2 = &h`), or
//! - passed whole to calls of functions or intrinsics that cannot keep it: no other argument can store a link (no
//!   mutable link, slice or owner, raw pointer, function, future or shared-mutable storage), and the result holds no
//!   links or is itself a closed holder.
//!
//! The closed holders are the greatest set with these properties: every holder starts closed, and those that break
//! a rule are removed until nothing changes (a call result or link that is removed makes the holders it was given
//! or links to break the rules in the next round). A source that any holder which is not closed points into keeps
//! its scope extent. A use of a closed holder is a use of its sources (transitively), so a source lives until the
//! last use of everything that may link into it, and no link into it is read after it ended.

use std::collections::{BTreeSet, HashMap};

use super::{TyCx, addresses_taken, assigned, effect_of, mentions_of_terminator, place_locals};
use crate::datastructures::ir::mir::{
    Body, Callee, Local, Operand, Place, RtOpKind, Rvalue, StatementKind, Terminator, TerminatorKind,
};

/// The closed holders of a body, each with its sources.
pub(super) struct Holders {
    sources: HashMap<Local, Vec<Local>>,
}

impl Holders {
    /// The closed holders of `body`. `ending`: the locals that end at their last use unless a link points into
    /// them; only those can be holders, as the destruction of any other value may use its links (a destructor reads
    /// them) where liveness does not see a use.
    pub(super) fn of(tcx: &TyCx, body: &Body, ending: &BTreeSet<Local>) -> Holders {
        let mut sources = candidates(tcx, body, ending);
        if sources.is_empty() {
            return Holders { sources };
        }
        let sites = mentions(body, &sources);
        loop {
            let open: Vec<Local> = sources
                .keys()
                .copied()
                .filter(|h| !is_closed(tcx, body, &sources, sites.get(h).map_or(&[], Vec::as_slice), *h))
                .collect();
            if open.is_empty() {
                return Holders { sources };
            }
            for h in open {
                sources.remove(&h);
            }
        }
    }

    /// Whether `h` is a closed holder.
    pub(super) fn contains(&self, h: Local) -> bool {
        self.sources.contains_key(&h)
    }

    /// `used` with the sources of the closed holders in it, transitively.
    pub(super) fn with_sources(&self, mut used: Vec<Local>) -> Vec<Local> {
        let mut i = 0;
        while i < used.len() {
            if let Some(srcs) = self.sources.get(&used[i]) {
                for s in srcs {
                    if !used.contains(s) {
                        used.push(*s);
                    }
                }
            }
            i += 1;
        }
        used
    }
}

/// Every holder of the body with its sources, closed or not: the `ending` locals assigned once by a link or slice of
/// a temporary, and those assigned once by a call given such a holder whose result may hold links. Only temporaries
/// are sources: they end with their statement anyway, so ending one after its last call only moves its end within
/// the statement, while ending a variable early would split it off the destruction at the end of its scope (one
/// lifetime check for the variable alone, where the analysis cannot see into the callee, besides the one of the
/// rest of the scope).
fn candidates(tcx: &TyCx, body: &Body, ending: &BTreeSet<Local>) -> HashMap<Local, Vec<Local>> {
    let defs = definitions(body);
    let once = |l: Local| ending.contains(&l) && defs.get(&l) == Some(&1);
    let mut sources: HashMap<Local, Vec<Local>> = addresses_taken(body)
        .filter(|(_, source, raw)| !raw && body.local(*source).name.is_none())
        .filter_map(|(holder, source, _)| holder.whole_local().filter(|h| once(*h)).map(|h| (h, vec![source])))
        .collect();
    // call results, in as many rounds as calls are chained
    loop {
        let mut added = false;
        for bb in &body.blocks {
            let TerminatorKind::Call { args, destination, .. } = &bb.terminator.kind else { continue };
            let Some(d) = destination.whole_local().filter(|d| once(*d) && !sources.contains_key(d)) else { continue };
            let given: Vec<Local> = args.iter().filter_map(whole_arg).filter(|a| sources.contains_key(a)).collect();
            let ty = tcx.place_ty_id(&body.locals, destination);
            if !given.is_empty() && ty.is_none_or(|t| tcx.may_hold_links(t)) {
                sources.insert(d, given);
                added = true;
            }
        }
        if !added {
            return sources;
        }
    }
}

/// How often each local is assigned as a whole (by statements and as call destinations).
fn definitions(body: &Body) -> HashMap<Local, usize> {
    let mut defs: HashMap<Local, usize> = HashMap::new();
    for bb in &body.blocks {
        let calls = match &bb.terminator.kind {
            TerminatorKind::Call { destination, .. } => destination.whole_local(),
            _ => None,
        };
        for l in bb.statements.iter().filter_map(|st| assigned(&st.kind)).chain(calls) {
            *defs.entry(l).or_default() += 1;
        }
    }
    defs
}

/// The local an argument passes whole.
fn whole_arg(a: &Operand) -> Option<Local> {
    a.place().and_then(Place::whole_local)
}

/// Where a statement or terminator is: its block, and its index in the block (`None` for the terminator).
type Site = (usize, Option<usize>);

/// The statements and terminators that mention each holder (once each, in one pass over the body: a body may have
/// many holders, one per method call on a slice).
fn mentions(body: &Body, holders: &HashMap<Local, Vec<Local>>) -> HashMap<Local, Vec<Site>> {
    let mut sites: HashMap<Local, Vec<Site>> = HashMap::new();
    let mut note = |used: Vec<Local>, defined: Vec<Local>, site: Site| {
        let mut named: Vec<Local> = used.into_iter().chain(defined).filter(|l| holders.contains_key(l)).collect();
        named.sort();
        named.dedup();
        for l in named {
            sites.entry(l).or_default().push(site);
        }
    };
    for (b, bb) in body.blocks.iter().enumerate() {
        for (i, st) in bb.statements.iter().enumerate() {
            let (used, defined) = effect_of(&st.kind);
            note(used, defined, (b, Some(i)));
        }
        note(mentions_of_terminator(&bb.terminator), Vec::new(), (b, None));
    }
    sites
}

/// Whether the holder `h`, mentioned at `sites`, keeps the rules of a closed holder, given the current set
/// `holders`.
fn is_closed(tcx: &TyCx, body: &Body, holders: &HashMap<Local, Vec<Local>>, sites: &[Site], h: Local) -> bool {
    sites.iter().all(|&(b, i)| match i {
        Some(i) => statement_keeps_rules(&body.blocks[b].statements[i].kind, holders, h),
        None => keeps_nothing(tcx, body, holders, &body.blocks[b].terminator, h),
    })
}

/// Whether a statement mentioning the holder `h` keeps the rules of a closed holder.
fn statement_keeps_rules(kind: &StatementKind, holders: &HashMap<Local, Vec<Local>>, h: Local) -> bool {
    match kind {
        StatementKind::Assign(dest, _) if dest.whole_local() == Some(h) => true,
        // linked to by a closed holder
        StatementKind::Assign(dest, Rvalue::Link { place, .. } | Rvalue::SliceOf { place, .. })
            if place.local == h && place.global.is_none() && !place.has_explicit_deref() =>
        {
            dest.whole_local().is_some_and(|d| holders.contains_key(&d))
        }
        StatementKind::DestroyGroup { places, .. } if places.iter().any(|p| p.whole_local() == Some(h)) => {
            places.iter().all(|p| p.whole_local().is_some())
        }
        // counting the link itself reads nothing through it
        StatementKind::Rt(op)
            if op.test.is_none()
                && matches!(&op.kind, RtOpKind::Retain { link } | RtOpKind::Release { link }
                    if link.whole_local() == Some(h)) =>
        {
            true
        }
        _ => !effect_of(kind).0.contains(&h),
    }
}

/// Whether the terminator is a call that mentions `h` only as whole arguments and can keep it neither in its result
/// (which holds no links or is a holder itself) nor in what its other arguments reach (none can store a link).
fn keeps_nothing(tcx: &TyCx, body: &Body, holders: &HashMap<Local, Vec<Local>>, term: &Terminator, h: Local) -> bool {
    let TerminatorKind::Call { callee: Callee::Fn(_) | Callee::Intrinsic { .. }, args, destination, .. } = &term.kind
    else {
        return false;
    };
    let ty_of = |p: &Place| tcx.place_ty_id(&body.locals, p);
    let others_closed = args.iter().filter(|a| whole_arg(a) != Some(h)).all(|a| match a.place() {
        None => true,
        Some(p) => {
            let mut named = Vec::new();
            place_locals(p, &mut named);
            !named.contains(&h) && ty_of(p).is_some_and(|t| !tcx.may_store_links(t))
        }
    });
    let mut in_destination = Vec::new();
    place_locals(destination, &mut in_destination);
    let result_ok = match destination.whole_local() {
        Some(d) if holders.get(&d).is_some_and(|srcs| srcs.contains(&h)) => true,
        _ => ty_of(destination).is_some_and(|t| !tcx.may_hold_links(t)),
    };
    others_closed && !in_destination.contains(&h) && result_ok
}
