//! The static obligation of `lock` blocks on shared-mutable storage (book: `concurrency.md`, "Lock blocks"): no link
//! derived from the block's binding outlives the block.
//!
//! Inside `lock *w as r { .. }` the binding `r` links to the locked storage, and the lock keeps other threads from
//! writing it. After the block they may write it at any time, so a link into it that is still held (`keep = &r.n`
//! with `keep` declared outside, read after the block) would race with them. A runtime check cannot close the gap:
//! an access check on shared-mutable storage passes while any thread holds a read lock, not only this one. The rule
//! is therefore static, like the one for links into in-place bindings (D121, `in_place`).
//!
//! **Tracking.** The link-flow analysis in lock-scoping mode tracks every link to a place behind a binding of a
//! `lock` block on shared-mutable storage, and the binding itself when it is copied, as a link into the binding
//! (`Tgt::Local` of the binding; `Tgt::Owned` for links a callee derives into heap storage it owns). Through the
//! transfer functions this covers further projections, copies into structs, arrays and optionals, growable arrays
//! and owners, calls that return links into their arguments (by their summaries), nested `lock` blocks and match
//! arms on places behind the binding. Values *read* from the locked storage are not tracked: shared-mutable storage
//! holds no links other than `&sync` / `&mut sync` ones, which need a lock of their own.
//!
//! **The obligation.** A tracked link must not
//!
//! - escape the holders of the function (stored into a global, into storage a parameter gives access to, returned,
//!   passed to a function that may keep it, given to a task), or
//! - be held by any holder or carrier when the block releases its lock, except a local that dies in the same exit
//!   before any destructor runs: a destructor of another local could read the link through that one.
//!
//! Where the analysis cannot tell (a link of several possible origins), it assumes the link may be tracked: the
//! check rejects rather than accepts. Checked in every mode; not in the instrumentation table.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::datastructures::ir::mir::{
    Body, Local, Place, Projection, RETURN_PLACE, Rvalue, StatementKind,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::passes::hbc::lifetime::{Event, LinkFlow, Location, Point, Pts, Tgt};
use crate::passes::hbc::summaries::{self, Summaries};
use crate::passes::hbc::types::TypeRel;
use crate::passes::mir_build::{effect_of, mentions_of_terminator, successors};
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;
use crate::utils::fx_hash::FxHashMap;
use crate::utils::items::def_module;

/// The errors of links derived from bindings of `lock` blocks on shared-mutable storage that outlive their blocks,
/// in all `bodies`.
pub(crate) fn check(
    rel: &TypeRel,
    program: &Program,
    bodies: &FxHashMap<DefId, Body>,
    sums: &summaries::Shared,
) -> Vec<Diag> {
    let mut defs: Vec<&DefId> = bodies.iter().filter(|(_, b)| !b.sync_bindings.is_empty()).map(|(d, _)| d).collect();
    if defs.is_empty() {
        return Vec::new();
    }
    defs.sort();
    let sums = sums.get();
    defs.into_iter().flat_map(|d| BodyCheck::new(rel, program, &bodies[d], sums).errors()).collect()
}

/// How a tracked link outlives its block.
enum Leak {
    /// it escapes the holders of the function (the message part saying how)
    Escapes(String),
    /// `holder` still holds it when the block releases its lock at `release`
    Held { holder: Local, release: Location },
}

/// One leak of a link derived from `binding`, found at `span`.
struct Found {
    binding: Local,
    span: Span,
    leak: Leak,
}

/// A link created to a place behind a binding, for messages.
struct Creation {
    span: Span,
    /// the link as the program writes it (`&mut r.n`, `r.v[..]`)
    link: String,
    /// the place it links to (`r.n`)
    place: String,
}

/// Per binding and holder: where a tracked link is first stored into the holder.
type Stores = BTreeMap<(Local, Local), Span>;
/// Per binding: the links created to places behind it.
type Creations = BTreeMap<Local, Vec<Creation>>;

/// The check of one body.
struct BodyCheck<'c> {
    program: &'c Program,
    body: &'c Body,
    flow: LinkFlow<'c>,
}

impl<'c> BodyCheck<'c> {
    fn new(rel: &'c TypeRel<'c>, program: &'c Program, body: &'c Body, sums: &'c Summaries) -> BodyCheck<'c> {
        BodyCheck { program, body, flow: LinkFlow::new(rel, body, sums).scoping_locks() }
    }

    /// The bindings whose links are among `targets`.
    fn tracked(&self, targets: &BTreeSet<Tgt>) -> BTreeSet<Local> {
        let binding = |t: &Tgt| match t {
            Tgt::Local(l) | Tgt::Owned(l) if self.body.sync_bindings.contains_key(l) => Some(*l),
            _ => None,
        };
        targets.iter().filter_map(binding).collect()
    }

    fn errors(&self) -> Vec<Diag> {
        let mut found: Vec<Found> = Vec::new();
        let mut stores: Stores = BTreeMap::new();
        let mut creations: Creations = BTreeMap::new();
        self.flow.before_each_at(&mut |s, at, point| {
            let span = match point {
                Point::Statement(st) => st.origin.span,
                Point::Call(t) => t.origin.span,
            };
            let mut after = s.clone();
            let mut events = Vec::new();
            match point {
                Point::Statement(st) => self.flow.statement(&mut after, &st.kind, &mut |e| events.push(e)),
                Point::Call(t) => self.flow.terminator(&mut after, &t.kind, &mut |e| events.push(e)),
            }
            for e in events {
                if let Event::Escape(targets, how) = e {
                    for binding in self.tracked(&targets) {
                        let leak = Leak::Escapes(self.flow.escape_desc(self.program, &how));
                        found.push(Found { binding, span, leak });
                    }
                }
            }
            for (h, ts) in after.iter().filter(|(h, _)| *h != RETURN_PLACE) {
                let before = s.get(&h).map(|b| self.tracked(b)).unwrap_or_default();
                for binding in self.tracked(ts).difference(&before) {
                    let entry = stores.entry((*binding, h)).or_insert(span);
                    if span.lo < entry.lo {
                        *entry = span;
                    }
                }
            }
            let Point::Statement(st) = point else { return };
            match &st.kind {
                StatementKind::Assign(_, rv @ (Rvalue::Link { place, .. } | Rvalue::SliceOf { place, .. }))
                    if self.flow.scoped_binding(place) =>
                {
                    creations.entry(place.local).or_default().push(self.creation(span, rv, place));
                }
                StatementKind::ReleaseLocks { targets } => {
                    let places: Vec<&Place> = targets.iter().map(|(p, _)| p).collect();
                    found.extend(self.held_at_release(s, at, &places))
                }
                StatementKind::ReleaseInner { places, .. } => {
                    found.extend(self.held_at_release(s, at, &places.iter().collect::<Vec<_>>()))
                }
                _ => {}
            }
        });
        found.sort_by_key(|f| (f.span.lo, f.binding));
        let mut seen = BTreeSet::new();
        let mut out = Vec::new();
        for f in found {
            let key = match &f.leak {
                Leak::Escapes(why) => (f.binding, None, why.clone()),
                Leak::Held { holder, .. } => (f.binding, Some(*holder), String::new()),
            };
            if seen.insert(key) {
                out.push(self.error(&f, &stores, &creations));
            }
        }
        out
    }

    /// The holders that still hold links derived from the bindings whose locks the statement at `at` releases.
    fn held_at_release(&self, s: &Pts, at: Location, targets: &[&Place]) -> Vec<Found> {
        let released: Vec<Local> = self
            .body
            .sync_bindings
            .iter()
            .filter(|(_, locked)| targets.contains(locked))
            .map(|(b, _)| *b)
            .collect();
        if released.is_empty() {
            return Vec::new();
        }
        let (ended, _) = self.after_release(at);
        let span = self.body.blocks[at.0].statements[at.1].origin.span;
        let mut out = Vec::new();
        for (h, ts) in s.iter().filter(|(h, _)| *h != RETURN_PLACE && !ended.contains(h)) {
            for binding in self.tracked(ts).into_iter().filter(|b| released.contains(b) && *b != h) {
                out.push(Found { binding, span, leak: Leak::Held { holder: h, release: at } });
            }
        }
        out
    }

    /// What the exit of a block does right after the release at `at`: the locals that end before any destructor runs,
    /// and the first local whose destruction runs one. The destructors of a group run before the links of its members
    /// end, so none of its members ends before them.
    fn after_release(&self, at: Location) -> (BTreeSet<Local>, Option<Local>) {
        let destructs = |p: &&Place| !self.flow.rel.place_destructors(&self.body.locals, p).is_empty();
        let mut ended = BTreeSet::new();
        for st in &self.body.blocks[at.0].statements[at.1 + 1..] {
            let places = match &st.kind {
                StatementKind::DestroyGroup { places, .. } => places.as_slice(),
                StatementKind::Drop(p) => std::slice::from_ref(p),
                StatementKind::StorageDead(l) => {
                    ended.insert(*l);
                    continue;
                }
                StatementKind::ReleaseLocks { .. } | StatementKind::ReleaseInner { .. } => continue,
                _ => break,
            };
            if let Some(p) = places.iter().find(destructs) {
                return (ended, Some(p.local));
            }
            ended.extend(places.iter().filter_map(Place::whole_local));
        }
        (ended, None)
    }

    /// The first use of `holder` after the statement at `at`, on some path (`None` if it is defined again or ends
    /// first on every path).
    fn later_use(&self, holder: Local, at: Location) -> Option<Span> {
        let mut todo: VecDeque<Location> = [(at.0, at.1 + 1)].into();
        let mut seen = BTreeSet::new();
        while let Some((b, from)) = todo.pop_front() {
            if !seen.insert((b, from)) {
                continue;
            }
            let block = &self.body.blocks[b];
            let mut ended = false;
            for st in &block.statements[from.min(block.statements.len())..] {
                let (used, defined) = effect_of(&st.kind);
                if used.contains(&holder) {
                    return Some(st.origin.span);
                }
                if defined.contains(&holder) {
                    ended = true;
                    break;
                }
            }
            if ended {
                continue;
            }
            if mentions_of_terminator(&block.terminator).contains(&holder) {
                return Some(block.terminator.origin.span);
            }
            todo.extend(successors(&block.terminator.kind).map(|s| (s.0 as usize, 0)));
        }
        None
    }

    /// A place behind a binding as the program writes it: the binding denotes the locked place itself (`r`, not
    /// `*r`).
    fn place_text(&self, p: &Place) -> String {
        match p.projection.as_slice() {
            [Projection::Deref] => self.body.local(p.local).name.clone().unwrap_or_else(|| self.flow.desc(p)),
            _ => self.flow.desc(p),
        }
    }

    fn creation(&self, span: Span, rv: &Rvalue, place: &Place) -> Creation {
        let text = self.place_text(place);
        let link = match rv {
            Rvalue::SliceOf { .. } => format!("{text}[..]"),
            Rvalue::Link { mutable: true, .. } => format!("&mut {text}"),
            _ => format!("&{text}"),
        };
        Creation { span, link, place: text }
    }

    fn name(&self, l: Local) -> String {
        match &self.body.local(l).name {
            Some(n) => format!("`{n}`"),
            None => "a temporary".to_string(),
        }
    }

    fn error(&self, f: &Found, stores: &Stores, creations: &Creations) -> Diag {
        let binding = self.name(f.binding);
        // the escaping store: where the link leaves, or where it is stored into the holder that outlives the block
        let (store, rest) = match &f.leak {
            Leak::Escapes(why) => (f.span, why.clone()),
            Leak::Held { holder, .. } => {
                let store = stores.get(&(f.binding, *holder)).copied().unwrap_or(f.span);
                (store, format!("{} still holds it when the block ends", self.name(*holder)))
            }
        };
        // the creation inside the store, else the first one
        let created = creations.get(&f.binding).and_then(|cs| {
            let inside = |c: &&Creation| store.lo <= c.span.lo && c.span.hi <= store.hi;
            cs.iter().find(inside).or_else(|| cs.iter().min_by_key(|c| c.span.lo))
        });
        let msg = format!("a link into the storage locked as {binding} outlives its `lock` block: {rest}");
        let module = def_module(self.program, self.body.owner);
        let bound = format!("{binding} is bound here; the lock is released where its block ends");
        let mut d = Diag::error(module, store, msg).local_label(self.body.local(f.binding).span, bound);
        if let Some(c) = created.filter(|c| c.span != store) {
            d = d.local_label(c.span, format!("the link into the locked storage is created here (`{}`)", c.link));
        }
        let holder = match &f.leak {
            Leak::Held { holder, release } => {
                d = self.holder_labels(d, *holder, store, *release);
                self.body.local(*holder).name.clone()
            }
            Leak::Escapes(_) => {
                d = d.local_label(store, "the link leaves the block here");
                None
            }
        };
        let copy = match (created, holder) {
            (Some(c), Some(h)) => {
                format!("copy the value out instead (`{h} = {}` with `{h}` declared as a value)", c.place)
            }
            (Some(c), None) => format!("copy the value out instead (`{}`)", c.place),
            (None, _) => "copy the values out instead of links to them".to_string(),
        };
        d.note(
            "after the `lock` block other threads may write the `sync` storage: a link into it that is used \
             later races with them, and no runtime check can tell this thread's lock from another reader's",
        )
        .hint(format!("{copy}, or do the work inside the `lock` block"))
    }

    /// The labels of a holder that outlives the block: the store into it, its declaration and its first use after
    /// the `release` of the lock.
    fn holder_labels(&self, d: Diag, holder: Local, store: Span, release: Location) -> Diag {
        let name = self.name(holder);
        let mut d = d.local_label(store, format!("the link is stored into {name} here"));
        if self.body.local(holder).name.is_some() {
            d = d.local_label(self.body.local(holder).span, format!("{name} is declared here"));
        }
        match self.later_use(holder, release) {
            Some(used) => d.local_label(used, format!("{name} is used here, after the lock is released")),
            None => match self.after_release(release).1 {
                Some(l) => {
                    let destroyed = self.name(l);
                    let why = format!("the destructor of {destroyed} runs after the lock is released and may read the link");
                    d.local_label(self.body.local(l).span, why)
                }
                None => d,
            },
        }
    }
}
