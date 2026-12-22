//! The symbolic state of one window of the invariant check ([`super::window`]): the objects the path has named, what
//! is known about their fields at the start of the window and now, and the values of the locals.

use std::collections::{BTreeMap, BTreeSet};

use super::{Candidate, Candidates, Fact, FieldIs, FieldRef, Rel, View};
use crate::datastructures::ir::mir::Local;
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::TyId;

/// An object named by the path (index into [`State::objs`]).
pub(super) type Sym = usize;

/// A symbolic value.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum V {
    /// anything
    Unknown,
    /// the optional is `none`
    None,
    /// not `none`; what it holds is not followed
    Some,
    /// a link or owner of the object (also as the payload of an optional)
    Ptr(Sym),
    /// the struct value that is the object
    Agg(Sym),
    /// a link to storage that holds no struct: a variable, or a field of an object
    At(Slot),

    Bool(bool),
}

impl V {
    /// Whether the value is known not to be `none`.
    pub(super) fn is_some(self) -> bool {
        matches!(self, V::Some | V::Ptr(_) | V::Agg(_) | V::At(_))
    }
}

/// Where an object comes from, which decides what it may be equal to.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Kind {
    /// built or allocated in this window: different from every object that existed at its start
    New,
    /// existed at the start of the window (the target of a parameter, a local, the target of an untouched field)
    Old,
    /// found in storage the state does not model: it existed at the start, or is a new object that escaped there
    Any,
}

#[derive(Debug, Clone)]
pub(super) struct Obj {
    /// its struct type
    pub ty: TyId,
    pub kind: Kind,
    /// a link or owner of it (or the value itself) was stored where the state does not follow it
    pub escaped: bool,
    /// destroyed in this window
    pub dead: bool,
    /// the local whose frame storage holds it, for objects first named as a local
    pub home: Option<Local>,
    /// how the source names it, if it does
    pub name: Option<String>,
    /// at the start of the window an owner in a variable of this function held it: no object owned it
    pub rooted: bool,
    /// field values at the start of the window, as far as known
    pub init: BTreeMap<u32, V>,
    /// field values written in this window
    pub cur: BTreeMap<u32, V>,
}

/// Storage the state models.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(super) enum Slot {
    Local(Local),
    Field(Sym, u32),
}

#[derive(Debug, Clone, Default)]
pub(super) struct State {
    pub objs: Vec<Obj>,
    /// the values of the locals; a local without an entry holds what it held at the start of the window
    pub locals: BTreeMap<Local, V>,
    /// the objects found in unmodelled storage by the statement being executed, in the order of their use (a
    /// statement is executed again after a case split)
    pub scratch: Vec<Sym>,
    /// ownership at the start of the window on ways no owner field of which was written since
    pub within: Vec<Within>,
    /// ownership at the start of the window (every fact that was ever in `within`)
    pub within_start: Vec<Within>,
    /// `(x, f)`: an owner field below `x` was written, so the target of the link in `x.f` (unwritten) may no longer
    /// be owned by `x`
    pub moved_below: BTreeSet<(Sym, u32)>,
    /// candidates that a statement of the window has broken for objects the path cannot name
    pub violated: Vec<Candidate>,
    /// slots a link to which was stored where the state does not follow it ([`State::lose`])
    pub lost: BTreeSet<Slot>,
    /// the facts about locals the window starts with, until they are recorded as ownership facts: the object the
    /// one points to is owned by the object the other denotes
    pub assume: Vec<Rel>,
    /// `(local, field)`: the object the local points to has `none` in the field at the start of the window; like
    /// `assume`, until recorded
    pub assume_none: Vec<(Local, u32)>,
    /// The *cells* of the window, by the type of what they hold: storage without a struct that a link of unknown
    /// origin points to and that is neither a field of a struct nor a variable of this function (a variable of a
    /// caller, an element, a payload). Cell `k` is modelled as a variable behind the locals of the body
    /// ([`State::cell`]); an owner it held at the start of the window was owned by no object through a field.
    pub cells: Vec<TyId>,
    /// the writes of the window to fields of structs, in the order of their execution, with the statement: for
    /// the report of a candidate the window does not re-establish. (A new object counts as a write to all fields
    /// of its struct: field `u32::MAX`.)
    pub writes: Vec<(FieldRef, Span)>,
    /// the facts about fields the window starts with; like `assume`, until recorded
    pub assume_fields: Vec<FieldIs>,
    /// the view through which the loop head the window starts at is seen, until its statement is executed
    pub assume_view: Option<View>,
    /// the view (as a fact) a window on the path to this point started with: what fails from here on may fail
    /// because that view is wrong. Kept from window to window.
    pub viewed: Option<Fact>,
    /// the locals that hold a value: assigned (or a parameter) and not moved out of, given up or dead since. Kept
    /// from window to window.
    pub holding: BTreeSet<Local>,
    /// the locals a link to which was created: in later windows such a link may be anywhere. Kept from window to
    /// window.
    pub linked: BTreeSet<Local>,
    /// the statement (block, index) before which the window was ended because it runs a destructor: it is not ended
    /// again when the statement is executed again after a case split
    pub synced_at: Option<(usize, usize)>,
}

impl State {
    /// The state a window starts in: nothing is known but which locals hold a value.
    pub(super) fn start(holding: BTreeSet<Local>, linked: BTreeSet<Local>) -> State {
        let lost = linked.iter().map(|l| Slot::Local(*l)).collect();
        State { holding, linked, lost, ..State::default() }
    }

    /// The state the next window starts in.
    pub(super) fn next_window(&self) -> State {
        State { viewed: self.viewed, ..State::start(self.holding.clone(), self.linked.clone()) }
    }

    /// The slot of cell `k` in a body with `locals` locals.
    pub(super) fn cell(locals: usize, k: usize) -> Slot {
        Slot::Local(Local((locals + k) as u32))
    }

    /// A new cell for storage of type `ty`.
    pub(super) fn add_cell(&mut self, locals: usize, ty: TyId) -> Slot {
        self.cells.push(ty);
        State::cell(locals, self.cells.len() - 1)
    }

    /// A write the state does not follow may have written any cell: nothing is known about them any more.
    pub(super) fn lose_cells(&mut self, locals: usize) {
        for k in 0..self.cells.len() {
            self.lose(State::cell(locals, k));
        }
    }

    pub(super) fn add(&mut self, ty: TyId, kind: Kind) -> Sym {
        let obj = Obj {
            ty,
            kind,
            escaped: false,
            dead: false,
            home: None,
            name: None,
            rooted: false,
            init: BTreeMap::new(),
            cur: BTreeMap::new(),
        };
        self.objs.push(obj);
        self.objs.len() - 1
    }

    /// A link to the slot is stored where the state does not follow it: from now on the slot may be written
    /// without the state seeing it, so nothing is known about its value.
    pub(super) fn lose(&mut self, slot: Slot) {
        self.set(slot, V::Unknown);
        self.lost.insert(slot);
    }

    /// The value in the slot, if anything is known about it.
    pub(super) fn get(&self, slot: Slot) -> Option<V> {
        if self.lost.contains(&slot) {
            return Some(V::Unknown);
        }
        match slot {
            Slot::Local(l) => self.locals.get(&l).copied(),
            Slot::Field(o, i) => self.val(o, i),
        }
    }

    /// The value of a field now: what was written, else what it held at the start.
    pub(super) fn val(&self, o: Sym, i: u32) -> Option<V> {
        let obj = &self.objs[o];
        obj.cur.get(&i).or_else(|| obj.init.get(&i)).copied()
    }

    /// Whether the value in the slot was there at the start of the window (it was not written since).
    pub(super) fn is_unwritten(&self, slot: Slot) -> bool {
        match slot {
            Slot::Local(l) => !self.locals.contains_key(&l),
            Slot::Field(o, i) => !self.objs[o].cur.contains_key(&i),
        }
    }

    /// Writes the slot.
    pub(super) fn set(&mut self, slot: Slot, v: V) {
        let v = if self.lost.contains(&slot) { V::Unknown } else { v };
        match slot {
            Slot::Local(l) => {
                self.locals.insert(l, v);
            }
            Slot::Field(o, i) => {
                self.objs[o].cur.insert(i, v);
            }
        }
    }

    /// Records what the path has learned about the value in the slot (no write). Returns whether the state is still
    /// possible: a value at the start of the window must agree with the invariants that held then.
    pub(super) fn refine(&mut self, inv: &Candidates, slot: Slot, v: V) -> bool {
        if self.lost.contains(&slot) {
            return true;
        }
        match slot {
            Slot::Local(l) => {
                self.locals.insert(l, v);
                true
            }
            Slot::Field(o, i) if self.objs[o].cur.contains_key(&i) => {
                self.objs[o].cur.insert(i, v);
                true
            }
            Slot::Field(o, i) => self.set_init(inv, o, i, v),
        }
    }

    /// Records the value a field held at the start of the window and what the invariants then say about other
    /// fields. Returns whether this is consistent with what is known.
    fn set_init(&mut self, inv: &Candidates, o: Sym, i: u32, v: V) -> bool {
        match (self.objs[o].init.get(&i).copied(), v) {
            (Some(old), _) if old == v => return true,
            (Some(V::None), _) => return !v.is_some(),
            (Some(old), V::None) if old.is_some() => return false,
            (Some(V::Ptr(p)), V::Ptr(q)) => return p == q,
            (Some(V::Ptr(_)), _) => return true,
            _ => {}
        }
        if matches!(v, V::Unknown | V::Bool(_)) {
            return true;
        }
        self.objs[o].init.insert(i, v);
        let field = FieldRef { strukt: self.objs[o].ty, field: i };
        for c in inv.about(field) {
            let ok = match *c {
                Candidate::NoneTogether { when, then, .. } if when == i && v == V::None => {
                    self.set_init(inv, o, then, V::None)
                }
                Candidate::NoneTogether { when, then, .. } if then == i && v.is_some() => {
                    self.set_init(inv, o, when, V::Some)
                }
                Candidate::End { holder, target } if holder == field => match v {
                    V::Ptr(p) => self.set_init(inv, p, target.field, V::None),
                    _ => true,
                },
                // the object's field was not `none`: nobody's holder field pointed to it
                Candidate::End { holder, target } if target == field && v.is_some() => !self.holds_at_start(holder, o),
                Candidate::Unique(f) if f == field => match v {
                    V::Ptr(p) => !(0..self.objs.len()).any(|y| y != o && self.started_with(y, f, p)),
                    _ => true,
                },
                Candidate::Mirror { back, forward } if back == field => match v {
                    V::Ptr(p) => self.set_init(inv, p, forward.field, V::Ptr(o)),
                    _ => true,
                },
                // the forward field does not point to an object whose back field points here
                Candidate::Mirror { back, forward } if forward == field => {
                    let target = match v {
                        V::Ptr(m) => Some(m),
                        _ => None,
                    };
                    !(0..self.objs.len()).any(|m| Some(m) != target && self.started_with(m, back, o))
                }
                Candidate::Owned(f) if f == field => {
                    if let V::Ptr(p) = v {
                        let fact = Within { below: p, above: o, holder: o };
                        self.within.push(fact);
                        self.within_start.push(fact);
                    }
                    true
                }
                _ => true,
            };
            if !ok {
                return false;
            }
        }
        true
    }

    /// Whether the object `y` is of the struct of `f` and its field `f` held a pointer to `p` at the start.
    pub(super) fn started_with(&self, y: Sym, f: FieldRef, p: Sym) -> bool {
        self.objs[y].ty == f.strukt && self.objs[y].init.get(&f.field) == Some(&V::Ptr(p))
    }

    /// Whether a named object's field `f` held a pointer to `p` at the start of the window.
    pub(super) fn holds_at_start(&self, f: FieldRef, p: Sym) -> bool {
        (0..self.objs.len()).any(|y| self.started_with(y, f, p))
    }

    /// The named objects of type `ty` that an object found now may be: `from_start` for the value of storage that
    /// was not written in this window (it existed at the start), else anything that existed at the start or escaped.
    pub(super) fn may_be(&self, ty: TyId, from_start: bool) -> Vec<Sym> {
        let fits = |o: &Obj| match o.kind {
            Kind::Old | Kind::Any => true,
            Kind::New => !from_start && o.escaped,
        };
        (0..self.objs.len()).filter(|&s| self.objs[s].ty == ty && !self.objs[s].dead && fits(&self.objs[s])).collect()
    }
}

/// Which owner fields count when the state is asked what owns an object.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum When {
    /// as the heap is now
    Now,
    /// as it was at the start of the window
    Start,
    /// fields that hold what they held at the start
    Unwritten,
}

/// A fact about ownership at the start of the window, from an `Owned` invariant: `below` was owned, through owner
/// fields, by `above`, which is the `holder` of the invariant's link or an object the holder owned.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Within {
    pub below: Sym,
    pub above: Sym,
    pub holder: Sym,
}

/// Ownership through owner fields. `owner(ty, i)`: whether field `i` of the struct type `ty` holds an owner.
impl State {
    /// The object that owns `p`, as far as the state knows: the one with an owner field (or an inline struct
    /// field) holding it.
    pub(super) fn parent(&self, owner: &dyn Fn(TyId, u32) -> bool, p: Sym, when: When) -> Option<Sym> {
        (0..self.objs.len()).find(|&q| {
            let obj = &self.objs[q];
            let holds = |(i, v): (&u32, &V)| match *v {
                V::Ptr(c) => c == p && owner(obj.ty, *i),
                V::Agg(c) => c == p,
                _ => false,
            };
            let unwritten = |(i, _): &(&u32, &V)| !obj.cur.contains_key(i);
            q != p
                && match when {
                    When::Start => obj.init.iter().any(holds),
                    When::Unwritten => obj.init.iter().filter(unwritten).any(holds),
                    When::Now => obj.init.iter().filter(unwritten).any(holds) || obj.cur.iter().any(holds),
                }
        })
    }

    /// `p` and the objects that owned it at the start of the window, as far as known: by owner fields and by the
    /// facts of `within_start`.
    pub(super) fn above_at_start(&self, owner: &dyn Fn(TyId, u32) -> bool, p: Sym) -> Vec<Sym> {
        let mut out = vec![p];
        let mut next = 0;
        while let Some(&c) = out.get(next) {
            next += 1;
            let parents = self.parent(owner, c, When::Start).into_iter();
            let by_fact = self.within_start.iter().filter(|w| w.below == c).map(|w| w.above);
            for a in parents.chain(by_fact).collect::<Vec<_>>() {
                if !out.contains(&a) {
                    out.push(a);
                }
            }
        }
        out
    }

    /// `p` and every object that owned it at the start of the window, if the state knows them all: the chain of
    /// owner fields from `p` up ends at an object that a variable held (nothing owned that one).
    pub(super) fn owners_up_to_variable(&self, owner: &dyn Fn(TyId, u32) -> bool, p: Sym) -> Option<Vec<Sym>> {
        let mut chain = vec![p];
        let mut top = p;
        while !self.objs[top].rooted {
            top = self.parent(owner, top, When::Start).filter(|q| !chain.contains(q))?;
            chain.push(top);
        }
        Some(chain)
    }

    /// Whether `p` is owned by `x` now (strictly below it), as far as the state knows: the owner fields, and the
    /// ways of the start that were not cut ([`State::within`]), lead from `p` up to `x`.
    pub(super) fn owned_by(&self, owner: &dyn Fn(TyId, u32) -> bool, p: Sym, x: Sym) -> bool {
        let mut seen = vec![p];
        let mut next = 0;
        while let Some(&c) = seen.get(next) {
            next += 1;
            let parents = self.parent(owner, c, When::Now).into_iter();
            let by_fact = self.within.iter().filter(|w| w.below == c).map(|w| w.above);
            for a in parents.chain(by_fact).collect::<Vec<_>>() {
                if a == x {
                    return true;
                }
                if !seen.contains(&a) {
                    seen.push(a);
                }
            }
        }
        false
    }

    /// Makes the facts of [`State::within`] as precise as the known fields allow. `relevant(ty, below)`: the owner
    /// fields of the struct type `ty` through which it may own an object of struct type `below`.
    ///
    /// - *Up*: the object whose (unwritten) owner field holds `below` lies on the way, so it is within `above` too.
    /// - *Down*: if `above` can own `below` through one field only and that field (unwritten) holds another object,
    ///   `below` is within that object.
    pub(super) fn sharpen(
        &mut self,
        owner: &dyn Fn(TyId, u32) -> bool,
        relevant: &dyn Fn(TyId, TyId) -> std::rc::Rc<Vec<u32>>,
    ) {
        let mut i = 0;
        while let Some(&w) = self.within.get(i) {
            i += 1;
            let mut derived = Vec::new();
            if let Some(q) = self.parent(owner, w.below, When::Unwritten)
                && q != w.above
            {
                derived.push(Within { below: q, ..w });
            }
            let fields = relevant(self.objs[w.above].ty, self.objs[w.below].ty);
            if let [f] = fields[..]
                && !self.objs[w.above].cur.contains_key(&f)
                && let Some(V::Ptr(c)) = self.objs[w.above].init.get(&f).copied()
                && c != w.below
            {
                derived.push(Within { above: c, ..w });
            }
            for d in derived {
                if !self.within.contains(&d) {
                    self.within.push(d);
                    if !self.within_start.contains(&d) {
                        self.within_start.push(d);
                    }
                }
            }
        }
    }
}
