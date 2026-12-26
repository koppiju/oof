//! Drop planning: what a scope-exit group or an overwrite destroys, given the initialization state before it
//! (book: `hbc/destruction.md`, "Partially moved objects").
//!
//! A struct with a user destructor that has been partially moved out (and was assigned as a whole before) still runs
//! its destructor: the plan gets a *destructor action* for it, which tells the destructor which fields are available
//! (statically, or by the drop flags of the moved parts), followed by the destruction of the remaining initialized
//! parts. Not so if the destructor may take its receiver apart (`a, b := self`): then nothing is left after it, and
//! only the destruction of a whole value finds out whether it did. No part of such a value can be moved out alone,
//! since its destructor uses all of `self`, so it is destroyed as a whole wherever it holds a value. An owner whose
//! target has been (partially) moved out is destroyed as a *shell*: the remaining initialized parts of the target are
//! destroyed on their own, and the owner contributes only the target's storage, which is checked (`L`: links may still
//! point into it) and freed (book: `ownership/copy-move.md`, "Transfers"). Likewise, a local with a header whose value
//! is not destroyed as a whole at the end of its scope (it has been moved out completely or in part, or was never fully
//! initialized) contributes its *frame storage*, which is checked: a link into it would dangle once the frame storage
//! ends, whatever parts remain.

use std::cell::Cell;
use std::rc::Rc;

use super::dataflow::{Analysis, State};
use crate::datastructures::ir::mir::{Local, LocalDecl, Place, Projection, StatementKind};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyKind;

/// One destruction to perform at a drop site.
#[derive(Clone)]
pub(super) struct Action {
    pub place: Place,
    /// the path whose drop flag the destruction is conditional on
    pub flag: Option<usize>,
    /// the paths around it whose values must not be complete, from the outermost to the innermost: where the drop flag
    /// of one is set, an action before this one destroys that value as a whole
    pub unless: Vec<usize>,
    pub role: Role,
    /// the value is a growable array of linear elements: it must be empty when it is destroyed (a static obligation,
    /// D100, set by the [linearity](super::linearity) check)
    pub must_be_empty: bool,
}

/// What an action destroys of the value at its place.
#[derive(Clone)]
pub(super) enum Role {
    /// the whole value
    Value,
    /// only the storage of the owner's target (its contents have been moved out or are destroyed by actions of
    /// their own)
    Shell,
    /// only the frame storage of a local with a header that is not destroyed as a whole at the end of its scope:
    /// it is checked (links may point into it); its remaining parts are destroyed by actions of their own
    Storage,
    /// only the user destructor of the partially moved struct runs, told the availability of each field; its
    /// remaining parts are destroyed by actions of their own
    Destructor(Vec<Availability>),
    /// a marker for the [linearity](super::linearity) check, which removes it (it is never elaborated): the value,
    /// a struct with a destructor whose parts are tracked on their own, may still be intact here (on some path
    /// nothing has been moved out of it, e.g. it was consumed as a whole on one branch and only a field was read on
    /// the other). If its type is linear, this destroys a linear value implicitly, even where the other actions
    /// destroy only its remaining fields (a destructor provided by the compiler does not run on a partially moved
    /// value).
    Intact,
    /// the value is given up by the error-path destructor `dtor` of its type (`@implicit(on_error)`, book:
    /// `errors.md`, "Error-path destructors"), called on it like `T::drop(x)`; set by the
    /// [linearity](super::linearity) check at error exits. `payload`: the place is an optional, whose payload is
    /// given up if it holds one.
    ErrorDrop { dtor: DefId, payload: bool },
}

/// Whether a field of a partially moved struct is available when its destructor runs.
#[derive(Clone)]
pub(super) enum Availability {
    Available,
    MovedOut,
    /// available if the drop flags of all these paths are set
    Flags(Vec<usize>),
}

impl Action {
    pub fn new(place: Place, flag: Option<usize>, role: Role) -> Action {
        Action { place, flag, unless: Vec::new(), role, must_be_empty: false }
    }

    pub fn value(place: Place, flag: Option<usize>) -> Action {
        Action::new(place, flag, Role::Value)
    }

    /// The paths whose drop flags the action reads.
    pub fn flags(&self) -> impl Iterator<Item = usize> + '_ {
        let fields: &[Availability] = match &self.role {
            Role::Destructor(fields) => fields,
            _ => &[],
        };
        let field_flags = fields.iter().flat_map(|a| match a {
            Availability::Flags(fs) => fs.as_slice(),
            _ => &[],
        });
        self.flag.iter().chain(&self.unless).chain(field_flags).copied()
    }
}

/// What a drop site does next.
pub(super) enum Step<'p> {
    /// these destructions, as one group
    Group(Vec<&'p Action>),
    /// the call of an error-path destructor
    ErrorDrop(&'p Action),
    /// this destruction where the drop flag of the path is set
    If(usize, &'p Action),
    /// the first actions where the drop flag of the path is set, so that its value is destroyed as a whole; the others,
    /// which destroy the parts of that value, where it is not
    Either(usize, Pending<'p>, Pending<'p>),
}

/// How many destructions that still depend on a flag the drop sites of a function may write a second time, so that several
/// values that may be in parts die in one group. Without a limit, every further such value would double the code. Where
/// the limit is reached, a link that leads past the next such value counts as a link from outside: the lifetime check then
/// stops the program although nothing dangles.
#[derive(Clone)]
pub(super) struct Copies(Rc<Cell<usize>>);

impl Copies {
    const MAX: usize = 16;

    /// The copies that a function may make.
    pub fn of_function() -> Copies {
        Copies(Rc::new(Cell::new(Self::MAX)))
    }

    /// Whether `n` more copies may be made; if so, they are counted.
    fn take(&self, n: usize) -> bool {
        let left = self.0.get().checked_sub(n);
        self.0.set(left.unwrap_or(self.0.get()));
        left.is_some()
    }
}

/// The actions still to be performed on one way through a drop site.
pub(super) struct Pending<'p> {
    actions: Vec<&'p Action>,
    /// the paths whose drop flags have been tested on this way
    tested: Vec<usize>,
    copies: Copies,
}

impl<'p> Pending<'p> {
    pub fn all(actions: impl IntoIterator<Item = &'p Action>, copies: &Copies) -> Pending<'p> {
        Pending { actions: actions.into_iter().collect(), tested: Vec::new(), copies: copies.clone() }
    }

    /// The path whose drop flag decides next whether `action` is performed, and whether it has to be set.
    fn condition(&self, action: &Action) -> Option<(usize, bool)> {
        let unless = action.unless.iter().map(|p| (*p, false));
        unless.chain(action.flag.map(|p| (p, true))).find(|(p, _)| !self.tested.contains(p))
    }

    /// `actions` where the drop flag of path `p` is known to be `set`.
    fn where_flag(&self, actions: &[&'p Action], p: usize, set: bool) -> Pending<'p> {
        let excluded = |a: &Action| if set { a.unless.contains(&p) } else { a.flag == Some(p) };
        Pending {
            actions: actions.iter().filter(|a| !excluded(a)).copied().collect(),
            tested: self.tested.iter().copied().chain([p]).collect(),
            copies: self.copies.clone(),
        }
    }

    /// The steps that perform the actions, in order. Runs of unconditional ones form a group, and a value that is
    /// destroyed as a whole or in parts takes the run around it along, whichever it is: a link between two members of a
    /// group is none from outside. The run is copied into both ways for that; if the [`Copies`] of the function do not
    /// allow it, only up to the next value of this kind.
    pub fn steps(&self) -> Vec<Step<'p>> {
        let in_parts: Vec<usize> = self
            .actions
            .iter()
            .filter_map(|a| self.condition(a).and_then(|(p, set)| (!set).then_some(p)))
            .collect();
        let decision = |a: &Action| self.condition(a).map(|(p, _)| p).filter(|p| in_parts.contains(p));
        let is_error_drop = |a: &Action| matches!(a.role, Role::ErrorDrop { .. });
        let in_run = |a: &Action| decision(a).is_some() || (self.condition(a).is_none() && !is_error_drop(a));
        let mut out = Vec::new();
        let mut rest = &self.actions[..];
        while let Some(&action) = rest.first() {
            let run = &rest[..rest.iter().take_while(|a| in_run(a)).count()];
            let shared = run.iter().find_map(|a| decision(a));
            let (n, step) = match (shared, self.condition(action)) {
                (Some(p), _) => {
                    // unconditional members may always come along: only further decisions multiply the code
                    let of_other_value = |a: &&&Action| decision(a).is_some_and(|d| d != p);
                    let n = if self.copies.take(run.iter().filter(of_other_value).count()) {
                        run.len()
                    } else {
                        run.iter().take_while(|a| !of_other_value(a)).count()
                    };
                    (n, Step::Either(p, self.where_flag(&run[..n], p, true), self.where_flag(&run[..n], p, false)))
                }
                _ if is_error_drop(action) => (1, Step::ErrorDrop(action)),
                (None, Some((p, _))) => (1, Step::If(p, action)),
                (None, None) => (run.len(), Step::Group(run.to_vec())),
            };
            out.push(step);
            rest = &rest[n..];
        }
        out
    }
}

/// The kind of a drop site.
pub(super) enum SiteKind {
    /// a scope-exit group
    Group,
    /// destruction of the old value before an overwrite
    Overwrite,
}

/// The elaboration of one drop site.
pub(super) struct Plan {
    pub kind: SiteKind,
    pub actions: Vec<Action>,
}

impl Analysis<'_, '_> {
    /// The plan of a drop site (an unelaborated `DestroyGroup` or a `Drop`) in state `s`; `None` for other
    /// statements.
    pub fn plan_site(&self, locals: &[LocalDecl], st: &StatementKind, s: &State) -> Option<Plan> {
        let mut actions = Vec::new();
        let kind = match st {
            StatementKind::DestroyGroup { places, check: None, .. } => {
                for p in places {
                    if let Some((i, true)) = self.paths.lookup(self.tcx, locals, p) {
                        let first = actions.len();
                        self.plan(i, p.clone(), s, &mut actions);
                        if self.storage_unchecked(p, &actions[first..]) {
                            actions.push(Action::new(p.clone(), None, Role::Storage));
                        }
                    }
                }
                SiteKind::Group
            }
            StatementKind::Drop(p) => {
                match self.paths.lookup(self.tcx, locals, p) {
                    Some((i, true)) => self.plan(i, p.clone(), s, &mut actions),
                    _ => {
                        if self.tcx.place_ty_id(locals, p).is_some_and(|t| self.tcx.needs_destroy(t)) {
                            actions.push(Action::value(p.clone(), None));
                        }
                    }
                }
                SiteKind::Overwrite
            }
            _ => return None,
        };
        Some(Plan { kind, actions })
    }

    /// Whether `place` is a local with a header whose frame storage the scope-exit actions `planned` for it do not
    /// check on every path: only the unconditional destruction of the whole value checks it (book:
    /// `hbc/destruction.md`, "Partially moved objects").
    fn storage_unchecked(&self, place: &Place, planned: &[Action]) -> bool {
        place.whole_local().is_some_and(|l| self.frame_links.contains_key(&l))
            && !planned.iter().any(|a| a.place == *place && a.flag.is_none() && matches!(a.role, Role::Value))
    }

    /// Whether destroying path `p` does anything.
    fn relevant(&self, p: usize) -> bool {
        let path = &self.paths.paths[p];
        self.tcx.needs_destroy(path.ty) || (path.proj.is_empty() && self.frame_links.contains_key(&path.local))
    }

    /// Whether path `p` is an optional that holds no payload on any path: destroying it does nothing.
    fn definitely_none(&self, p: usize, s: &State) -> bool {
        matches!(self.tcx.kind(self.paths.paths[p].ty), TyKind::Optional(_)) && !s.maybe_some(p)
    }

    /// The destructions of path `p` (at `place`): the whole value if it is fully initialized, nothing if it is
    /// definitely uninitialized or an optional that is definitely `none`, the destructor and the initialized parts of a
    /// partially moved struct (or the whole struct if its destructor may unpack it), the remaining parts and the shell
    /// of an owner whose target has been (partially) moved out, or a flagged destruction.
    fn plan(&self, p: usize, place: Place, s: &State, out: &mut Vec<Action>) {
        if !self.relevant(p) || self.definitely_none(p, s) {
            return;
        }
        if self.fully(p, s) {
            out.push(Action::value(place, None));
            return;
        }
        if !self.maybe_any(p, s) {
            return;
        }
        let path = &self.paths.paths[p];
        if path.children.is_empty() {
            out.push(Action::value(place, Some(p)));
            return;
        }
        match self.tcx.kind(path.ty) {
            TyKind::Struct { def, .. } if s.maybe_init(p) && self.unpacked_by_destructor(*def, &place) => {
                out.push(Action::value(place.clone(), s.maybe_uninit(p).then_some(p)));
                if s.maybe_in_parts(p) {
                    // where the value is not complete, only the fields assigned so far are destroyed
                    let first = out.len();
                    self.plan_fields(p, &place, &s.without_whole(p), out);
                    out[first..].iter_mut().for_each(|a| a.unless.insert(0, p));
                }
            }
            TyKind::Struct { def, .. } => {
                if s.maybe_whole(p) && self.has_destructor(*def, &place) {
                    out.push(Action::new(place.clone(), Some(p), Role::Intact));
                }
                if s.maybe_init(p) && self.runs_destructor(*def, &place) {
                    let fields = self.field_availability(p, *def, s);
                    let flag = s.maybe_uninit(p).then_some(p);
                    out.push(Action::new(place.clone(), flag, Role::Destructor(fields)));
                }
                self.plan_fields(p, &place, s, out);
            }
            TyKind::Owner { .. } => {
                // the only child of an owner is its target: destroy what remains of it, then free its storage if
                // the owner itself (not only its target) holds a value
                if let Some(c) = self.paths.child(p, &Projection::Deref) {
                    self.plan(c, place.project(Projection::Deref), s, out);
                }
                if s.maybe_init(p) {
                    let flag = s.maybe_uninit(p).then_some(p);
                    out.push(Action::new(place, flag, Role::Shell));
                }
            }
            _ => out.push(Action::value(place, Some(p))),
        }
    }

    /// The destructions of the fields of the struct at path `p` (at `place`).
    fn plan_fields(&self, p: usize, place: &Place, s: &State, out: &mut Vec<Action>) {
        for (i, fty) in self.tcx.struct_fields(self.paths.paths[p].ty).into_iter().enumerate() {
            let proj = Projection::Field(i as u32);
            let fp = place.project(proj.clone());
            match self.paths.child(p, &proj) {
                Some(c) => self.plan(c, fp, s, out),
                None if !self.tcx.needs_destroy(fty) => {}
                None if !s.maybe_uninit(p) => out.push(Action::value(fp, None)),
                None if s.maybe_init(p) => out.push(Action::value(fp, Some(p))),
                None => {}
            }
        }
    }

    /// Whether destroying the struct `def` at `place` runs a destructor that may take the value apart.
    fn unpacked_by_destructor(&self, def: DefId, place: &Place) -> bool {
        self.unpacked.contains(&def) && self.runs_destructor(def, place)
    }

    /// Whether destroying the partially moved struct `def` at `place` runs its destructor: it has one that is not
    /// provided by the compiler (a provided destructor only destroys the fields, so moving fields out of a value of a
    /// linear type consumes it like destructuring), and the place is not the receiver of the struct's own explicit
    /// destructor (whose body destroys only the fields).
    fn runs_destructor(&self, def: DefId, place: &Place) -> bool {
        self.tcx.typed.destructor(def).is_some_and(|d| !d.provided) && !self.own_receiver(def, place)
    }

    /// Whether destroying the intact struct `def` at `place` runs a destructor: it has one, and the place is not the
    /// receiver of the struct's own explicit destructor.
    fn has_destructor(&self, def: DefId, place: &Place) -> bool {
        self.tcx.typed.destructor(def).is_some() && !self.own_receiver(def, place)
    }

    /// Whether `place` is the receiver `self` of the explicit destructor of `def` that the body is: its body
    /// destroys only the fields.
    fn own_receiver(&self, def: DefId, place: &Place) -> bool {
        self.explicit_destructor_of == Some(def) && place.whole_local() == Some(Local(1))
    }

    /// The availability of every field of the partially moved struct `def` at path `p`, assuming the struct itself
    /// holds a value. A field without a path of its own shares the struct's state and is available.
    fn field_availability(&self, p: usize, def: DefId, s: &State) -> Vec<Availability> {
        let n = self.tcx.typed.structs.get(&def).map_or(0, |sig| sig.fields.len());
        (0..n as u32)
            .map(|i| match self.paths.child(p, &Projection::Field(i)) {
                None => Availability::Available,
                Some(c) => {
                    let mut flags = Vec::new();
                    match self.available(c, s, &mut flags) {
                        false => Availability::MovedOut,
                        true if flags.is_empty() => Availability::Available,
                        true => Availability::Flags(flags),
                    }
                }
            })
            .collect()
    }

    /// Whether path `q` may be fully initialized; if so, it is when the drop flags of all paths pushed to `flags`
    /// are set. (A value that was initialized part by part counts as unavailable unless it is definitely fully
    /// initialized: a conservative approximation.)
    fn available(&self, q: usize, s: &State, flags: &mut Vec<usize>) -> bool {
        if self.fully(q, s) {
            return true;
        }
        if !s.maybe_init(q) {
            return false;
        }
        if s.maybe_uninit(q) {
            flags.push(q);
        }
        self.paths.paths[q].children.iter().all(|c| self.available(*c, s, flags))
    }
}
