//! Rewriting of a body according to the drop plans: flagged destructions become conditional blocks, drop flags
//! are kept up to date, scope-exit groups get their lifetime check (`L`), and overwrites destroy the old value as
//! a group of its own. Shells (owners whose target has been moved out), destructor actions of partially moved
//! structs and the frame storage of locals with a header that are not destroyed as a whole (see
//! [`plan`](super::plan)) are members like any other, marked as partial members. The destruction of a growable
//! array of linear elements is preceded by its emptiness obligation (D100).

use super::dataflow::{Analysis, Effect};
use super::plan::{Action, Availability, Copies, Pending, Plan, Role, SiteKind, Step};
use crate::datastructures::ir::mir::{
    BasicBlock, BlockId, Callee, Const, FieldAvailability, Local, LocalDecl, Operand, Origin, PartialMember, Place,
    Projection, RtKind, Rvalue, Statement, StatementKind, Terminator, TerminatorKind,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::mir_build::Sites;
use crate::utils::fx_hash::FxHashMap;

/// A member of a destruction group: its place, and how it takes part if its value has been partially moved out.
type Member = (Place, Option<PartialMember>);

/// The statements that detach the old value of an overwritten place (move it into temporaries), and those that destroy
/// the temporaries.
type Detach = (Vec<Statement>, Vec<Statement>);

/// The destruction of a detached old value.
enum Destroy {
    Do(Vec<Statement>),
    /// the first ones where the drop flag is set, the others where it is not
    If(Local, Vec<Destroy>, Vec<Destroy>),
}

/// The old value of an overwritten place, detached before the store of the new value and destroyed at the end of
/// the assignment.
struct Detached {
    /// the statements destroying the detached values
    destroys: Vec<Destroy>,
    origin: Origin,
}

/// The drop site that a destruction belongs to.
struct DropSite<'p> {
    kind: &'p SiteKind,
    /// the place whose old value is destroyed, before an overwrite
    whole: Option<&'p Place>,
    origin: Origin,
}

pub(super) struct Rewriter<'r, 't, 'a> {
    pub cx: &'r Analysis<'t, 'a>,
    pub sites: &'r mut Sites,
    pub owner: DefId,
    /// the drop flag of every flagged path
    pub flag_of: &'r FxHashMap<usize, Local>,
    /// the paths that become constructed by a statement (block, statement index; the index of a terminator is the
    /// number of statements of its block), see `Analysis::complete`
    pub completions: &'r FxHashMap<(usize, usize), Vec<usize>>,
    pub locals: Vec<LocalDecl>,
    /// the rewritten blocks (original blocks keep their index; split-off blocks are appended)
    pub out: Vec<Option<BasicBlock>>,
    /// statements to insert at the start of a block (flag updates for call destinations)
    pub prefix: FxHashMap<usize, Vec<Statement>>,
    /// while the destruction of a detached old value is built: copies of the drop flags it tests, taken when it was
    /// detached (the writes of the assignment update the flags of the place before the old value is destroyed)
    pub snapshot: FxHashMap<usize, Local>,
    /// the destructions that the drop sites of the function may still write twice
    pub copies: Copies,
}

impl Rewriter<'_, '_, '_> {
    /// The drop flag of the flagged path `p` that a destruction built now tests (see [`Self::snapshot`]).
    fn flag(&self, p: &usize) -> Local {
        self.snapshot.get(p).copied().unwrap_or(self.flag_of[p])
    }

    fn new_block(&mut self) -> usize {
        self.out.push(None);
        self.out.len() - 1
    }

    /// Assignments keeping the drop flags of the affected paths (and their descendants) up to date.
    fn flag_stmts(&self, effects: &[(usize, Effect)], origin: Origin, out: &mut Vec<Statement>) {
        for (p, e) in effects {
            let value = Operand::Const(Const::Bool(*e == Effect::Init));
            for q in &self.cx.paths.paths[*p].subtree {
                if let Some(f) = self.flag_of.get(q) {
                    out.push(Statement { kind: StatementKind::Assign(Place::local(*f), Rvalue::Use(value.clone())), origin });
                }
            }
        }
    }

    /// Flag updates for the paths whose own state statement `k` of block `b` changes, including the paths it
    /// completes.
    fn flag_updates(&self, b: usize, k: usize, st: &StatementKind, origin: Origin) -> Vec<Statement> {
        let mut out = Vec::new();
        if !self.flag_of.is_empty() {
            self.flag_stmts(&self.cx.statement_effects(&self.locals, st), origin, &mut out);
            self.completion_flags(b, k, origin, &mut out);
        }
        out
    }

    /// Sets the drop flags of the paths that statement (or terminator) `k` of block `b` completes.
    fn completion_flags(&self, b: usize, k: usize, origin: Origin, out: &mut Vec<Statement>) {
        let completed = self.completions.get(&(b, k)).map_or(&[][..], Vec::as_slice);
        for f in completed.iter().filter_map(|p| self.flag_of.get(p)) {
            let set = Rvalue::Use(Operand::Const(Const::Bool(true)));
            out.push(Statement { kind: StatementKind::Assign(Place::local(*f), set), origin });
        }
    }

    fn temp(&mut self, ty: TyId, span: Span) -> Local {
        self.locals.push(LocalDecl::temporary(ty, span));
        Local(self.locals.len() as u32 - 1)
    }

    /// Whether destroying `p` needs a lifetime check: it destroys heap storage, or it is a whole local with a
    /// header (links may point into its frame storage).
    fn needs_check(&self, p: &Place) -> bool {
        let ty = self.cx.tcx.place_ty_id(&self.locals, p);
        ty.is_some_and(|t| self.cx.tcx.needs_check(t))
            || p.whole_local().is_some_and(|l| self.cx.frame_links.contains_key(&l))
    }

    /// `` `p` ``, or "a temporary value" for a place in a temporary (`TyCx::place_ref`).
    fn place_ref(&self, p: &Place) -> String {
        self.cx.tcx.place_ref(&self.locals, p)
    }

    /// What overwriting `p` destroys, for the report: "the `Node` it holds" for an owner (optional or not), "its old
    /// value" otherwise.
    fn old_value(&self, p: &Place) -> String {
        let tcx = &self.cx.tcx;
        let mut ty = tcx.place_ty_id(&self.locals, p);
        while let Some(TyKind::Optional(inner)) = ty.map(|t| tcx.kind(t)) {
            ty = Some(*inner);
        }
        match ty.map(|t| tcx.kind(t)) {
            Some(TyKind::Owner { target, .. }) => format!("the `{}` it holds", tcx.ty_str(*target)),
            _ => "its old value".to_string(),
        }
    }

    /// The member of a destruction group performing `action`.
    fn member(&self, action: &Action) -> Member {
        let partial = match &action.role {
            Role::Value => None,
            Role::Shell => Some(PartialMember::Shell),
            Role::Storage => Some(PartialMember::Storage),
            Role::ErrorDrop { .. } => unreachable!("an error-drop action is a call, not a member of a group"),
            Role::Intact => unreachable!("the linearity check removes intact markers"),
            Role::Destructor(fields) => Some(PartialMember::Destructor(
                fields
                    .iter()
                    .map(|a| match a {
                        Availability::Available => FieldAvailability::Available,
                        Availability::MovedOut => FieldAvailability::MovedOut,
                        Availability::Flags(paths) => {
                            FieldAvailability::Flags(paths.iter().map(|p| self.flag(p)).collect())
                        }
                    })
                    .collect(),
            )),
        };
        (action.place.clone(), partial)
    }

    /// The emptiness obligations (D100) of the growable arrays of linear elements that `actions` destroy.
    fn empty_obligations<'p>(actions: impl IntoIterator<Item = &'p Action>, origin: Origin) -> Vec<Statement> {
        let arrays = actions.into_iter().filter(|a| a.must_be_empty);
        arrays.map(|a| Statement { kind: StatementKind::EmptyObligation(a.place.clone()), origin }).collect()
    }

    /// How a lifetime check names the `places` that a scope destroys. The values that the compiler keeps itself (the
    /// error that a `!!` handles) are left out next to those of the program: nothing in the source shows them.
    fn destroyed_names(&self, places: &[Place]) -> Vec<String> {
        let written = |p: &&Place| p.global.is_some() || self.locals[p.local.0 as usize].shown_name().is_some();
        let names: Vec<String> = places.iter().filter(written).map(|p| self.place_ref(p)).collect();
        if names.is_empty() { places.iter().map(|p| self.place_ref(p)).collect() } else { names }
    }

    /// An elaborated destruction group of `members`, with a lifetime check if needed (`overwrite`: the place whose
    /// old value the group destroys). A destructor member destroys no storage and needs no check of its own.
    fn group_stmt(&mut self, members: Vec<Member>, origin: Origin, overwrite: Option<&Place>) -> Statement {
        let mut places = Vec::new();
        let mut partial = Vec::new();
        let mut needs_check = false;
        for (i, (place, p)) in members.into_iter().enumerate() {
            needs_check |= !matches!(p, Some(PartialMember::Destructor(_))) && self.needs_check(&place);
            places.push(place);
            partial.extend(p.map(|p| (i, p)));
        }
        let check = if needs_check {
            let (desc, site) = match overwrite {
                Some(p) => {
                    let old = self.old_value(p);
                    (format!("lifetime check: overwriting {} destroys {old}", self.place_ref(p)), origin)
                }
                None => {
                    let names = self.destroyed_names(&places);
                    // the destruction happens at the end of the scope: at its closing brace
                    let at = Origin { span: origin.span.last_byte(), ..origin };
                    (format!("lifetime check: destroying {} at the end of the scope", names.join(", ")), at)
                }
            };
            let id = self.sites.add(self.owner, RtKind::LifetimeCheck, site, desc);
            for l in places.iter().filter_map(Place::whole_local) {
                let decl = &self.locals[l.0 as usize];
                if let Some(name) = decl.written_name() {
                    self.sites.add_related(id, decl.span, format!("`{name}` is declared here"));
                }
            }
            Some(id)
        } else {
            None
        };
        Statement { kind: StatementKind::DestroyGroup { places, partial, check }, origin }
    }

    /// Statements destroying the old value of the members `actions` (moved into temporaries first; a shell's owner
    /// is moved into a temporary that is destroyed as a shell). A destructor member stays in place: it only runs
    /// the destructor on the old value, which is not changed until the members after it are destroyed.
    fn overwrite_stmts(&mut self, actions: Vec<Member>, whole: &Place, origin: Origin) -> Vec<Statement> {
        let (mut out, destroy) = self.overwrite_parts(actions, whole, origin);
        out.extend(destroy);
        out
    }

    /// [`Self::overwrite_stmts`] in two parts: the statements that detach the old values (move them into
    /// temporaries), and those that destroy the temporaries.
    fn overwrite_parts(&mut self, actions: Vec<Member>, whole: &Place, origin: Origin) -> Detach {
        let mut out = Vec::new();
        let mut members = Vec::new();
        let mut temps = Vec::new();
        for (p, partial) in actions {
            if matches!(partial, Some(PartialMember::Destructor(_))) {
                members.push((p, partial));
                continue;
            }
            let Some(ty) = self.cx.tcx.place_ty_id(&self.locals, &p) else { continue };
            let t = self.temp(ty, origin.span);
            out.push(Statement { kind: StatementKind::StorageLive(t), origin });
            out.push(Statement {
                kind: StatementKind::Assign(Place::local(t), Rvalue::Use(Operand::Move(p.clone()))),
                origin,
            });
            members.push((Place::local(t), partial));
            temps.push(t);
        }
        if members.is_empty() {
            return (out, Vec::new());
        }
        let mut destroy = vec![self.group_stmt(members, origin, Some(whole))];
        destroy.extend(temps.into_iter().map(|t| Statement { kind: StatementKind::StorageDead(t), origin }));
        (out, destroy)
    }

    /// The overwrite of `actions` in two parts (see [`Self::overwrite_parts`]).
    fn detach_and_destroy(&mut self, actions: &[&Action], whole: &Place, origin: Origin) -> Detach {
        let members = actions.iter().map(|a| self.member(a)).collect();
        self.overwrite_parts(members, whole, origin)
    }

    /// The emptiness obligations of the old values that `actions` destroy, each under the drop flags of its action.
    /// They come before the values are moved out: what is known about the length of an array is known about its place,
    /// which holds the new value when the old one is destroyed.
    fn oblige_empty(
        &mut self,
        mut cur: usize,
        stmts: &mut Vec<Statement>,
        actions: &Pending,
        origin: Origin,
    ) -> usize {
        for step in actions.steps() {
            match step {
                Step::Group(group) => stmts.extend(Self::empty_obligations(group, origin)),
                Step::ErrorDrop(_) => unreachable!("an overwrite destroys values or shells"),
                Step::If(p, action) => {
                    let obligation = Self::empty_obligations([action], origin);
                    cur = self.guarded(cur, stmts, self.flag(&p), obligation, origin);
                }
                Step::Either(p, complete, parts) => {
                    let (then, else_, cont) = self.fork(cur, stmts, self.flag(&p), origin);
                    for (block, actions) in [(then, complete), (else_, parts)] {
                        let mut stmts = Vec::new();
                        let end = self.oblige_empty(block, &mut stmts, &actions, origin);
                        self.join(end, stmts, cont, origin);
                    }
                    cur = cont;
                }
            }
        }
        cur
    }

    /// Detaches the old value of the overwritten place `whole` (drop plan `plan`) in block `cur`: appends the
    /// statements moving it into temporaries to `stmts` and returns the block where they continue, with the
    /// destructions of the temporaries at the end of the assignment. They test copies of the drop flags taken here: the
    /// writes of the assignment update the flags of the place before its old value is destroyed. A plan that runs the
    /// destructor of a partially moved value (`Role::Destructor`) moves the whole place into one temporary, so that the
    /// destructor and the destruction of the remaining fields run on it.
    fn detach(
        &mut self,
        cur: usize,
        stmts: &mut Vec<Statement>,
        plan: &Plan,
        whole: &Place,
        origin: Origin,
    ) -> (usize, Vec<Destroy>) {
        let mut tested: Vec<usize> = plan.actions.iter().flat_map(Action::flags).collect();
        tested.sort_unstable();
        tested.dedup();
        let bool_ty = self.cx.tcx.typed.common.bool;
        for p in tested {
            let copy = self.temp(bool_ty, origin.span);
            let read = Rvalue::Use(Operand::Copy(Place::local(self.flag_of[&p])));
            stmts.push(Statement { kind: StatementKind::Assign(Place::local(copy), read), origin });
            self.snapshot.insert(p, copy);
        }
        let obliged = Pending::all(plan.actions.iter().filter(|a| a.must_be_empty), &self.copies);
        let cur = self.oblige_empty(cur, stmts, &obliged, origin);
        let detached = if plan.actions.iter().any(|a| matches!(a.role, Role::Destructor(_))) {
            let (detach, destroys) = self.detach_whole(&plan.actions, whole, origin);
            stmts.extend(detach);
            (cur, destroys)
        } else {
            self.detach_parts(cur, stmts, &Pending::all(&plan.actions, &self.copies), whole, origin)
        };
        self.snapshot.clear();
        detached
    }

    /// Detaches the values that `actions` destroy, each into temporaries of its own.
    fn detach_parts(
        &mut self,
        mut cur: usize,
        stmts: &mut Vec<Statement>,
        actions: &Pending,
        whole: &Place,
        origin: Origin,
    ) -> (usize, Vec<Destroy>) {
        let mut destroys = Vec::new();
        for step in actions.steps() {
            match step {
                Step::Group(group) => {
                    let (detach, after) = self.detach_and_destroy(&group, whole, origin);
                    stmts.extend(detach);
                    destroys.push(Destroy::Do(after));
                }
                Step::ErrorDrop(_) => unreachable!("an overwrite destroys values or shells"),
                Step::If(p, action) => {
                    let flag = self.flag(&p);
                    let (detach, after) = self.detach_and_destroy(&[action], whole, origin);
                    cur = self.guarded(cur, stmts, flag, detach, origin);
                    destroys.push(Destroy::If(flag, vec![Destroy::Do(after)], Vec::new()));
                }
                Step::Either(p, complete, parts) => {
                    let flag = self.flag(&p);
                    let (then, else_, cont) = self.fork(cur, stmts, flag, origin);
                    let [complete, parts] = [(then, complete), (else_, parts)].map(|(block, actions)| {
                        let mut stmts = Vec::new();
                        let (end, destroys) = self.detach_parts(block, &mut stmts, &actions, whole, origin);
                        self.join(end, stmts, cont, origin);
                        destroys
                    });
                    cur = cont;
                    destroys.push(Destroy::If(flag, complete, parts));
                }
            }
        }
        (cur, destroys)
    }

    /// Moves the whole place `whole` into a temporary and returns these statements with the destructions of the
    /// temporary that `actions` (their places inside `whole`) describe. The move copies the place as it is, also when
    /// parts of it hold no value: the copies of the drop flags decide what is destroyed.
    fn detach_whole(&mut self, actions: &[Action], whole: &Place, origin: Origin) -> (Vec<Statement>, Vec<Destroy>) {
        let ty = self.cx.tcx.place_ty_id(&self.locals, whole).expect("an overwritten place has a type");
        let t = self.temp(ty, origin.span);
        let moved = StatementKind::Assign(Place::local(t), Rvalue::Use(Operand::Move(whole.clone())));
        let detach = vec![
            Statement { kind: StatementKind::StorageLive(t), origin },
            Statement { kind: moved, origin },
        ];
        // the places of the actions, inside the temporary
        let inside = |p: &Place| Place::local(t).project_all(&p.projection[whole.projection.len()..]);
        let rebased: Vec<Action> = actions.iter().map(|a| Action { place: inside(&a.place), ..a.clone() }).collect();
        let mut destroys = self.destroy_inside(&Pending::all(&rebased, &self.copies), whole, origin);
        destroys.push(Destroy::Do(vec![Statement { kind: StatementKind::StorageDead(t), origin }]));
        (detach, destroys)
    }

    /// The destructions that `actions` describe on a detached value of the place `whole`.
    fn destroy_inside(&mut self, actions: &Pending, whole: &Place, origin: Origin) -> Vec<Destroy> {
        let mut out = Vec::new();
        for step in actions.steps() {
            out.push(match step {
                Step::Group(group) => Destroy::Do(vec![self.destroy_group(&group, whole, origin)]),
                Step::ErrorDrop(_) => unreachable!("an overwrite destroys values or shells"),
                Step::If(p, action) => {
                    let body = vec![self.destroy_group(&[action], whole, origin)];
                    Destroy::If(self.flag(&p), vec![Destroy::Do(body)], Vec::new())
                }
                Step::Either(p, complete, parts) => {
                    let [complete, parts] = [complete, parts].map(|a| self.destroy_inside(&a, whole, origin));
                    Destroy::If(self.flag(&p), complete, parts)
                }
            });
        }
        out
    }

    /// The statement destroying `actions` as one group, for the overwrite of `whole`.
    fn destroy_group(&mut self, actions: &[&Action], whole: &Place, origin: Origin) -> Statement {
        let members = actions.iter().map(|a| self.member(a)).collect();
        self.group_stmt(members, origin, Some(whole))
    }

    /// Appends the `destroys` of a detached old value to `stmts` (in block `cur`); returns the block where the
    /// statements continue.
    fn destroy_detached(
        &mut self,
        mut cur: usize,
        stmts: &mut Vec<Statement>,
        destroys: Vec<Destroy>,
        origin: Origin,
    ) -> usize {
        for destroy in destroys {
            match destroy {
                Destroy::Do(body) => stmts.extend(body),
                Destroy::If(flag, set, unset) => {
                    let cont = self.new_block();
                    let other = if unset.is_empty() { cont } else { self.new_block() };
                    let test = Operand::Copy(Place::local(flag));
                    let then = self.branch(cur, std::mem::take(stmts), test, other, origin);
                    for (block, destroys) in [(then, set), (other, unset)].into_iter().filter(|(b, _)| *b != cont) {
                        let mut stmts = Vec::new();
                        let end = self.destroy_detached(block, &mut stmts, destroys, origin);
                        self.join(end, stmts, cont, origin);
                    }
                    cur = cont;
                }
            }
        }
        cur
    }

    /// Whether destroying the values of `actions` can be observed (a written destructor runs, a future is joined:
    /// `TyCx::destruction_observable`); a place of unknown type counts as observable.
    fn observable(&self, actions: &[Action]) -> bool {
        let tcx = &self.cx.tcx;
        actions.iter().any(|a| tcx.place_ty_id(&self.locals, &a.place).is_none_or(|t| tcx.destruction_observable(t)))
    }

    /// Whether a value of `actions` may own storage that links can lead into (`TyCx::owns_storage`); a place of
    /// unknown type counts as an owner.
    fn owns_storage(&self, actions: &[Action]) -> bool {
        let tcx = &self.cx.tcx;
        actions.iter().any(|a| tcx.place_ty_id(&self.locals, &a.place).is_none_or(|t| tcx.owns_storage(t)))
    }

    /// The statements destroying `members` at a drop site of kind `kind`.
    fn emit(&mut self, members: Vec<Member>, kind: &SiteKind, whole: Option<&Place>, origin: Origin) -> Vec<Statement> {
        match kind {
            SiteKind::Group => vec![self.group_stmt(members, origin, None)],
            SiteKind::Overwrite => {
                let whole = whole.cloned().unwrap_or_else(|| members[0].0.clone());
                self.overwrite_stmts(members, &whole, origin)
            }
        }
    }

    /// The statements performing `actions` together at the drop site: their emptiness obligations, then their
    /// destruction.
    fn destroy(&mut self, actions: &[&Action], site: &DropSite) -> Vec<Statement> {
        let mut out = Self::empty_obligations(actions.iter().copied(), site.origin);
        let members = actions.iter().map(|a| self.member(a)).collect();
        out.extend(self.emit(members, site.kind, site.whole, site.origin));
        out
    }

    /// Ends block `at` with the statements `stmts` and a branch on `cond`: to a new block, which is returned, or to
    /// `else_`.
    fn branch(&mut self, at: usize, stmts: Vec<Statement>, cond: Operand, else_: usize, origin: Origin) -> usize {
        let then = self.new_block();
        let kind = TerminatorKind::If { cond, then: BlockId(then as u32), else_: BlockId(else_ as u32) };
        self.out[at] = Some(BasicBlock { statements: stmts, terminator: Terminator { kind, origin } });
        then
    }

    /// Gives up the value of the error-drop action `action` (see [`Role::ErrorDrop`]) by calling the error-path
    /// destructor `dtor` on it, at the end of block `cur` after `stmts`: under its drop flag, and for an optional
    /// (`payload`) only if it holds a payload. Returns the block in which the rewriting continues (`stmts` is empty
    /// then).
    fn error_drop(
        &mut self,
        cur: usize,
        stmts: &mut Vec<Statement>,
        action: &Action,
        origin: Origin,
    ) -> usize {
        let Role::ErrorDrop { dtor, payload } = action.role else { unreachable!("not an error-drop action") };
        let cont = self.new_block();
        let mut at = cur;
        if let Some(f) = action.flag {
            let flag = Operand::Copy(Place::local(self.flag_of[&f]));
            at = self.branch(at, std::mem::take(stmts), flag, cont, origin);
        }
        let mut arg = action.place.clone();
        if payload {
            let some = self.temp(self.cx.tcx.typed.common.bool, origin.span);
            stmts.push(Statement { kind: StatementKind::StorageLive(some), origin });
            let test = Rvalue::IsSome(arg.clone());
            stmts.push(Statement { kind: StatementKind::Assign(Place::local(some), test), origin });
            at = self.branch(at, std::mem::take(stmts), Operand::Copy(Place::local(some)), cont, origin);
            arg = arg.project(Projection::Payload);
        }
        let args = vec![Operand::Move(arg)];
        stmts.extend(self.move_checks(&args, origin));
        let result = self.temp(self.cx.tcx.typed.common.unit, origin.span);
        stmts.push(Statement { kind: StatementKind::StorageLive(result), origin });
        let after = self.new_block();
        let call = TerminatorKind::Call {
            callee: Callee::Fn(dtor),
            args,
            destination: Place::local(result),
            target: BlockId(after as u32),
            lent: Vec::new(),
        };
        self.out[at] = Some(BasicBlock { statements: std::mem::take(stmts), terminator: Terminator { kind: call, origin } });
        let dead = Statement { kind: StatementKind::StorageDead(result), origin };
        let goto = Terminator { kind: TerminatorKind::Goto(BlockId(cont as u32)), origin };
        self.out[after] = Some(BasicBlock { statements: vec![dead], terminator: goto });
        cont
    }

    /// Ends block `cur` with `stmts` and a branch on the drop flag `flag`. Returns the block for where it is set, the
    /// one for where it is not, and the block where both continue ([`Self::join`]).
    fn fork(&mut self, cur: usize, stmts: &mut Vec<Statement>, flag: Local, origin: Origin) -> (usize, usize, usize) {
        let (cont, else_) = (self.new_block(), self.new_block());
        let then = self.branch(cur, std::mem::take(stmts), Operand::Copy(Place::local(flag)), else_, origin);
        (then, else_, cont)
    }

    /// Ends block `cur` with `statements` and continues in block `cont`.
    fn join(&mut self, cur: usize, statements: Vec<Statement>, cont: usize, origin: Origin) {
        let kind = TerminatorKind::Goto(BlockId(cont as u32));
        self.out[cur] = Some(BasicBlock { statements, terminator: Terminator { kind, origin } });
    }

    /// Ends block `cur` with `stmts` and a branch on the drop flag `flag` to a block running `body`; returns the block
    /// where both continue.
    fn guarded(
        &mut self,
        cur: usize,
        stmts: &mut Vec<Statement>,
        flag: Local,
        body: Vec<Statement>,
        origin: Origin,
    ) -> usize {
        let cont = self.new_block();
        let then = self.branch(cur, std::mem::take(stmts), Operand::Copy(Place::local(flag)), cont, origin);
        self.join(then, body, cont, origin);
        cont
    }

    /// Performs `actions` at the end of block `cur` after `stmts`; returns the block in which the rewriting continues.
    fn perform(
        &mut self,
        mut cur: usize,
        stmts: &mut Vec<Statement>,
        actions: &Pending,
        site: &DropSite,
    ) -> usize {
        for step in actions.steps() {
            match step {
                Step::Group(group) => stmts.extend(self.destroy(&group, site)),
                Step::ErrorDrop(action) => cur = self.error_drop(cur, stmts, action, site.origin),
                Step::If(p, action) => {
                    let body = self.destroy(&[action], site);
                    cur = self.guarded(cur, stmts, self.flag_of[&p], body, site.origin);
                }
                Step::Either(p, whole, parts) => {
                    let (then, else_, cont) = self.fork(cur, stmts, self.flag_of[&p], site.origin);
                    for (block, actions) in [(then, whole), (else_, parts)] {
                        let mut stmts = Vec::new();
                        let end = self.perform(block, &mut stmts, &actions, site);
                        self.join(end, stmts, cont, site.origin);
                    }
                    cur = cont;
                }
            }
        }
        cur
    }

    /// Rewrites block `b`. A flagged destruction splits the block: `if flag { destroy } ` continues in a new block.
    ///
    /// An assignment (single or joint) ends with a [`StatementKind::OverwriteEnd`] that names the places whose old
    /// values its `Drop`s released ([`overwrite_ends`]). An old value whose destruction can be observed (book:
    /// `ownership/lifecycle.md`, "Overwriting") is not destroyed at its `Drop` but detached there: `t = move p`
    /// ([`Self::detach`]). The checks and writes of the assignment and the runtime operations of the writes (the
    /// parents of the new values, their links) follow as lowered, and at the `OverwriteEnd` the detached values are
    /// destroyed, in the order of the places. So no destructor runs between the first and the last write, and the
    /// checks it meets (`O`, `L`) read the bookkeeping of the new values. Once an old value of the assignment is
    /// detached, so are the later ones that own storage: the detached value may link into it (`d, c = .., ..` where the
    /// old `d` links into the object of `c`), so it must be destroyed first, as the order of the places says. A later
    /// old value that owns nothing gives up its links at its `Drop`: nothing can link into it, but it may link into a
    /// detached value. A `Drop` that does not belong to an
    /// assignment destroys in place; one whose old value is observable and is written again later in the block is an
    /// internal error (asserted below).
    pub fn block(&mut self, b: usize, bb: BasicBlock, plans: &FxHashMap<(usize, usize), Plan>) {
        let mut cur = b;
        let mut stmts: Vec<Statement> = Vec::new();
        let n = bb.statements.len();
        let ends = overwrite_ends(&bb.statements);
        // the old values detached by the `Drop`s of the assignment that has not ended yet
        let mut pending: Vec<Detached> = Vec::new();
        let statements = bb.statements;
        for k in 0..statements.len() {
            let st = statements[k].clone();
            let origin = st.origin;
            if let StatementKind::OverwriteEnd(_) = &st.kind {
                for d in std::mem::take(&mut pending) {
                    cur = self.destroy_detached(cur, &mut stmts, d.destroys, d.origin);
                }
                continue;
            }
            if !matches!(st.kind, StatementKind::DestroyGroup { check: None, .. } | StatementKind::Drop(_)) {
                if let StatementKind::Assign(_, rv) = &st.kind {
                    let checks = self.move_checks(rv.operands(), origin);
                    stmts.extend(checks);
                }
                let upd = self.flag_updates(b, k, &st.kind, origin);
                stmts.push(st);
                stmts.extend(upd);
                continue;
            }
            let whole = match &st.kind {
                StatementKind::Drop(p) => Some(p.clone()),
                _ => None,
            };
            let observable = plans.get(&(b, k)).is_some_and(|plan| self.observable(&plan.actions));
            let after_detached =
                !pending.is_empty() && plans.get(&(b, k)).is_some_and(|plan| self.owns_storage(&plan.actions));
            let detached = (observable || after_detached) && ends.contains_key(&k);
            if let (Some(p), Some(plan), true) = (&whole, plans.get(&(b, k)), detached) {
                let (next, destroys) = self.detach(cur, &mut stmts, plan, p, origin);
                cur = next;
                pending.push(Detached { destroys, origin });
                stmts.extend(self.flag_updates(b, k, &st.kind, origin));
                continue;
            }
            if let Some(plan) = plans.get(&(b, k)) {
                // an observable old value destroyed in place and then written again would let its destructor see the
                // place half destroyed: such a `Drop` must belong to an assignment that ends in this block
                assert!(
                    !(observable
                        && whole.as_ref().is_some_and(|p| statements[k + 1..].iter().any(|s| writes_into(s, p)))),
                    "the old value of an assignment is released without the end of the assignment"
                );
                let site = DropSite { kind: &plan.kind, whole: whole.as_ref(), origin };
                cur = self.perform(cur, &mut stmts, &Pending::all(&plan.actions, &self.copies), &site);
            }
            stmts.extend(self.flag_updates(b, k, &st.kind, origin));
        }
        assert!(pending.is_empty(), "a detached old value is destroyed at the end of its assignment, in the same block");
        // calls: moved arguments before, the destination (and the paths it completes) at the start of the target
        if let TerminatorKind::Call { args, destination, target, callee, .. } = &bb.terminator.kind {
            let checks = self.move_checks(args, bb.terminator.origin);
            stmts.extend(checks);
            let effects = self.cx.call_effects(&self.locals, callee, args);
            self.flag_stmts(&effects, bb.terminator.origin, &mut stmts);
            if let Some(i) = self.cx.exact(&self.locals, destination) {
                let mut v = Vec::new();
                self.flag_stmts(&[(i, Effect::Init)], bb.terminator.origin, &mut v);
                self.completion_flags(b, n, bb.terminator.origin, &mut v);
                if !v.is_empty() {
                    self.prefix.entry(target.0 as usize).or_default().extend(v);
                }
            }
        }
        if let TerminatorKind::Return = bb.terminator.kind {
            stmts.extend(self.receiver_storage_check(bb.terminator.origin));
        }
        self.out[cur] = Some(BasicBlock { statements: stmts, terminator: bb.terminator });
    }

    /// At a return of an `@implicit` destructor whose receiver links may point into: the check of the receiver's
    /// frame storage. The destructor runs on a copy of the destroyed value, whose storage ends with the destructor
    /// although nothing destroys the copy there (the destruction protocol destroys what is left of the value after
    /// the destructor returns), so a link into it that is still stored somewhere would dangle.
    fn receiver_storage_check(&mut self, origin: Origin) -> Option<Statement> {
        let receiver = Local(1);
        let destructor = self.cx.tcx.destructor_owners().implicit_destructor_owner(self.owner).is_some();
        let linked = destructor && self.cx.frame_links.contains_key(&receiver);
        linked.then(|| self.group_stmt(vec![(Place::local(receiver), Some(PartialMember::Storage))], origin, None))
    }
}

/// For every `Drop` of `statements` that releases the old value of an assignment, the index of the assignment's
/// [`StatementKind::OverwriteEnd`]: the places it names are paired, from the last to the first, with the closest
/// `Drop` of the same place before the one paired next (a place written twice, `a[i], a[i] = x, y`, is released
/// twice).
fn overwrite_ends(statements: &[Statement]) -> FxHashMap<usize, usize> {
    let mut ends = FxHashMap::default();
    for (k, st) in statements.iter().enumerate() {
        let StatementKind::OverwriteEnd(places) = &st.kind else { continue };
        let mut before = k;
        for p in places.iter().rev() {
            let released = |s: &Statement| matches!(&s.kind, StatementKind::Drop(d) if d == p);
            let j = statements[..before]
                .iter()
                .rposition(released)
                .expect("the old value of an assignment is released before its end, in the same block");
            assert!(ends.insert(j, k).is_none(), "a release belongs to one assignment");
            before = j;
        }
    }
    ends
}

/// Whether `st` writes into `p`, a place containing it, or a place inside it.
fn writes_into(st: &Statement, p: &Place) -> bool {
    let StatementKind::Assign(dest, _) = &st.kind else { return false };
    let n = dest.projection.len().min(p.projection.len());
    dest.local == p.local && dest.global == p.global && dest.projection[..n] == p.projection[..n]
}
