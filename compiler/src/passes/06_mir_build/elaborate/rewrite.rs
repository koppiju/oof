//! Rewriting of a body according to the drop plans: flagged destructions become conditional blocks, drop flags
//! are kept up to date, scope-exit groups get their lifetime check (`L`), and overwrites destroy the old value as
//! a group of its own. Shells (owners whose target has been moved out), destructor actions of partially moved
//! structs and the frame storage of locals with a header that are not destroyed as a whole (see
//! [`plan`](super::plan)) are members like any other, marked as partial members. The destruction of a growable
//! array of linear elements is preceded by its emptiness obligation (D100).

use super::dataflow::{Analysis, Effect};
use super::plan::{Action, Availability, Plan, Role, SiteKind};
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

/// Statements destroying detached old values, each with the drop flag it is conditional on.
type Destroys = Vec<(Option<Local>, Vec<Statement>)>;

/// The old value of an overwritten place, detached before the store of the new value and destroyed after it.
struct Detached {
    /// the statements destroying the detached values
    destroys: Destroys,
    /// the flag updates of the overwrite (its `Drop` marker)
    marker_updates: Vec<Statement>,
    /// the flag updates of the store, once it has been emitted
    stored: Option<Vec<Statement>>,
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
}

impl Rewriter<'_, '_, '_> {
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
        self.locals.push(LocalDecl { ty, mutable: true, sync: false, name: None, span, cond: None });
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
                            FieldAvailability::Flags(paths.iter().map(|p| self.flag_of[p]).collect())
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
                    let names: Vec<String> = places.iter().map(|p| self.place_ref(p)).collect();
                    // the destruction happens at the end of the scope: at its closing brace
                    let at = Origin { span: origin.span.last_byte(), ..origin };
                    (format!("lifetime check: destroying {} at the end of the scope", names.join(", ")), at)
                }
            };
            let id = self.sites.add(self.owner, RtKind::LifetimeCheck, site, desc);
            for l in places.iter().filter_map(Place::whole_local) {
                let decl = &self.locals[l.0 as usize];
                if let Some(name) = &decl.name {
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
        let then = self.new_block();
        let cont = self.new_block();
        let cond = Operand::Copy(Place::local(flag));
        let branch = TerminatorKind::If { cond, then: BlockId(then as u32), else_: BlockId(cont as u32) };
        let terminator = Terminator { kind: branch, origin };
        self.out[cur] = Some(BasicBlock { statements: std::mem::take(stmts), terminator });
        self.out[then] = Some(BasicBlock {
            statements: body,
            terminator: Terminator { kind: TerminatorKind::Goto(BlockId(cont as u32)), origin },
        });
        cont
    }

    /// The emptiness obligations of the old values of `actions`, each under its drop flag. They come before the values
    /// are moved out: what is known about the length of an array is known about its place, which holds the new value
    /// when the old one is destroyed.
    fn oblige_empty(
        &mut self,
        mut cur: usize,
        stmts: &mut Vec<Statement>,
        actions: &[Action],
        origin: Origin,
    ) -> usize {
        for a in actions.iter().filter(|a| a.must_be_empty) {
            let obligation = Self::empty_obligations([a], origin);
            match &a.flag {
                Some(f) => {
                    let flag = self.flag_of[f];
                    cur = self.guarded(cur, stmts, flag, obligation, origin);
                }
                None => stmts.extend(obligation),
            }
        }
        cur
    }

    /// Detaches the old value of the overwritten place `whole` (drop plan `plan`) in block `cur`: appends the
    /// statements moving it into temporaries to `stmts` and returns the block where they continue, with the
    /// statements that destroy the temporaries once the new value is stored (each with the drop flag it is
    /// conditional on). A plan that runs the destructor of a partially moved value (`Role::Destructor`) moves the
    /// whole place into one temporary, so that the destructor and the destruction of the remaining fields run on it.
    fn detach(
        &mut self,
        mut cur: usize,
        stmts: &mut Vec<Statement>,
        plan: &Plan,
        whole: &Place,
        origin: Origin,
    ) -> (usize, Destroys) {
        cur = self.oblige_empty(cur, stmts, &plan.actions, origin);
        let mut destroys = Vec::new();
        if plan.actions.iter().any(|a| matches!(a.role, Role::Destructor(_))) {
            assert!(
                plan.actions.iter().all(|a| matches!(a.role, Role::Value | Role::Shell | Role::Destructor(_))),
                "the destructor of a partially moved value runs on the remaining fields only"
            );
            let (detach, destroys) = self.detach_whole(&plan.actions, whole, origin);
            stmts.extend(detach);
            return (cur, destroys);
        }
        let mut run: Vec<&Action> = Vec::new();
        for action in &plan.actions {
            assert!(matches!(action.role, Role::Value | Role::Shell), "an overwrite destroys values or shells");
            let Some(f) = &action.flag else {
                run.push(action);
                continue;
            };
            if !run.is_empty() {
                let (detach, after) = self.detach_and_destroy(&std::mem::take(&mut run), whole, origin);
                stmts.extend(detach);
                destroys.push((None, after));
            }
            let flag = self.flag_of[f];
            let (detach, after) = self.detach_and_destroy(&[action], whole, origin);
            cur = self.guarded(cur, stmts, flag, detach, origin);
            destroys.push((Some(flag), after));
        }
        if !run.is_empty() {
            let (detach, after) = self.detach_and_destroy(&run, whole, origin);
            stmts.extend(detach);
            destroys.push((None, after));
        }
        (cur, destroys)
    }

    /// Moves the whole place `whole` into a temporary and returns these statements with the destructions of the
    /// temporary that `actions` (their places inside `whole`) describe. The move copies the place as it is, also when
    /// parts of it hold no value: the drop flags, which keep the state of `whole` until the flag updates of the store,
    /// decide what is destroyed. As in place, runs of unconditional actions form one group and conditional ones are
    /// destroyed alone.
    fn detach_whole(&mut self, actions: &[Action], whole: &Place, origin: Origin) -> (Vec<Statement>, Destroys) {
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
        let mut destroys = Vec::new();
        let mut run: Vec<&Action> = Vec::new();
        for action in &rebased {
            let Some(f) = &action.flag else {
                run.push(action);
                continue;
            };
            if !run.is_empty() {
                destroys.push((None, self.destroy_group(&std::mem::take(&mut run), whole, origin)));
            }
            destroys.push((Some(self.flag_of[f]), self.destroy_group(&[action], whole, origin)));
        }
        if !run.is_empty() {
            destroys.push((None, self.destroy_group(&run, whole, origin)));
        }
        destroys.push((None, vec![Statement { kind: StatementKind::StorageDead(t), origin }]));
        (detach, destroys)
    }

    /// The statements destroying `actions` as one group, for the overwrite of `whole`.
    fn destroy_group(&mut self, actions: &[&Action], whole: &Place, origin: Origin) -> Vec<Statement> {
        let members = actions.iter().map(|a| self.member(a)).collect();
        vec![self.group_stmt(members, origin, Some(whole))]
    }

    /// Appends the destruction of the detached old values `d` to `stmts` (in block `cur`), then the flag updates of
    /// the overwrite and of the store; returns the block where the statements continue.
    fn destroy_detached(&mut self, mut cur: usize, stmts: &mut Vec<Statement>, d: Detached) -> usize {
        for (flag, body) in d.destroys {
            match flag {
                Some(flag) => cur = self.guarded(cur, stmts, flag, body, d.origin),
                None => stmts.extend(body),
            }
        }
        stmts.extend(d.marker_updates);
        stmts.extend(d.stored.unwrap_or_default());
        cur
    }

    /// Whether destroying the values of `actions` can be observed (a written destructor runs, a future is joined:
    /// `TyCx::destruction_observable`); a place of unknown type counts as observable.
    fn observable(&self, actions: &[Action]) -> bool {
        let tcx = &self.cx.tcx;
        actions.iter().any(|a| tcx.place_ty_id(&self.locals, &a.place).is_none_or(|t| tcx.destruction_observable(t)))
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

    /// The statements performing `actions` together at a drop site: their emptiness obligations, then their
    /// destruction.
    fn destroy(
        &mut self,
        actions: &[&Action],
        kind: &SiteKind,
        whole: Option<&Place>,
        origin: Origin,
    ) -> Vec<Statement> {
        let mut out = Self::empty_obligations(actions.iter().copied(), origin);
        let members = actions.iter().map(|a| self.member(a)).collect();
        out.extend(self.emit(members, kind, whole, origin));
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
        (dtor, payload): (DefId, bool),
        origin: Origin,
    ) -> usize {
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

    /// Rewrites block `b`. A flagged destruction splits the block: `if flag { destroy } ` continues in a new block.
    ///
    /// An overwrite `p = v` whose old value has an observable destruction (book: `ownership/lifecycle.md`,
    /// "Overwriting") becomes, in this order:
    /// 1. `t = move p`: the old value is detached into a temporary ([`Self::detach`]),
    /// 2. the checks of the store and `p = v`,
    /// 3. the runtime operations that follow the store (they belong to it: the parent of the new value, its links),
    /// 4. the destruction of `t`, then the drop flag updates of the overwrite and of the store.
    ///
    /// Step 4 must come after step 3: a destructor may follow links to `p` and move owners there, and the checks it
    /// meets (`O`, `L`) read the bookkeeping of the new value. The flag updates wait for step 4, whose flagged parts
    /// still test the flags of the old value. Destroying an observable old value before the store is an internal
    /// error (asserted below).
    pub fn block(&mut self, b: usize, bb: BasicBlock, plans: &FxHashMap<(usize, usize), Plan>) {
        let mut cur = b;
        let mut stmts: Vec<Statement> = Vec::new();
        let n = bb.statements.len();
        // the place each statement stores into, for the statements that store (runtime operations, storage markers
        // and static obligations in between are skipped: the store is the next statement that does something else)
        let mut stored: Vec<Option<Place>> = vec![None; bb.statements.len()];
        let mut next: Option<Place> = None;
        for (k, st) in bb.statements.iter().enumerate().rev() {
            match &st.kind {
                StatementKind::Assign(dest, _) => next = Some(dest.clone()),
                StatementKind::Rt(_)
                | StatementKind::StorageLive(_)
                | StatementKind::StorageDead(_)
                | StatementKind::CondObligation(_)
                | StatementKind::EmptyObligation(_)
                | StatementKind::Nop => {}
                _ => next = None,
            }
            stored[k] = next.clone();
        }
        // the destruction of an old value detached before the statement that stores the new one
        let mut pending: Option<Detached> = None;
        for (k, st) in bb.statements.into_iter().enumerate() {
            let origin = st.origin;
            // the runtime operations right after the store belong to it (the new value's parent, its links):
            // the old value is destroyed after them
            if !matches!(st.kind, StatementKind::Rt(_))
                && let Some(d) = pending.take_if(|d| d.stored.is_some())
            {
                cur = self.destroy_detached(cur, &mut stmts, d);
            }
            if !matches!(st.kind, StatementKind::DestroyGroup { check: None, .. } | StatementKind::Drop(_)) {
                if let StatementKind::Assign(_, rv) = &st.kind {
                    let checks = self.move_checks(rv.operands(), origin);
                    stmts.extend(checks);
                }
                let upd = self.flag_updates(b, k, &st.kind, origin);
                let stores = matches!(st.kind, StatementKind::Assign(..));
                stmts.push(st);
                match pending.as_mut().filter(|d| stores && d.stored.is_none()) {
                    // the store's flag updates wait for the destruction, which still tests the old flags
                    Some(d) => d.stored = Some(upd),
                    None => stmts.extend(upd),
                }
                continue;
            }
            let whole = match &st.kind {
                StatementKind::Drop(p) => Some(p.clone()),
                _ => None,
            };
            if let (Some(p), Some(plan)) = (&whole, plans.get(&(b, k)))
                && stored.get(k + 1).is_some_and(|d| d.as_ref() == Some(p))
                && self.observable(&plan.actions)
            {
                let (next, destroys) = self.detach(cur, &mut stmts, plan, p, origin);
                cur = next;
                let marker_updates = self.flag_updates(b, k, &st.kind, origin);
                pending = Some(Detached { destroys, marker_updates, stored: None, origin });
                continue;
            }
            if let Some(plan) = plans.get(&(b, k)) {
                // an old value destroyed in place before the store of the new one would let a destructor see the
                // place half destroyed (and destroy it again)
                assert!(
                    !(matches!(plan.kind, SiteKind::Overwrite)
                        && whole.is_some()
                        && stored.get(k + 1).is_some_and(|d| *d == whole)
                        && self.observable(&plan.actions)),
                    "an observable old value must be detached before the store"
                );
                // runs of unconditional members form one group; conditional members are destroyed alone
                let mut run: Vec<&Action> = Vec::new();
                for action in &plan.actions {
                    if let Role::ErrorDrop { dtor, payload } = action.role {
                        if !run.is_empty() {
                            let r = std::mem::take(&mut run);
                            stmts.extend(self.destroy(&r, &plan.kind, whole.as_ref(), origin));
                        }
                        cur = self.error_drop(cur, &mut stmts, action, (dtor, payload), origin);
                        continue;
                    }
                    let Some(f) = &action.flag else {
                        run.push(action);
                        continue;
                    };
                    if !run.is_empty() {
                        let r = std::mem::take(&mut run);
                        stmts.extend(self.destroy(&r, &plan.kind, whole.as_ref(), origin));
                    }
                    let body = self.destroy(&[action], &plan.kind, whole.as_ref(), origin);
                    let flag = self.flag_of[f];
                    cur = self.guarded(cur, &mut stmts, flag, body, origin);
                }
                if !run.is_empty() {
                    stmts.extend(self.destroy(&run, &plan.kind, whole.as_ref(), origin));
                }
            }
            stmts.extend(self.flag_updates(b, k, &st.kind, origin));
        }
        if let Some(d) = pending {
            debug_assert!(d.stored.is_some(), "a detached old value without the store of the new one");
            cur = self.destroy_detached(cur, &mut stmts, d);
        }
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
