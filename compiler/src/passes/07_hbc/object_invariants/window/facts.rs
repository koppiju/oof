//! The facts about locals and fields at function entries, loop heads and returns: what the state shows of them,
//! what a window that assumes them starts with, and the views of loop heads.

use super::*;

impl<'r> Exec<'_, 'r> {
    /// The object the local denotes for a fact about ownership: the struct value it holds, or the target of the
    /// pointer it holds (`None` if the pointer is `none`). `Err(Stop::Infeasible)` is not used: a local whose value is
    /// not followed gives `Ok(Err(()))`.
    pub(super) fn denoted(&mut self, l: Local) -> Res<Result<Option<Sym>, ()>> {
        let rel = self.w.rel;
        let ty = self.w.body.locals[l.0 as usize].ty;
        let slot = Slot::Local(l);
        if matches!(rel.kind(ty), TyKind::Struct { .. }) {
            return Ok(Ok(Some(self.object_at(Loc::Slot(slot), ty)?)));
        }
        let Some(target) = pointee(rel, ty) else { return Ok(Err(())) };
        Ok(match self.st.get(slot) {
            Some(V::Ptr(p)) => Ok(Some(p)),
            Some(V::None) => Ok(None),
            Some(V::Agg(_) | V::Bool(_) | V::Num(_) | V::At(_) | V::Buf(_) | V::Elem(_)) => Err(()),
            _ if self.st.rare.lost.contains(&slot) => Err(()),
            _ => return self.split_pointer(slot, target, is_optional(rel, ty)),
        })
    }

    /// Records the facts the window starts with ([`State::assume`]): the object the one local points to is owned by
    /// the object the other denotes.
    pub(super) fn assume(&mut self) -> Res<()> {
        for (l, g) in std::mem::take(&mut self.st.rare.pending.assume_none) {
            if !self.st.holding.contains(&l) {
                continue;
            }
            if let Ok(Some(o)) = self.denoted(l)?
                && !self.st.refine(self.w.inv, Slot::Field(o, g), V::None)
            {
                return Err(Stop::Infeasible);
            }
        }
        // the objects that were passed to the window are named (a case split of `denoted` executes this again)
        for l in self.st.rare.pending.assume_transit.clone() {
            if !self.st.holding.contains(&l) {
                continue;
            }
            match self.denoted(l)? {
                Ok(Some(o)) => self.st.obj_mut(o).transit = true,
                Ok(None) => {}
                Err(()) => {
                    let ty = self.w.body.locals[l.0 as usize].ty;
                    let passed = self.w.inv.detached.iter().filter(|s| super::super::holds_plainly(self.w.rel, ty, **s));
                    self.st.rare.unseen_free.extend(passed.copied());
                }
            }
        }
        self.st.rare.pending.assume_transit.clear();
        let emptied = self.st.rare.pending.assume_view.map(|v| v.value);
        for r in std::mem::take(&mut self.st.rare.pending.assume) {
            // (in the heap a view describes, its variable is empty)
            if !self.st.holding.contains(&r.below) || emptied == Some(r.below) || emptied == Some(r.holder) {
                continue;
            }
            let (Ok(Some(below)), Ok(Some(above))) = (self.denoted(r.below)?, self.denoted(r.holder)?) else { continue };
            if below != above {
                let fact = Within { below, above, holder: above };
                self.st.rare.within.push(fact);
                self.st.rare.within_start.push(fact);
            }
        }
        for r in std::mem::take(&mut self.st.rare.pending.assume_fields) {
            if emptied.is_some_and(|e| r.names(e)) {
                continue;
            }
            if let Some((slot, v)) = self.field_and_value(r)?
                && !self.st.refine(self.w.inv, slot, v)
            {
                return Err(Stop::Infeasible);
            }
        }
        self.assume_carried()?;
        self.assume_ix()?;
        if let Some(view) = self.st.rare.pending.assume_view.take() {
            // the heap is the one the view describes after `value = move obj.field`
            let field = self.view_field(view);
            self.statement(&StatementKind::Assign(Place::local(view.value), Rvalue::Use(Operand::Move(field.clone()))))?;
            self.statement(&StatementKind::SetNone(field))?;
        }
        Ok(())
    }

    /// What a fact about a field compares: the field and the value of the variable (`none` or a pointer). `None`
    /// if the fact claims nothing in this state (its object or its guard are not what it speaks about) or the
    /// variables are not followed.
    pub(super) fn field_and_value(&mut self, r: FieldIs) -> Res<Option<(Slot, V)>> {
        let holding = |st: &State, l: Local| st.holding.contains(&l);
        if let Some(guard) = r.guard {
            if !holding(&self.st, guard) {
                return Ok(None);
            }
            match self.denoted(guard)? {
                Ok(None) => {}
                _ => return Ok(None),
            }
        }
        if !holding(&self.st, r.obj) || !holding(&self.st, r.value) {
            return Ok(None);
        }
        let Ok(Some(o)) = self.denoted(r.obj)? else { return Ok(None) };
        Ok(match self.denoted(r.value)? {
            Ok(Some(p)) => Some((Slot::Field(o, r.field), V::Ptr(p))),
            Ok(None) => Some((Slot::Field(o, r.field), V::None)),
            Err(()) => None,
        })
    }

    /// The facts among `facts` that the state does not show to hold.
    pub(super) fn prove_fields(&mut self, facts: &[FieldIs]) -> Res<Vec<FieldIs>> {
        let mut failed = Vec::new();
        for r in facts {
            // a fact that cannot be stated of this state (a variable holds nothing) is not established, unless
            // it claims nothing: its guard is not `none`, or its object is
            let unguarded = match r.guard {
                Some(g) if self.st.holding.contains(&g) && Some(g) != self.emptied => {
                    matches!(self.denoted(g)?, Ok(Some(_)))
                }
                _ => false,
            };
            let no_object = r.guard.is_none()
                && self.st.holding.contains(&r.obj)
                && Some(r.obj) != self.emptied
                && matches!(self.denoted(r.obj)?, Ok(None));
            if unguarded || no_object {
                continue;
            }
            let stated = !self.emptied.is_some_and(|e| r.names(e));
            let holds = stated
                && match self.field_and_value(*r)? {
                    Some((slot, v)) => self.st.get(slot) == Some(v),
                    None => false,
                };
            if !holds {
                failed.push(*r);
            }
        }
        Ok(failed)
    }

    /// The field of a view, as a place.
    pub(super) fn view_field(&self, view: View) -> Place {
        let obj = Place::local(view.obj);
        let is_struct = matches!(self.rel().kind(self.w.body.locals[view.obj.0 as usize].ty), TyKind::Struct { .. });
        let obj = if is_struct { obj } else { obj.project(Projection::Deref) };
        obj.project(Projection::Field(view.field))
    }

    /// Turns the state at a loop head into the one its view describes: the owner in the variable is put into the
    /// field, which must hold `none`. `false` if the state does not fit the view.
    pub(super) fn enter_view(&mut self, view: View) -> Res<bool> {
        if !self.st.holding.contains(&view.obj) || !self.st.holding.contains(&view.value) {
            return Ok(false);
        }
        let Ok(Some(x)) = self.denoted(view.obj)? else { return Ok(false) };
        if self.st.get(Slot::Field(x, view.field)) != Some(V::None) {
            return Ok(false);
        }
        let v = match self.denoted(view.value)? {
            Ok(Some(p)) => V::Ptr(p),
            Ok(None) => V::None,
            Err(()) => return Ok(false),
        };
        self.st.set(Slot::Field(x, view.field), v);
        self.st.holding.remove(&view.value);
        let emptied = self.st.unnamed(Content::Nothing);
        self.st.set(Slot::Local(view.value), emptied);
        self.emptied = Some(view.value);
        Ok(true)
    }

    /// Whether the object the local `l` points to (if any) is known to have `none` in field `g`.
    pub(super) fn prove_none(&mut self, l: Local, g: u32) -> Res<bool> {
        if !self.st.holding.contains(&l) {
            return Ok(true);
        }
        Ok(match self.denoted(l)? {
            Ok(None) => true,
            Ok(Some(o)) => self.st.val(o, g) == Some(V::None),
            Err(()) => false,
        })
    }

    /// The facts among `facts` that the state does not show to hold.
    pub(super) fn prove(&mut self, facts: &[Rel]) -> Res<Vec<Rel>> {
        let mut failed = Vec::new();
        // (the variable of a view that was entered is empty)
        let emptied = self.emptied;
        for r in facts {
            if !self.st.holding.contains(&r.below) {
                continue;
            }
            let holds = match self.denoted(r.below)? {
                Ok(None) => true,
                Ok(Some(_)) if emptied == Some(r.holder) => false,
                Ok(Some(p)) => match self.denoted(r.holder)? {
                    Ok(Some(x)) => {
                        self.sharpen();
                        let owner = |ty: TyId, i: u32| self.w.owner(ty, i);
                        self.st.owned_by(&owner, p, x)
                    }
                    _ => false,
                },
                Err(()) => false,
            };
            if !holds {
                failed.push(*r);
            }
        }
        Ok(failed)
    }

    /// A local that denotes, after the call with the arguments `args`, the object the argument local `arg` denotes
    /// now: the variable that holds the struct, or another local with the same pointer that the call does not
    /// consume and to which no link exists.
    pub(super) fn stable(&mut self, arg: Local, args: &[Operand]) -> Option<Local> {
        let Ok(Ok(Some(x))) = self.denoted(arg) else { return None };
        let moved = |l: Local| args.iter().any(|o| matches!(o, Operand::Move(p) if p.whole_local() == Some(l)));
        let fits = |l: &Local| !moved(*l) && !self.st.rare.linked.contains(l) && self.st.holding.contains(l);
        let home = self.st.objs[x].home.filter(|l| self.st.locals.get(l) == Some(&V::Agg(x)));
        let same = self.st.locals.iter().filter(|(_, v)| **v == V::Ptr(x)).map(|(l, _)| l).find(|l| fits(l));
        home.filter(|l| !moved(*l)).or(same)
    }
}
