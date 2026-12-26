//! Whether a state agrees with the memory of a run: every place whose value the state knows holds that value.
//!
//! The state names objects and scalars by symbols, the memory has addresses and bytes. The places the state knows
//! give the symbols their meaning ([`Names`]): the object a variable points to lies at the address in the variable. A
//! symbol keeps its meaning as long as its window lasts, also when the place that gave it is written, so a state that
//! takes a place for unchanged contradicts the memory once the place has changed.

use std::collections::btree_map::Entry;

use super::super::super::state::Bkt;
use super::*;

/// The scalars of a state that are compared pairwise.
const MAX_SCALARS: usize = 48;

/// Where a named object lies.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Home {
    at: u64,
    /// a place holds it as a struct value, which can be moved to another address
    by_value: bool,
}

/// What the symbols of a state stand for in the memory.
#[derive(Debug, Clone, Default)]
pub(super) struct Names {
    /// the window the symbols belong to ([`State::window`])
    window: u32,
    objects: BTreeMap<Sym, Home>,
    /// the storage of the cells
    cells: BTreeMap<Local, u64>,
    scalars: BTreeMap<u32, u128>,
}

impl Names {
    /// Compares `st` with the memory and gives the symbols it finds their meaning. `Err` with the first contradiction.
    /// The variables `destroyed` hold nothing any more.
    pub(super) fn agree(&mut self, window: &Window, st: &State, destroyed: &BTreeSet<Local>, heap: &mut dyn RealHeap) -> Result<(), String> {
        if self.window != st.window {
            *self = Names { window: st.window, ..Names::default() };
        }
        let known = std::mem::take(self);
        let scalars = known.scalars.clone();
        let names = Names { window: st.window, scalars, cells: known.cells.clone(), objects: BTreeMap::new() };
        let view = st.rare.pending.assume_view;
        let mut m = Matching { window, st, heap, view, known, names, open: Vec::new(), arrays: Vec::new() };
        m.run(destroyed)?;
        *self = m.names;
        Ok(())
    }
}

struct Matching<'m, 'r> {
    window: &'m Window<'r>,
    st: &'m State,
    heap: &'m mut dyn RealHeap,
    /// the view that the state describes the heap through, until what a loop head assumes is recorded: the field holds
    /// what the variable holds in the memory
    view: Option<View>,
    /// the meaning the symbols had before
    known: Names,
    names: Names,
    /// the objects whose fields are not compared yet
    open: Vec<Sym>,
    /// the arrays the state follows, with their storage and type
    arrays: Vec<(V, u64, TyId)>,
}

impl Matching<'_, '_> {
    fn run(&mut self, destroyed: &BTreeSet<Local>) -> Result<(), String> {
        let st = self.st;
        let locals = &self.window.body.locals;
        for (l, v) in st.locals.iter() {
            if self.view.is_some_and(|view| view.value == l) || destroyed.contains(&l) {
                continue;
            }
            let ty = match locals.get(l.0 as usize) {
                Some(decl) => Some(decl.ty),
                None => st.rare.cells.get(l.0 as usize - locals.len()).copied(),
            };
            let at = if (l.0 as usize) < locals.len() { self.heap.local(l) } else { self.names.cells.get(&l).copied() };
            if let (Some(ty), Some(at)) = (ty, at)
                && !st.rare.lost.contains(&Slot::Local(l))
            {
                self.value(at, ty, *v).map_err(|why| format!("{why} (in {})", self.local_name(l)))?;
            }
        }
        // the objects found before that no place names any more; one that some place holds as a value has moved there
        for (o, home) in self.known.objects.clone() {
            if !home.by_value && !self.names.objects.contains_key(&o) && self.heap.is_live(home.at) && !self.is_held_by_value(o) && !st.objs[o].dead {
                self.names.objects.insert(o, home);
                self.open.push(o);
            }
        }
        loop {
            while let Some(o) = self.open.pop() {
                self.fields(o)?;
            }
            for (v, at, ty) in self.arrays.clone() {
                self.array(v, at, ty)?;
            }
            if self.open.is_empty() {
                break;
            }
        }
        self.apart()?;
        self.ordered()
    }

    fn local_name(&self, l: Local) -> String {
        let name = self.window.body.locals.get(l.0 as usize).and_then(|d| d.name.as_ref()).map(ToString::to_string);
        name.unwrap_or_else(|| format!("local {}", l.0))
    }

    fn is_held_by_value(&self, o: Sym) -> bool {
        let held = |v: &V| *v == V::Agg(o);
        self.st.locals.iter().any(|(_, v)| held(v)) || self.st.objs.iter().any(|x| x.cur.values().chain(x.init.values()).any(held))
    }

    /// The fields of the object `o`.
    fn fields(&mut self, o: Sym) -> Result<(), String> {
        let obj = &self.st.objs[o];
        if obj.dead || obj.vacant {
            return Ok(());
        }
        let (ty, at) = (obj.ty, self.names.objects[&o].at);
        for i in 0..field_count(self.window.rel, ty) {
            let Some(fty) = field_ty(self.window.rel, ty, i) else { continue };
            if self.st.rare.lost.contains(&Slot::Field(o, i)) {
                continue;
            }
            if let Some(v) = self.st.val(o, i) {
                let place = self.viewed(o, i).unwrap_or_else(|| self.heap.field(ty, at, i));
                self.value(place, fty, v).map_err(|why| format!("{why} (in field {i} of #{o}, a {})", self.window.rel.name(ty)))?;
            }
        }
        Ok(())
    }

    /// Where the memory has the value of the field, if the state sees it through a view.
    fn viewed(&self, o: Sym, field: u32) -> Option<u64> {
        let view = self.view.filter(|view| view.field == field && self.st.locals.get(&view.obj) == Some(&V::Ptr(o)))?;
        self.heap.local(view.value)
    }

    /// The storage of type `ty` at `at` holds the value `v`.
    fn value(&mut self, at: u64, ty: TyId, v: V) -> Result<(), String> {
        let rel = self.window.rel;
        let optional = matches!(rel.kind(ty), TyKind::Optional(_));
        if let V::Ptr(o) = v
            && super::super::super::is_owner(rel, Some(ty))
            && self.st.objs[o].dead
            && !self.st.objs[o].vacant
        {
            // the owner is destroyed with its object: the run has emptied the place, the state keeps the value until
            // the place is written or its storage ends, but nothing reads it in between
            return Ok(());
        }
        match v {
            V::None if optional => self.holds(at, ty, false)?,
            _ if v.is_some() && optional => self.holds(at, ty, true)?,
            _ => {}
        }
        match v {
            V::Ptr(o) if pointee(rel, ty) == Some(self.st.objs[o].ty) => match self.heap.pointer(at, ty) {
                Some(Some(target)) => self.object(o, target, false),
                _ => Ok(()),
            },
            V::Agg(o) => {
                let (at, ty) = if optional { self.heap.payload(at, ty) } else { (at, ty) };
                if ty == self.st.objs[o].ty { self.object(o, at, true) } else { Ok(()) }
            }
            V::At(slot) => match self.heap.pointer(at, ty) {
                Some(Some(target)) => self.storage(slot, target),
                _ => Ok(()),
            },
            V::Num(n) => match self.heap.scalar(at, ty) {
                Some(x) => self.scalar(n, x),
                None => Ok(()),
            },
            V::SomeNum(n) if optional => {
                let (at, ty) = self.heap.payload(at, ty);
                match self.heap.scalar(at, ty) {
                    Some(x) => self.scalar(n, x),
                    None => Ok(()),
                }
            }
            V::Bool(b) => match self.heap.scalar(at, ty) {
                Some(x) if (x != 0) != b => Err(format!("the state takes it for {b}")),
                _ => Ok(()),
            },
            V::Buf(_) | V::Bag(_) | V::Ix(_) if matches!(rel.kind(ty), TyKind::Buffer(_)) => {
                self.arrays.push((v, at, ty));
                Ok(())
            }
            _ => Ok(()),
        }
    }

    fn holds(&mut self, at: u64, ty: TyId, some: bool) -> Result<(), String> {
        match self.heap.is_some(at, ty) {
            Some(real) if real != some => Err(format!("the state takes it for {}", if some { "not none" } else { "none" })),
            _ => Ok(()),
        }
    }

    /// The object `o` lies at `at`.
    fn object(&mut self, o: Sym, at: u64, by_value: bool) -> Result<(), String> {
        if self.st.objs[o].dead && !self.st.objs[o].vacant {
            return Ok(());
        }
        let name = self.window.rel.name(self.st.objs[o].ty);
        if let Some(known) = self.known.objects.get(&o)
            && known.at != at
            && !known.by_value
            && !by_value
            && !self.is_held_by_value(o)
        {
            return Err(format!("the state takes the target for #{o}, a {name} that is another object"));
        }
        match self.names.objects.entry(o) {
            Entry::Occupied(home) if home.get().at != at => Err(format!("the state takes two objects for #{o}, a {name}")),
            Entry::Occupied(_) => Ok(()),
            Entry::Vacant(home) => {
                home.insert(Home { at, by_value });
                self.open.push(o);
                Ok(())
            }
        }
    }

    /// The slot lies at `at`.
    fn storage(&mut self, slot: Slot, at: u64) -> Result<(), String> {
        let real = match slot {
            Slot::Local(l) if (l.0 as usize) < self.window.body.locals.len() => self.heap.local(l),
            Slot::Local(l) => Some(*self.names.cells.entry(l).or_insert(at)),
            Slot::Field(o, i) => {
                let home = self.names.objects.get(&o).copied();
                home.map(|home| self.heap.field(self.st.objs[o].ty, home.at, i))
            }
        };
        match real {
            Some(real) if real != at => Err(format!("the state takes it for a link to {slot:?}, which is other storage")),
            _ => Ok(()),
        }
    }

    fn scalar(&mut self, n: u32, value: u128) -> Result<(), String> {
        match self.names.scalars.insert(n, value) {
            Some(known) if known != value => Err(format!("the state takes it for the scalar {n}, which was {known}, not {value}")),
            _ => Ok(()),
        }
    }

    /// The array at `at` has the elements the state has read, stored and counted.
    fn array(&mut self, v: V, at: u64, ty: TyId) -> Result<(), String> {
        let TyKind::Buffer(elem) = self.window.rel.kind(ty) else { return Ok(()) };
        let elements = self.heap.elements(at, ty, *elem);
        match v {
            V::Buf(k) => {
                let buf = &self.st.bufs[k];
                let real: Vec<Option<u64>> = elements.iter().map(|e| self.heap.pointer(*e, *elem).flatten()).collect();
                for o in &buf.now {
                    if let Some(home) = self.names.objects.get(o)
                        && !real.contains(&Some(home.at))
                    {
                        return Err(format!("the state takes #{o} for an element of an array that does not hold it"));
                    }
                }
                if buf.complete() && real.len() != buf.now.len() {
                    return Err(format!("the state takes {} elements for all of an array of {}", buf.now.len(), real.len()));
                }
                if let Some(len) = buf.len {
                    self.scalar(len, real.len() as u128)?;
                }
                for (pos, o) in &buf.reads {
                    self.element(&elements, *elem, *pos, *o)?;
                }
            }
            V::Bag(k) if !self.st.bags[k].tainted && !self.st.bags[k].dead => {
                let bag = &self.st.bags[k];
                self.scalar(bag.len, elements.len() as u128)?;
                // (what was read counts below `kept`, where nothing was written since)
                let kept = self.value_of(bag.kept);
                let written: Vec<_> = bag.stored.iter().map(|(pos, _)| self.value_of(*pos)).collect();
                for (pos, o) in &bag.reads {
                    let at = self.value_of(*pos);
                    if at.is_some() && at < kept && !written.contains(&at) && !written.contains(&None) {
                        self.element(&elements, *elem, *pos, *o)?;
                    }
                }
                for (pos, o) in &bag.stored {
                    if let Some(o) = o {
                        self.element(&elements, *elem, *pos, *o)?;
                    }
                }
            }
            V::Ix(x) if !self.st.ixs[x].tainted => {
                let ix = &self.st.ixs[x];
                for (bucket, pos, o) in &ix.reads {
                    if let Some((elements, elem)) = self.bucket(&elements, *elem, *bucket) {
                        self.element(&elements, elem, *pos, *o)?;
                    }
                }
                for (bucket, len) in &ix.lens {
                    if let Some((elements, _)) = self.bucket(&elements, *elem, *bucket) {
                        self.scalar(*len, elements.len() as u128)?;
                    }
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// The elements of a bucket of an index with the elements `outer`, if its position is known.
    fn bucket(&mut self, outer: &[u64], elem: TyId, bucket: Bkt) -> Option<(Vec<u64>, TyId)> {
        let Some(n) = bucket else { return Some((outer.to_vec(), elem)) };
        let at = *outer.get(usize::try_from(self.value_of(n)?).ok()?)?;
        let TyKind::Buffer(inner) = self.window.rel.kind(elem) else { return None };
        Some((self.heap.elements(at, elem, *inner), *inner))
    }

    /// The element at the position `pos` points to the object `o`.
    fn element(&mut self, elements: &[u64], elem: TyId, pos: u32, o: Sym) -> Result<(), String> {
        let Some(i) = self.value_of(pos) else { return Ok(()) };
        match usize::try_from(i).ok().and_then(|i| elements.get(i)) {
            Some(at) => self.value(*at, elem, V::Ptr(o)).map_err(|why| format!("{why} (element {i} of an array)")),
            None => Err(format!("the state knows element {i} of an array of {}", elements.len())),
        }
    }

    /// The value of the scalar, if it is known.
    fn value_of(&self, n: u32) -> Option<u128> {
        let nums = &self.st.nums;
        let known = self.names.scalars.iter().find(|(m, _)| nums.equal(n, **m) == Some(true)).map(|(_, x)| *x);
        nums.value(n).or(known)
    }

    /// Two symbols are two objects.
    fn apart(&self) -> Result<(), String> {
        let mut at: BTreeMap<(u64, TyId), Sym> = BTreeMap::new();
        for (o, home) in &self.names.objects {
            let obj = &self.st.objs[*o];
            if !obj.dead
                && !obj.vacant
                && let Some(other) = at.insert((home.at, obj.ty), *o)
            {
                return Err(format!("the state takes one {} for the two objects #{other} and #{o}", self.window.rel.name(obj.ty)));
            }
        }
        Ok(())
    }

    /// What the state knows of its scalars is true of their values.
    fn ordered(&self) -> Result<(), String> {
        let nums = &self.st.nums;
        let values: Vec<(u32, u128)> = self.names.scalars.iter().map(|(n, x)| (*n, *x)).take(MAX_SCALARS).collect();
        for (k, (a, x)) in values.iter().enumerate() {
            if nums.value(*a).is_some_and(|c| c != *x) {
                return Err(format!("the state takes the scalar {a} for a constant, but it is {x}"));
            }
            for (b, y) in &values[..k] {
                if nums.equal(*a, *b).is_some_and(|same| same != (x == y)) {
                    return Err(format!("the state is wrong about whether the scalars {a} and {b} are equal ({x}, {y})"));
                }
                // (the order of negative numbers is not that of their two's complement)
                let small = *x <= i128::MAX as u128 && *y <= i128::MAX as u128;
                let wrong = |a: u32, b: u32, below: bool| nums.below(a, b).is_some_and(|known| known != below);
                if small && (wrong(*a, *b, x < y) || wrong(*b, *a, y < x)) {
                    return Err(format!("the state is wrong about the order of the scalars {a} and {b} ({x}, {y})"));
                }
            }
        }
        Ok(())
    }
}
