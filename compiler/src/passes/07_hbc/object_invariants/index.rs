//! Index fields: struct fields that hold growable arrays of links (`[&mut T] index`) or arrays of such arrays
//! (`[[&mut T]] buckets`), through which a structure finds its objects by key. The links in them are no struct
//! fields, so without more they make every link class into `T` "wild" ([`super::LinkClasses`]).
//!
//! This module finds the index fields the window check can follow completely ([`Indexes::of`]): every access to their
//! storage in the program is one of a few forms (reading the length, reading an element, a read-only slice of a bucket
//! or a link to one, pushing a link, taking one out with `swap_remove`, replacing a bucket by an empty array, building
//! the holder), every array of such links that is not the value of an index field is empty, and nothing else stores
//! such arrays or slices of such links. For those fields the candidates of [`super::Candidate::ElemOwned`],
//! [`super::Candidate::ElemPlaced`] and [`super::Candidate::ElemDistinct`] are generated, and the window check models
//! their contents ([`super::state::Ix`]).
//!
//! A function may take a link to a bucket as a parameter (a *bucket parameter*, `&mut [&mut T] links`) if only the
//! bodies call it and every call passes a link to a bucket of an index field; a growable array of links in a
//! variable may hold links if it is only pushed to, read element by element and destroyed with its variable (a
//! *bag*: the queue of a breadth-first search) — its links count as links held by a variable of the function.
//!
//! A local may hold a *view* of a bucket: a read-only slice of it, or a link to it (a `for` loop over `this.buckets[b]`
//! holds one). Inside a window the state knows the bucket ([`super::state::V::Bucket`]). Across a loop head, a fact
//! says it ([`super::IxFact::View`]): here the local `view` leads to the bucket whose number the local `bucket` holds,
//! of the index of the object that `obj` denotes.
//! - It is only a candidate, made for every loop that reads through a view that the body takes somewhere. The window
//!   that starts at the head assumes it; every edge into the head, from before the loop or from its end, must show it
//!   from the value that `view` has there, else it is dropped, and with it whatever was proven by it.
//! - So it ends where `view`, `bucket` or `obj` may hold something else at an edge: one of them was assigned, or the
//!   state does not know what it holds. That is so after a window has ended on the way (at a call, say), which forgets
//!   `view`, and while a link to the variable may change it ([`super::window`], `Subject::Lost`).
//! - It says nothing about what is in the bucket. The length and what a search has found are facts of their own, about
//!   the bucket and not about the way to it: a write ends them whether it goes through the view, another link or the
//!   field, as all of these are resolved to the same bucket.
//!
//! It also finds the *stable* functions: functions whose result depends only on their scalar arguments and on the
//! outer lengths of index fields that never change after construction. A call of one is a term of its arguments
//! for the window check ([`super::state::Nums`]), not a sync point.
//!
//! Besides, it collects the fields that hold growable arrays of owners (`[*mut T] verts`, [`ArrayField`]) with the
//! keys of their elements, for [`super::Candidate::ArrDistinct`] and [`super::Candidate::ElemIn`]; the facts about
//! them at loop heads (a search over such an array, the element at a position a variable points to) and about single
//! objects (a key equal to a variable, an empty index) are generated here too.

use std::collections::BTreeSet;

use super::{FieldRef, Written, field_count, field_ty, struct_behind, written};
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    AggregateKind, Body, Callee, Local, LocalDecl, Operand, Place, Projection, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::hbc::types::TypeRel;
use crate::passes::mir_build::PTy;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};

/// A field of a struct whose value is a growable array of links to objects of a struct (or of such arrays), or an
/// array of arrays of owners of them (an *owning* index).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct IndexField {
    pub field: FieldRef,
    /// the struct the links point to
    pub target: TyId,
    /// the array holds arrays of links (buckets), not links
    pub nested: bool,
    /// the elements are owners, not links (`[[*mut T]] buckets`, always nested): the holder owns every target, and
    /// an element is only moved out by `pop` or to be destroyed and replaced at once ([`Check::replacements`])
    pub owning: bool,
    /// the integer fields of the target that no statement writes once an object is built: its keys
    pub keys: Vec<u32>,
    /// the stable functions that compute a bucket from an object of the holder's struct and a key, with the
    /// positions of those two parameters (nested indexes whose outer length never changes)
    pub placements: Vec<(DefId, usize, usize)>,
    /// (nested) the number of buckets never changes once the holder is built
    pub outer_fixed: bool,
}

/// The fields of the struct `s` that hold an optional link to an object of the struct `target`.
fn optional_links<'r>(rel: &'r TypeRel<'_>, s: TyId, target: TyId) -> impl Iterator<Item = u32> + 'r {
    (0..field_count(rel, s)).filter(move |i| {
        let inner = field_ty(rel, s, *i).and_then(|t| match rel.kind(t) {
            TyKind::Optional(inner) => Some(*inner),
            _ => None,
        });
        inner.is_some_and(|t| matches!(rel.kind(t), TyKind::Link { target: u, .. } if *u == target))
    })
}

/// A field of a struct whose value is a growable array of owners of objects of a struct (`[*mut T] verts`): the
/// window check follows its elements ([`super::state::Buf`]); with the keys of `T` it may have distinct keys
/// ([`super::Candidate::ArrDistinct`]).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ArrayField {
    pub field: FieldRef,
    /// the struct the elements own
    pub target: TyId,
    /// the integer fields of the target that no statement writes once an object is built
    pub keys: Vec<u32>,
}

/// The index fields of a program that the window check follows, and what goes with them.
#[derive(Debug, Default)]
pub(crate) struct Indexes {
    pub fields: Vec<IndexField>,
    /// the fields of the program that hold growable arrays of owners
    pub arrays: Vec<ArrayField>,
    /// the functions whose result depends only on their scalar arguments and on the lengths of the fixed outer
    /// arrays of index fields of the objects their link arguments point to
    pub stable: BTreeSet<DefId>,
    /// the instances of `std.prelude::buffer_swap_remove` (`a.swap_remove(i)`), which the window check executes
    /// as one operation on an index bucket
    pub swap_remove: BTreeSet<DefId>,
    /// the array types of index storage (their link elements are bounded by the index candidates)
    pub buffers: BTreeSet<TyId>,
    /// the index fields (by position) a call of each function may store a link into (by a push, or in place of an
    /// element or a bucket), by itself and through the functions it reaches; `None`: any
    growing: FxHashMap<DefId, Option<BTreeSet<usize>>>,
    /// the growable arrays of links in variables whose elements may store their positions ([`super::bags`])
    pub bags: super::bags::Bags,
}

impl Indexes {
    /// The index field of the field `f`, if it is one.
    pub(crate) fn of_field(&self, f: FieldRef) -> Option<usize> {
        self.fields.iter().position(|x| x.field == f)
    }

    /// The flat index fields whose array the type links to (the type of a bucket parameter).
    pub(crate) fn flat_indexes_of_link<'s>(&'s self, rel: &'s TypeRel, ty: TyId) -> impl Iterator<Item = usize> + 's {
        let target = match rel.kind(ty) {
            TyKind::Link { target, .. } => Some(*target),
            _ => None,
        };
        (0..self.fields.len()).filter(move |k| {
            let f = &self.fields[*k];
            !f.nested && target.is_some() && field_ty(rel, f.field.strukt, f.field.field) == target
        })
    }

    /// The array field ([`Indexes::arrays`]) of the field `f`, if it is one.
    pub(crate) fn of_array(&self, f: FieldRef) -> Option<usize> {
        self.arrays.iter().position(|x| x.field == f)
    }

    /// The keys of objects of the struct: the integer fields only its construction writes.
    pub(crate) fn keys_of(&self, strukt: TyId) -> &[u32] {
        let of_index = self.fields.iter().find(|f| f.target == strukt).map(|f| &f.keys[..]);
        let of_array = self.arrays.iter().find(|a| a.target == strukt).map(|a| &a.keys[..]);
        of_index.or(of_array).unwrap_or(&[])
    }

    /// Whether the field is a key of the target of an index field: written by no statement but the construction of
    /// its object.
    pub(crate) fn is_key(&self, strukt: TyId, field: u32) -> bool {
        self.fields.iter().any(|f| f.target == strukt && f.keys.contains(&field))
    }

    /// The index fields whose links point to objects of the struct.
    pub(crate) fn linking_into(&self, target: TyId) -> impl Iterator<Item = usize> + '_ {
        (0..self.fields.len()).filter(move |k| self.fields[*k].target == target && !self.fields[*k].owning)
    }

    /// Finds the index fields of the program that the window check can follow (see the module documentation).
    pub(crate) fn of(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>, entries: Option<&BTreeSet<DefId>>) -> Indexes {
        let swap_remove = swap_remove_instances(rel, bodies);
        let mut fields = Vec::new();
        for strukt in super::scan::structs(rel, bodies) {
            for i in 0..field_count(rel, strukt) {
                let Some(ty) = field_ty(rel, strukt, i) else { continue };
                let shape = index_shape(rel, ty).map(|(target, nested)| (target, nested, false));
                if let Some((target, nested, owning)) = shape.or_else(|| owning_shape(rel, ty).map(|t| (t, true, true))) {
                    let field = FieldRef { strukt, field: i };
                    fields.push(IndexField { field, target, nested, owning, keys: Vec::new(), placements: Vec::new(), outer_fixed: nested });
                }
            }
        }
        // every target has its fields checked together: one stray array of its links makes all of them wild
        let targets: BTreeSet<TyId> = fields.iter().map(|f| f.target).collect();
        let mut kept = Vec::new();
        for target in targets {
            let mut group: Vec<IndexField> = fields.iter().filter(|f| f.target == target).cloned().collect();
            let mut check = Check { rel, bodies, swap_remove: &swap_remove, fields: &mut group, entries, bucket_params: FxHashMap::default(), ok: true };
            check.program();
            if check.ok {
                kept.extend(group);
            }
        }
        let key_writes = KeyWrites::of(rel, bodies);
        let mut arrays = Vec::new();
        for strukt in super::scan::structs(rel, bodies) {
            for i in 0..field_count(rel, strukt) {
                if let Some((_, target)) = field_ty(rel, strukt, i).and_then(|t| super::owner_array(rel, t)) {
                    arrays.push(ArrayField { field: FieldRef { strukt, field: i }, target, keys: keys(rel, &key_writes, target) });
                }
            }
        }
        let mut out = Indexes { fields: kept, arrays, stable: BTreeSet::new(), swap_remove, buffers: BTreeSet::new(), growing: FxHashMap::default(), bags: Default::default() };
        for f in out.fields.iter().filter(|f| !f.owning) {
            let ty = field_ty(rel, f.field.strukt, f.field.field).expect("an index field has a type");
            out.buffers.insert(ty);
            if let TyKind::Buffer(inner) = rel.kind(ty)
                && f.nested
            {
                out.buffers.insert(*inner);
            }
        }
        out.stable = bodies.iter().filter(|(d, b)| !out.swap_remove.contains(d) && out.is_stable(rel, b)).map(|(d, _)| *d).collect();
        for k in 0..out.fields.len() {
            out.fields[k].keys = keys(rel, &key_writes, out.fields[k].target);
            out.fields[k].placements = out.placements(rel, bodies, k);
        }
        out.growing = out.growing(rel, bodies);
        out.bags = super::bags::Bags::of(rel, bodies, &out.buffers, entries);
        out
    }

    /// Whether a call of `f` may store a link into the index field `k` of some object.
    pub(crate) fn grows(&self, f: DefId, k: usize) -> bool {
        self.growing.get(&f).is_none_or(|g| g.as_ref().is_none_or(|g| g.contains(&k)))
    }

    /// [`Indexes::growing`]: the stores of each body, closed over the calls (an unknown callee may store anywhere).
    fn growing(&self, rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> FxHashMap<DefId, Option<BTreeSet<usize>>> {
        let own = |body: &Body| -> BTreeSet<usize> {
            let pushes = body.blocks.iter().filter_map(|bb| match &bb.terminator.kind {
                TerminatorKind::Call { callee: Callee::Intrinsic { kind: Intrinsic::Push, .. }, args, .. } => match args.first() {
                    Some(Operand::Copy(p) | Operand::Move(p)) => reach(rel, &self.fields, body, p).map(|(k, _)| k),
                    _ => None,
                },
                _ => None,
            });
            // a holder whose value is replaced as a whole, through a pointer or by an intrinsic, may get the links
            // of the value it receives
            let holds = |t: TyId, k: usize| t == self.fields[k].field.strukt || rel.inline_in(self.fields[k].field.strukt, t);
            let mut whole: BTreeSet<usize> = BTreeSet::new();
            for bb in &body.blocks {
                let dests = bb.statements.iter().filter_map(|st| match &st.kind {
                    StatementKind::Assign(dest, _) => Some(dest),
                    _ => None,
                });
                for dest in dests {
                    // (a link stored in place of an element, or a bucket replaced. This rests on reading the window
                    // check only: no test shows a fact carried across a call that replaces an element in place)
                    if let Some((k, Reach::Element | Reach::Bucket | Reach::Whole)) = reach(rel, &self.fields, body, dest) {
                        whole.insert(k);
                    }
                    let ty = match written(rel, &body.locals, dest) {
                        Written::Target(t) | Written::Element(t) => t,
                        Written::Field(f) => field_ty(rel, f.strukt, f.field),
                        Written::Local => continue,
                    };
                    whole.extend((0..self.fields.len()).filter(|k| ty.is_none_or(|t| holds(t, *k))));
                }
                if let TerminatorKind::Call { callee: Callee::Intrinsic { kind, .. }, args, .. } = &bb.terminator.kind
                    && !matches!(kind, Intrinsic::Push | Intrinsic::Pop | Intrinsic::Len | Intrinsic::Println | Intrinsic::Print)
                {
                    for a in args {
                        let (Operand::Copy(p) | Operand::Move(p)) = a else { continue };
                        if let Some(TyKind::Link { target, mutable: true, .. }) = rel.place_ty(&body.locals, p).map(|t| rel.kind(t)) {
                            whole.extend((0..self.fields.len()).filter(|k| holds(*target, *k)));
                        }
                    }
                }
            }
            pushes.chain(whole).collect()
        };
        let mut out: FxHashMap<DefId, Option<BTreeSet<usize>>> = bodies.iter().map(|(d, b)| (*d, Some(own(b)))).collect();
        let reached: FxHashMap<DefId, Vec<Option<DefId>>> =
            bodies.iter().map(|(d, b)| (*d, crate::passes::hbc::summaries::callees(rel, b))).collect();
        let mut changed = true;
        while changed {
            changed = false;
            for (d, callees) in &reached {
                let Some(mut mine) = out[d].clone() else { continue };
                let before = mine.len();
                let mut any = false;
                for c in callees {
                    match c.and_then(|c| out.get(&c)) {
                        Some(Some(theirs)) => mine.extend(theirs.iter().copied()),
                        _ => any = true,
                    }
                }
                if any {
                    out.insert(*d, None);
                    changed = true;
                } else if mine.len() != before {
                    out.insert(*d, Some(mine));
                    changed = true;
                }
            }
        }
        out
    }

    /// The element invariants that may hold of the index fields ([`super::Candidate`]): `ElemOwned` where the
    /// holder's struct owns the target through owner fields only, `ElemPlaced` for every key and placement
    /// function, `ElemDistinct` for every key.
    pub(crate) fn candidates(&self, rel: &TypeRel, _bodies: &FxHashMap<DefId, Body>) -> Vec<super::Candidate> {
        let mut out = Vec::new();
        for f in &self.fields {
            // (the elements of an owning index are owners of the holder: owned by construction)
            if !f.owning && super::owns_by_fields(rel, f.field.strukt, f.target) {
                out.push(super::Candidate::ElemOwned(f.field));
            }
            for &key in &f.keys {
                out.push(super::Candidate::ElemDistinct { index: f.field, key });
                out.extend(f.placements.iter().map(|(place, ..)| super::Candidate::ElemPlaced { index: f.field, key, place: *place }));
            }
        }
        // the links of the holder, and of the elements, into the objects the owning index owns
        for f in self.fields.iter().filter(|f| f.owning) {
            let s = f.field.strukt;
            let links = |s: TyId| optional_links(rel, s, f.target).map(move |field| FieldRef { strukt: s, field });
            out.extend(links(s).map(|link| super::Candidate::OwnedIn { link, index: f.field }));
            let slots = super::Slots::Index;
            let beside = |link| super::Candidate::Beside { link, holder: f.field, target: f.field, slots };
            out.extend(links(f.target).map(beside));
        }
        for a in &self.arrays {
            out.extend(a.keys.iter().map(|key| super::Candidate::ArrDistinct { array: a.field, key: *key }));
        }
        for f in self.fields.iter().filter(|f| !f.nested) {
            // the edges of an element lead to elements of an array of the same holder
            for a in self.arrays.iter().filter(|a| a.target == f.field.strukt) {
                let into = self.arrays.iter().filter(|b| b.field.strukt == a.field.strukt && b.target == f.target);
                out.extend(into.map(|b| super::Candidate::ElemIn { index: f.field, array: a.field, into: b.field }));
            }
            // the back edges of the targets
            let back = self.fields.iter().filter(|g| !g.nested && g.field.strukt == f.target && g.target == f.field.strukt && f.field <= g.field);
            out.extend(back.map(|g| super::Candidate::ElemMirror { fwd: f.field, back: g.field }));
        }
        out
    }

    /// The return facts about indexes a function may have ([`super::Fact::ReturnIx`]): no element of the index of
    /// the object a parameter denotes links to an object with the key in a scalar parameter. `fixed`: the
    /// parameters that are never assigned.
    pub(crate) fn return_facts(&self, rel: &TypeRel, body: &Body, fixed: &dyn Fn(&Local) -> bool) -> Vec<super::IxFact> {
        let mut out = Vec::new();
        let params: Vec<Local> = (1..=body.arg_count as u32).map(Local).filter(|l| fixed(l)).collect();
        for (k, f) in self.fields.iter().enumerate() {
            let holders = params.iter().filter(|p| super::pointee(rel, body.locals[p.0 as usize].ty) == Some(f.field.strukt));
            for &obj in holders {
                for &key in &f.keys {
                    let ty = field_ty(rel, f.target, key);
                    for &value in params.iter().filter(|p| Some(body.locals[p.0 as usize].ty) == ty) {
                        out.push(super::IxFact::Absent { obj, index: k as u16, key, value, unless: None });
                        // (a search returns what it found, and finds nothing only where nothing has the key)
                        if matches!(rel.kind(body.locals[0].ty), TyKind::Optional(_)) {
                            out.push(super::IxFact::Absent { obj, index: k as u16, key, value, unless: Some(Local(0)) });
                        }
                    }
                }
            }
        }
        out
    }

    /// The facts about indexes the loop heads of the body may have ([`super::Fact::HeadIx`]), by the shape of each
    /// loop: a search (its head compares a counter with a length, it reads elements of a bucket and compares a key
    /// with a variable), or a loop that empties the buckets in order. Locals that only ever hold a copy of another
    /// one stand for that one.
    pub(crate) fn head_facts(&self, rel: &TypeRel, body: &Body, heads: &[bool]) -> Vec<(usize, super::IxFact)> {
        use super::IxFact;
        let mut out = Vec::new();
        if !heads.contains(&true) {
            return out;
        }
        out.extend(self.array_head_facts(rel, body, heads));
        out.extend(self.object_head_facts(rel, body, heads));
        if self.fields.is_empty() {
            out.sort();
            out.dedup();
            return out;
        }
        let root = copy_roots(body);
        // the locals that hold a slice of a bucket or a link to one (as a `for` loop over it does)
        let views: FxHashMap<Local, (Local, usize, Option<Local>)> = body
            .blocks
            .iter()
            .flat_map(|bb| &bb.statements)
            .filter_map(|st| {
                let StatementKind::Assign(dest, rv) = &st.kind else { return None };
                let (Rvalue::SliceOf { place, .. } | Rvalue::Link { place, .. }) = rv else { return None };
                let (k, _) = reach(rel, &self.fields, body, place).filter(|(_, r)| *r == Reach::Bucket)?;
                // (a link to the array of a flat index stands for the holder itself, see below)
                let viewed = self.fields[k].nested || matches!(rv, Rvalue::SliceOf { .. });
                viewed.then_some((dest.whole_local()?, (place.local, k, bucket_local(place).map(&root))))
            })
            .collect();
        for (h, _) in heads.iter().enumerate().filter(|(_, h)| **h) {
            let blocks = super::through::loop_blocks(body, &[], h);
            // the counter and the length the head compares
            let bounds: Vec<(Local, Local)> = body.blocks[h]
                .statements
                .iter()
                .filter_map(|st| match &st.kind {
                    StatementKind::Assign(_, Rvalue::Binary(crate::datastructures::ir::ast::BinOp::Lt, Operand::Copy(c), Operand::Copy(l))) => {
                        Some((root(c.whole_local()?), root(l.whole_local()?)))
                    }
                    _ => None,
                })
                .collect();
            let statements = || blocks.iter().flat_map(|b| &body.blocks[*b].statements);
            let mut reads: BTreeSet<(Local, usize, Option<Local>, Option<Local>)> = BTreeSet::new();
            let mut keys: BTreeSet<(u32, Local)> = BTreeSet::new();
            let mut emptied: BTreeSet<(Local, usize)> = BTreeSet::new();
            for st in statements() {
                let StatementKind::Assign(dest, rv) = &st.kind else { continue };
                if let Some((k, Reach::Bucket)) = reach(rel, &self.fields, body, dest)
                    && self.fields[k].nested
                {
                    emptied.insert((dest.local, k));
                }
                for o in rv.operands() {
                    let (Operand::Copy(p) | Operand::Move(p)) = o else { continue };
                    match reach(rel, &self.fields, body, p) {
                        Some((k, Reach::Element | Reach::Through)) => {
                            reads.insert((p.local, k, bucket_local(p).map(&root), None));
                        }
                        _ => {
                            if let Some((obj, k, b)) = views.get(&p.local) {
                                reads.insert((*obj, *k, *b, Some(p.local)));
                            }
                            // an element of the bucket a link local points to (a bucket parameter): the local stands
                            // for the holder in the facts ([`Indexes::bucket_index`])
                            if matches!(p.projection[..], [Projection::Deref, Projection::Index(_) | Projection::ConstIndex(_), ..]) {
                                let ty = body.locals[p.local.0 as usize].ty;
                                reads.extend(self.flat_indexes_of_link(rel, ty).map(|k| (p.local, k, None, None)));
                            }
                        }
                    }
                }
                if let Rvalue::Binary(crate::datastructures::ir::ast::BinOp::Eq | crate::datastructures::ir::ast::BinOp::Ne, a, b) = rv {
                    for (x, y) in [(a, b), (b, a)] {
                        let (Operand::Copy(px), Operand::Copy(py)) = (x, y) else { continue };
                        let Some(Projection::Field(g)) = px.projection.last() else { continue };
                        if let Some(v) = py.whole_local() {
                            keys.insert((*g, root(v)));
                        }
                    }
                }
            }
            for &(obj, k, bucket, view) in &reads {
                let f = &self.fields[k];
                let index = k as u16;
                let bucket = if f.nested { bucket } else { None };
                if f.nested && bucket.is_none() {
                    continue;
                }
                for &(counter, len) in &bounds {
                    out.push((h, IxFact::Len { obj, index, bucket, len }));
                    for &(key, value) in keys.iter().filter(|(g, _)| f.keys.contains(g)) {
                        out.push((h, IxFact::Scanned { obj, index, bucket, counter, key, value }));
                    }
                }
                if let Some(view) = view {
                    out.push((h, IxFact::View { obj, index, bucket, view }));
                }
                for &(place, ..) in &f.placements {
                    for &(_, value) in keys.iter() {
                        if let Some(bucket) = bucket {
                            out.push((h, IxFact::Placed { obj, index, bucket, place, value }));
                        }
                    }
                }
            }
            for &(obj, k) in &emptied {
                for &(counter, len) in &bounds {
                    out.push((h, IxFact::Len { obj, index: k as u16, bucket: None, len }));
                    out.push((h, IxFact::Cleared { obj, index: k as u16, counter }));
                }
            }
        }
        out.sort();
        out.dedup();
        out
    }

    /// The facts about arrays of owners the loop heads of the body may have: of a search over an array (its length,
    /// the prefix without a key) and of the element at a position that a variable points to.
    fn array_head_facts(&self, rel: &TypeRel, body: &Body, heads: &[bool]) -> Vec<(usize, super::IxFact)> {
        use super::IxFact;
        let mut out = Vec::new();
        if self.arrays.is_empty() {
            return out;
        }
        let root = copy_roots(body);
        let named = |l: &Local| body.locals[l.0 as usize].name.is_some() || (1..=body.arg_count as u32).contains(&l.0);
        let locals: Vec<Local> = (0..body.locals.len() as u32).map(Local).filter(named).collect();
        // (the named locals that stand for the same value as `l`)
        let named_as = |l: Local| -> Vec<Local> { locals.iter().copied().filter(|n| *n == l || root(*n) == root(l)).collect() };
        // the element links of the body: `elem = &*obj.array[pos]`
        let mut at: BTreeSet<(Local, u16, Local, Local)> = BTreeSet::new();
        for st in body.blocks.iter().flat_map(|bb| &bb.statements) {
            let StatementKind::Assign(dest, Rvalue::Link { place, .. }) = &st.kind else { continue };
            let Some(dest) = dest.whole_local() else { continue };
            let Some((a, Some(pos), true)) = reach_array(rel, &self.arrays, body, place) else { continue };
            for obj in named_as(place.local) {
                for p in named_as(pos) {
                    for e in named_as(dest) {
                        at.insert((obj, a as u16, p, e));
                    }
                }
            }
        }
        for (h, _) in heads.iter().enumerate().filter(|(_, h)| **h) {
            out.extend(at.iter().map(|&(obj, array, pos, elem)| (h, IxFact::ArrAt { obj, array, pos, elem })));
            let blocks = super::through::loop_blocks(body, &[], h);
            let statements = || blocks.iter().flat_map(|b| &body.blocks[*b].statements);
            let bounds: Vec<(Local, Local)> = statements()
                .filter_map(|st| match &st.kind {
                    StatementKind::Assign(_, Rvalue::Binary(crate::datastructures::ir::ast::BinOp::Lt, Operand::Copy(c), Operand::Copy(l))) => {
                        Some((c.whole_local()?, l.whole_local()?))
                    }
                    _ => None,
                })
                .collect();
            let mut reads: BTreeSet<(Local, usize)> = BTreeSet::new();
            let mut keys: BTreeSet<(u32, Local)> = BTreeSet::new();
            for st in statements() {
                let StatementKind::Assign(_, rv) = &st.kind else { continue };
                for o in rv.operands() {
                    let (Operand::Copy(p) | Operand::Move(p)) = o else { continue };
                    if let Some((a, Some(_), _)) = reach_array(rel, &self.arrays, body, p) {
                        reads.insert((p.local, a));
                    }
                }
                if let Rvalue::Binary(crate::datastructures::ir::ast::BinOp::Eq | crate::datastructures::ir::ast::BinOp::Ne, x, y) = rv {
                    for (x, y) in [(x, y), (y, x)] {
                        let (Operand::Copy(px), Operand::Copy(py)) = (x, y) else { continue };
                        let Some(Projection::Field(g)) = px.projection.last() else { continue };
                        if let Some(v) = py.whole_local() {
                            keys.insert((*g, v));
                        }
                    }
                }
            }
            for &(obj, a) in &reads {
                let array = a as u16;
                for &(counter, len) in &bounds {
                    for obj in named_as(obj) {
                        for len in [len].into_iter().chain(named_as(len)) {
                            out.push((h, IxFact::ArrLen { obj, array, len }));
                        }
                        for &(key, value) in keys.iter().filter(|(g, _)| self.arrays[a].keys.contains(g)) {
                            for value in [value].into_iter().chain(named_as(value)) {
                                out.push((h, IxFact::ArrScanned { obj, array, counter, key, value }));
                            }
                        }
                    }
                }
            }
        }
        out
    }

    /// The facts about single objects the loop heads of the body may have: a variable's object has a key equal to a
    /// scalar variable that the body compares with that key somewhere (a search found the object by it), or an
    /// empty (flat) index that the body pops elements from.
    fn object_head_facts(&self, rel: &TypeRel, body: &Body, heads: &[bool]) -> Vec<(usize, super::IxFact)> {
        use super::IxFact;
        let root = copy_roots(body);
        let named = |l: &Local| body.locals[l.0 as usize].name.is_some() || (1..=body.arg_count as u32).contains(&l.0);
        let locals: Vec<Local> = (0..body.locals.len() as u32).map(Local).filter(named).collect();
        // `(key field, scalar)` compared somewhere, and `(holder, index field)` popped from
        let mut compared: BTreeSet<(u32, Local)> = BTreeSet::new();
        let mut popped: BTreeSet<(Local, usize)> = BTreeSet::new();
        for bb in &body.blocks {
            for st in &bb.statements {
                if let StatementKind::Assign(_, Rvalue::Binary(crate::datastructures::ir::ast::BinOp::Eq | crate::datastructures::ir::ast::BinOp::Ne, x, y)) = &st.kind {
                    for (x, y) in [(x, y), (y, x)] {
                        let (Operand::Copy(px), Operand::Copy(py)) = (x, y) else { continue };
                        if let (Some(Projection::Field(g)), Some(v)) = (px.projection.last(), py.whole_local()) {
                            compared.insert((*g, root(v)));
                        }
                    }
                }
            }
            if let TerminatorKind::Call { callee: Callee::Intrinsic { kind: Intrinsic::Pop, .. }, args, .. } = &bb.terminator.kind
                && let Some(Operand::Copy(p) | Operand::Move(p)) = args.first()
                && let Some((k, Reach::Bucket)) = reach(rel, &self.fields, body, p)
            {
                popped.insert((root(p.local), k));
            }
        }
        let mut facts = Vec::new();
        for &obj in &locals {
            let ty = body.locals[obj.0 as usize].ty;
            let Some(strukt) = super::pointee(rel, ty).filter(|_| rel.is_linkish(ty)) else { continue };
            for &key in self.keys_of(strukt) {
                let key_ty = field_ty(rel, strukt, key);
                let values = locals.iter().filter(|v| Some(body.locals[v.0 as usize].ty) == key_ty && compared.contains(&(key, root(**v))));
                facts.extend(values.map(|value| IxFact::KeyIs { obj, key, value: *value }));
            }
            let emptied = popped.iter().filter(|(o, k)| *o == root(obj) && self.fields[*k].field.strukt == strukt && !self.fields[*k].nested);
            facts.extend(emptied.map(|(_, k)| IxFact::Empty { obj, index: *k as u16 }));
        }
        heads.iter().enumerate().filter(|(_, h)| **h).flat_map(|(h, _)| facts.iter().map(move |f| (h, *f))).collect()
    }

    /// Whether the body computes its scalar result from its scalar parameters and the lengths of fixed outer arrays
    /// of index fields only: no write but to its own locals, no call, nothing read through a pointer but such a
    /// length.
    fn is_stable(&self, rel: &TypeRel, body: &Body) -> bool {
        let scalar = |t: TyId| matches!(rel.kind(t), TyKind::Int(_) | TyKind::Char | TyKind::Bool);
        let params_ok = (1..=body.arg_count).all(|i| {
            let t = body.locals[i].ty;
            scalar(t) || matches!(rel.kind(t), TyKind::Link { .. })
        });
        if !scalar(body.locals[0].ty) || !params_ok || body.arg_count == 0 {
            return false;
        }
        let local_operand = |o: &Operand| match o {
            Operand::Const(_) => true,
            Operand::Copy(p) | Operand::Move(p) => p.projection.is_empty() && p.global.is_none() && scalar(body.locals[p.local.0 as usize].ty),
        };
        let fixed_len = |p: &Place| {
            let [Projection::Deref, Projection::Field(i)] = p.projection[..] else { return false };
            let Some(strukt) = super::pointee(rel, body.locals[p.local.0 as usize].ty) else { return false };
            (1..=body.arg_count).contains(&(p.local.0 as usize))
                && self.of_field(FieldRef { strukt, field: i }).is_some_and(|k| self.fields[k].outer_fixed)
        };
        body.blocks.iter().all(|bb| {
            let statements = bb.statements.iter().all(|st| match &st.kind {
                StatementKind::Assign(dest, rv) if dest.projection.is_empty() && dest.global.is_none() => match rv {
                    Rvalue::Use(o) | Rvalue::Cast(o, _) | Rvalue::Unary(_, o) => local_operand(o),
                    Rvalue::Binary(_, a, b) | Rvalue::UncheckedBinary(_, a, b) | Rvalue::Overflows(_, a, b) => {
                        local_operand(a) && local_operand(b)
                    }
                    Rvalue::Len(p) => fixed_len(p),
                    _ => false,
                },
                StatementKind::DestroyGroup { places, check: None, partial } => {
                    partial.is_empty() && places.iter().all(|p| p.projection.is_empty() && p.global.is_none())
                }
                StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Rt(_) | StatementKind::Nop => true,
                _ => false,
            });
            let terminator = !matches!(bb.terminator.kind, TerminatorKind::Call { .. });
            statements && terminator
        })
    }

    /// The stable functions that may place a key of the index field `k` into a bucket: a link parameter to the
    /// holder's struct and an integer parameter of the type of a key; the result is a `usize`.
    fn placements(&self, rel: &TypeRel, bodies: &FxHashMap<DefId, Body>, k: usize) -> Vec<(DefId, usize, usize)> {
        let f = &self.fields[k];
        if !f.nested || !f.outer_fixed || f.keys.is_empty() {
            return Vec::new();
        }
        let key_types: BTreeSet<TyId> = f.keys.iter().filter_map(|g| field_ty(rel, f.target, *g)).collect();
        let mut out = Vec::new();
        for d in &self.stable {
            let body = &bodies[d];
            if !matches!(rel.kind(body.locals[0].ty), TyKind::Int(_)) {
                continue;
            }
            let params = 1..=body.arg_count;
            let holders = params.clone().filter(|i| super::pointee(rel, body.locals[*i].ty) == Some(f.field.strukt));
            for h in holders {
                for key in params.clone().filter(|i| key_types.contains(&body.locals[*i].ty)) {
                    out.push((*d, h - 1, key - 1));
                }
            }
        }
        out
    }
}

/// The local of the bucket position of a place that reaches a bucket or an element of a nested index (the first
/// index projection behind the field), if it is a local.
fn bucket_local(place: &Place) -> Option<Local> {
    place.projection.iter().find_map(|p| match p {
        Projection::Index(l) => Some(*l),
        _ => None,
    })
}

/// For every local, the local it stands for: following assignments `x = copy y` of locals that are assigned only
/// so (once).
fn copy_roots(body: &Body) -> impl Fn(Local) -> Local + '_ {
    let mut assigned: FxHashMap<Local, Vec<Option<Local>>> = FxHashMap::default();
    for bb in &body.blocks {
        for st in &bb.statements {
            if let StatementKind::Assign(dest, rv) = &st.kind
                && let Some(d) = dest.whole_local()
            {
                let from = match rv {
                    Rvalue::Use(Operand::Copy(p)) => p.whole_local(),
                    _ => None,
                };
                assigned.entry(d).or_default().push(from);
            }
        }
        if let TerminatorKind::Call { destination, .. } = &bb.terminator.kind
            && let Some(d) = destination.whole_local()
        {
            assigned.entry(d).or_default().push(None);
        }
    }
    move |mut l: Local| {
        for _ in 0..8 {
            match assigned.get(&l).map(Vec::as_slice) {
                Some([Some(from)]) if *from != l => l = *from,
                _ => break,
            }
        }
        l
    }
}


/// `Some((T, nested))` if the type is `[&T]` / `[&mut T]` (`nested == false`) or `[[&T]]` / `[[&mut T]]` with a
/// struct `T`.
pub(super) fn index_shape(rel: &TypeRel, ty: TyId) -> Option<(TyId, bool)> {
    let TyKind::Buffer(elem) = rel.kind(ty) else { return None };
    let link_target = |t: TyId| match rel.kind(t) {
        TyKind::Link { target, .. } if matches!(rel.kind(*target), TyKind::Struct { .. }) => Some(*target),
        _ => None,
    };
    match rel.kind(*elem) {
        TyKind::Buffer(inner) => link_target(*inner).map(|t| (t, true)),
        _ => link_target(*elem).map(|t| (t, false)),
    }
}

/// `Some(T)` if the type is `[[*mut T]]` with a struct `T`: the storage of an owning index ([`IndexField::owning`]).
pub(super) fn owning_shape(rel: &TypeRel, ty: TyId) -> Option<TyId> {
    let TyKind::Buffer(elem) = rel.kind(ty) else { return None };
    super::owner_array(rel, *elem).map(|(_, target)| target)
}

/// The struct an index field of type `ty` links to or owns.
pub(super) fn indexed_struct(rel: &TypeRel, ty: TyId) -> Option<TyId> {
    index_shape(rel, ty).map(|(t, _)| t).or_else(|| owning_shape(rel, ty))
}

/// The instances of `std.prelude::buffer_swap_remove` among the bodies.
fn swap_remove_instances(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> BTreeSet<DefId> {
    let program = rel.tcx.program;
    let is_it = |g: DefId| program.def(g).name == "buffer_swap_remove" && Some(program.def(g).module) == program.prelude;
    bodies.keys().copied().filter(|d| rel.tcx.typed.generic_of.get(d).is_some_and(|g| is_it(*g))).collect()
}

/// The integer fields of `target` that only the construction of an object writes: no statement assigns, moves out
/// of or takes a mutable link of them, nor of a field that stores a whole `target` inside it, no write through a
/// pointer or to an element may reach them, no raw pointer is made of a pointer to storage of their type or cast to
/// it, and no raw pointer reaches a `target`. `writes`: what the bodies of the program write ([`KeyWrites::of`]).
fn keys(rel: &TypeRel, writes: &KeyWrites, target: TyId) -> Vec<u32> {
    let ty_of = |g: u32| field_ty(rel, target, g);
    // (storage that holds a whole `target`)
    let holds_target = |t: TyId| t == target || rel.inline_in(target, t);
    let storage = || writes.storage.iter().flatten();
    let stores_target = |f: &FieldRef| field_ty(rel, f.strukt, f.field).is_none_or(holds_target);
    let cleared = writes.unknown_cast
        || writes.fields.iter().any(stores_target)
        || writes.storage.contains(&None)
        || storage().any(|t| holds_target(*t))
        || writes.whole.iter().any(|t| t.is_none_or(holds_target))
        || writes.raw.iter().any(|t| holds_target(*t));
    if cleared {
        return Vec::new();
    }
    let integer = |g: &u32| ty_of(*g).is_some_and(|t| matches!(rel.kind(t), TyKind::Int(_) | TyKind::Char));
    let named = |g: &u32| writes.fields.contains(&FieldRef { strukt: target, field: *g });
    // (storage of a key's type may be a key)
    let reached = |g: &u32| storage().any(|t| ty_of(*g) == Some(*t));
    (0..field_count(rel, target)).filter(integer).filter(|g| !named(g) && !reached(g)).collect()
}

/// What the bodies of the program write in ways that may reach the key fields of some struct ([`keys`]), collected
/// in one pass for all structs: a key is a field none of these reaches.
#[derive(Debug, Default)]
struct KeyWrites {
    /// the struct fields that a statement writes by name: assigns, moves out of, takes a mutable link of
    fields: BTreeSet<FieldRef>,
    /// the types of storage that may be written without naming a field (`None`: not known): written through a
    /// pointer or as an element, or the pointee of a pointer converted to a raw pointer or of the raw pointer
    storage: BTreeSet<Option<TyId>>,
    /// a raw pointer is made of a value of unknown type: it may be written through as any type
    unknown_cast: bool,
    /// the types that an intrinsic (`swap`, `replace`, ...) writes as a whole through a mutable link (`None`: an
    /// argument of unknown type)
    whole: BTreeSet<Option<TyId>>,
    /// the targets of the raw pointers that locals hold
    raw: BTreeSet<TyId>,
}

impl KeyWrites {
    /// The writes of all bodies.
    fn of(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> KeyWrites {
        let mut out = KeyWrites::default();
        for body in bodies.values() {
            out.body(rel, body);
        }
        out
    }

    /// Records the writes of one body.
    fn body(&mut self, rel: &TypeRel, body: &Body) {
        let locals = &body.locals;
        for bb in &body.blocks {
            for st in &bb.statements {
                match &st.kind {
                    StatementKind::Assign(dest, rv) => {
                        self.written(rel, locals, dest);
                        // a mutable link to a key, or to scalar storage that may be one (a link to a whole object
                        // is no write: what is written through it names the field, or is a write of the whole
                        // object at its own statement)
                        if let Rvalue::Link { mutable: true, place } | Rvalue::RawAddr { place, .. } = rv
                            && rel.place_ty(locals, place).is_none_or(|t| !matches!(rel.kind(t), TyKind::Struct { .. }))
                        {
                            self.written(rel, locals, place);
                        }
                        if let Rvalue::Cast(o, to) = rv
                            && matches!(rel.kind(*to), TyKind::Raw { .. })
                        {
                            self.raw_cast(rel, o.place().map(|p| rel.place_ty(locals, p)), *to);
                        }
                    }
                    StatementKind::SetNone(p) => self.written(rel, locals, p),
                    _ => {}
                }
            }
            if let TerminatorKind::Call { destination, callee, args, .. } = &bb.terminator.kind {
                self.written(rel, locals, destination);
                // `swap` and `replace` write a whole object through a link without naming its fields
                let written = match callee {
                    Callee::Intrinsic { kind: Intrinsic::Replace, .. } => &args[..args.len().min(1)],
                    Callee::Intrinsic { kind: Intrinsic::Push | Intrinsic::Pop | Intrinsic::Len | Intrinsic::Println | Intrinsic::Print, .. } => &[],
                    Callee::Intrinsic { .. } => &args[..],
                    _ => &[],
                };
                for p in written.iter().filter_map(Operand::place) {
                    match rel.place_ty(locals, p).map(|t| rel.kind(t)) {
                        None => {
                            self.whole.insert(None);
                        }
                        Some(TyKind::Link { target, mutable: true, .. }) => {
                            self.whole.insert(Some(*target));
                        }
                        Some(_) => {}
                    }
                }
            }
        }
        for l in locals {
            if let TyKind::Raw { target, .. } = rel.kind(l.ty) {
                self.raw.insert(*target);
            }
        }
    }

    /// A write to `p`: of a field by name, or of storage that may hold one.
    fn written(&mut self, rel: &TypeRel, locals: &[LocalDecl], p: &Place) {
        match written(rel, locals, p) {
            Written::Field(f) => {
                self.fields.insert(f);
            }
            Written::Local => {}
            Written::Target(t) | Written::Element(t) => {
                self.storage.insert(t);
            }
        }
    }

    /// A cast to the raw pointer type `to` of a value of type `from` (`None` for a constant, `Some(None)` if not
    /// known): a raw pointer may be written through as another type than it was made of, and a write through it
    /// names no field, so it counts as a write to storage of the type the converted pointer points to (a shared
    /// link included: `&v.id as #i64 as #mut u8`) and of the type it points to after the cast.
    fn raw_cast(&mut self, rel: &TypeRel, from: Option<Option<TyId>>, to: TyId) {
        let pointee = |t: TyId| match rel.kind(t) {
            TyKind::Link { target, .. } | TyKind::Raw { target, .. } | TyKind::Slice { elem: target, .. } => Some(*target),
            _ => None,
        };
        match from {
            Some(Some(t)) => self.storage.extend(pointee(t).map(Some)),
            Some(None) => self.unknown_cast = true,
            None => {}
        }
        self.storage.extend(pointee(to).map(Some));
    }
}

/// How a place reaches an index field: the place of the holder's field, then what follows it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Reach {
    /// the whole array of the field
    Whole,
    /// a bucket of a nested index (or the whole array of a flat one)
    Bucket,
    /// an element (a link)
    Element,
    /// the object an element links to, or a part of it: an ordinary place of the program
    Through,
    /// something else (never a recognised form)
    Other,
}

/// The index field (by position in `fields`) a place reaches, and what it reaches.
fn reach(rel: &TypeRel, fields: &[IndexField], body: &Body, place: &Place) -> Option<(usize, Reach)> {
    let tcx = rel.tcx;
    let mut ty = PTy::Ty(tcx.base_ty(&body.locals, place));
    let mut at: Option<(usize, Reach)> = None;
    for p in &place.projection {
        if let Some((k, r)) = at {
            let nested = fields[k].nested;
            at = Some((k, match (r, p) {
                (Reach::Whole, Projection::Deref) => Reach::Whole,
                (Reach::Whole, Projection::Index(_) | Projection::ConstIndex(_)) if nested => Reach::Bucket,
                (Reach::Whole, Projection::Index(_) | Projection::ConstIndex(_)) => Reach::Element,
                (Reach::Bucket, Projection::Deref) => Reach::Bucket,
                (Reach::Bucket, Projection::Index(_) | Projection::ConstIndex(_)) => Reach::Element,
                (Reach::Element | Reach::Through, _) => Reach::Through,
                _ => Reach::Other,
            }));
        } else if let (Projection::Field(i), PTy::Ty(t)) = (p, ty)
            && let Some(strukt) = struct_behind(rel, t)
            && let Some(k) = fields.iter().position(|f| f.field == FieldRef { strukt, field: *i })
        {
            at = Some((k, Reach::Whole));
        }
        ty = tcx.project_ty(ty, p);
    }
    // the whole array of a flat index is its one bucket
    at.map(|(k, r)| (k, if r == Reach::Whole && !fields[k].nested { Reach::Bucket } else { r }))
}

/// The array field (by position in `arrays`) a place reaches, the position local if the place reaches an element
/// (or a place through it), and whether the place goes through the element's target (`*obj.array[pos]`, or a part).
fn reach_array(rel: &TypeRel, arrays: &[ArrayField], body: &Body, place: &Place) -> Option<(usize, Option<Local>, bool)> {
    let tcx = rel.tcx;
    let mut ty = PTy::Ty(tcx.base_ty(&body.locals, place));
    let mut at: Option<(usize, Option<Local>, bool)> = None;
    for p in &place.projection {
        match (at, p) {
            (Some((a, None, _)), Projection::Index(l)) => at = Some((a, Some(*l), false)),
            (Some((_, None, _)), Projection::Deref) => {}
            (Some((_, None, _)), _) => return None,
            (Some((a, Some(l), _)), _) => at = Some((a, Some(l), true)),
            (None, Projection::Field(i)) => {
                if let PTy::Ty(t) = ty
                    && let Some(strukt) = struct_behind(rel, t)
                    && let Some(a) = arrays.iter().position(|x| x.field == FieldRef { strukt, field: *i })
                {
                    at = Some((a, None, false));
                }
            }
            (None, _) => {}
        }
        ty = tcx.project_ty(ty, p);
    }
    at
}

/// The check of one target's index fields over the program ([`Indexes::of`]).
struct Check<'a, 'r> {
    rel: &'r TypeRel<'r>,
    bodies: &'a FxHashMap<DefId, Body>,
    swap_remove: &'a BTreeSet<DefId>,
    fields: &'a mut Vec<IndexField>,
    /// the functions that are called from outside the bodies ([`super::entries`]; `None`: any may be)
    entries: Option<&'a BTreeSet<DefId>>,
    /// the positions (from 1) of the bucket parameters of each function ([`Check::bucket_params`])
    bucket_params: FxHashMap<DefId, BTreeSet<usize>>,
    ok: bool,
}

impl Check<'_, '_> {
    /// Refuses the fields; the reason is traced.
    fn reject(&mut self, why: &str, body: Option<&Body>) {
        if super::trace().is_some() && self.ok {
            let names: Vec<String> = self.fields.iter().map(|f| format!("{}.{}", self.rel.name(f.field.strukt), super::field_name(self.rel, f.field))).collect();
            let at = body.map_or(String::new(), |b| format!(" in {}", self.rel.tcx.program.def(b.owner).name));
            eprintln!("index fields {names:?} refused: {why}{at}");
        }
        self.ok = false;
    }

    /// Whether the type is a link to one flat array of links to the target (a bucket of a nested index, or the
    /// array of a flat one): the type of a *bucket parameter*, which every call passes a link to a bucket.
    fn is_bucket_link(&self, t: TyId) -> bool {
        let rel = self.rel;
        let TyKind::Link { target, .. } = rel.kind(t) else { return false };
        self.storage().contains(target) && index_shape(rel, *target) == Some((self.fields[0].target, false))
    }

    /// The bucket parameters of every body (by position, from 1), if the function is called by the bodies only.
    fn bucket_params(&self) -> FxHashMap<DefId, BTreeSet<usize>> {
        let mut out = FxHashMap::default();
        for (d, body) in self.bodies {
            let params: BTreeSet<usize> = (1..=body.arg_count).filter(|i| self.is_bucket_link(body.locals[*i].ty)).collect();
            if !params.is_empty() {
                out.insert(*d, params);
            }
        }
        out
    }

    /// The array types of the index storage of the target: `[&T]`-like inner arrays and `[[&T]]`-like outer ones.
    fn storage(&self) -> BTreeSet<TyId> {
        let mut out = BTreeSet::new();
        for f in self.fields.iter() {
            let Some(ty) = field_ty(self.rel, f.field.strukt, f.field.field) else { continue };
            out.insert(ty);
            // (the inner arrays of a nested index; those of a flat one are its links)
            if let TyKind::Buffer(inner) = self.rel.kind(ty)
                && f.nested
            {
                out.insert(*inner);
            }
        }
        out
    }

    fn program(&mut self) {
        let rel = self.rel;
        // no value of index storage outside the index fields: no other field, payload, tuple, array or global
        // holds such an array (an array of links of other types makes the target wild in [`super::LinkClasses`])
        for t in super::scan::types(rel, self.bodies) {
            let ok = match rel.kind(t) {
                TyKind::Struct { .. } => (0..field_count(rel, t)).all(|i| {
                    let is_index = self.fields.iter().any(|f| f.field == FieldRef { strukt: t, field: i });
                    is_index || field_ty(rel, t, i).is_none_or(|ft| !self.holds_storage(ft))
                }),
                TyKind::Enum { def, .. } => {
                    let variants = rel.tcx.typed.enums.get(def).map_or(&[][..], |e| &e.variants);
                    variants.iter().flat_map(|v| &v.fields).all(|x| !self.holds_storage(*x))
                }
                // (a slice of buckets)
                TyKind::Slice { elem, .. } => !self.holds_storage(*elem),
                TyKind::Owner { target, .. } => !self.holds_storage(*target),
                _ => true,
            };
            if !ok {
                return self.reject(&format!("index storage is held outside an index field, in {} {:?}", rel.name(t), rel.kind(t)), None);
            }
        }
        if rel.tcx.typed.statics.values().any(|(ty, _)| self.holds_storage(*ty)) {
            return self.reject("a global holds index storage", None);
        }
        self.bucket_params = self.bucket_params();
        let defs: Vec<DefId> = self.bodies.keys().copied().filter(|d| !self.swap_remove.contains(d)).collect();
        for d in defs {
            self.body(&self.bodies[&d]);
            if !self.ok {
                return;
            }
        }
    }

    /// Whether a value of the type holds index storage: it is such an array, or an optional, tuple, array, owner or
    /// result that holds one. (A struct is judged by its own fields.)
    fn holds_storage(&self, t: TyId) -> bool {
        let rel = self.rel;
        if self.storage().contains(&t) {
            return true;
        }
        match rel.kind(t) {
            TyKind::Buffer(e) => self.holds_storage(*e),
            TyKind::Owner { target, .. } => self.holds_storage(*target),
            TyKind::Optional(x) | TyKind::Array { elem: x, .. } | TyKind::Future(x) | TyKind::Sync { inner: x, .. } => self.holds_storage(*x),
            TyKind::Tuple(xs) => xs.iter().any(|x| self.holds_storage(*x)),
            TyKind::Result { ok, err } => self.holds_storage(*ok) || self.holds_storage(*err),
            _ => false,
        }
    }

    /// Whether a local of the type holds index storage, a link to it, or a slice of links to the target: the
    /// locals the window check follows in particular ([`LocalKind`]).
    fn special_ty(&self, t: TyId) -> bool {
        let rel = self.rel;
        let target = self.fields[0].target;
        match rel.kind(t) {
            TyKind::Link { target: x, .. } => self.holds_storage(*x),
            TyKind::Slice { elem, .. } => {
                self.holds_storage(*elem) || matches!(rel.kind(*elem), TyKind::Link { target: x, .. } if *x == target)
            }
            TyKind::Optional(x) => self.special_ty(*x),
            _ => self.holds_storage(t),
        }
    }

    fn reach(&self, body: &Body, place: &Place) -> Option<(usize, Reach)> {
        reach(self.rel, self.fields, body, place)
    }

    /// The locals of the body whose type is index storage, or a slice or a link of it ([`Check::special_ty`]).
    fn special(&self, body: &Body) -> BTreeSet<Local> {
        (0..body.locals.len() as u32).map(Local).filter(|l| self.special_ty(body.locals[l.0 as usize].ty)).collect()
    }

    /// The flat arrays of links in variables that links are pushed into (*bags*: a queue of objects to visit). A bag
    /// is new, takes pushes of links, is read element by element, and is destroyed with its variable; it is never
    /// moved, so its links stay links held by a variable of the function.
    fn bags(&self, body: &Body, special: &BTreeSet<Local>) -> BTreeSet<Local> {
        let flat = |l: Local| index_shape(self.rel, body.locals[l.0 as usize].ty) == Some((self.fields[0].target, false));
        let empty_array = |o: &Operand| matches!(o, Operand::Move(p) if p.whole_local().is_some_and(|l| special.contains(&l)));
        body.blocks
            .iter()
            .filter_map(|bb| match &bb.terminator.kind {
                TerminatorKind::Call { callee: Callee::Intrinsic { kind: Intrinsic::Push, .. }, args, .. } => match (args.first(), args.get(1)) {
                    (Some(Operand::Copy(p) | Operand::Move(p)), Some(v)) if !empty_array(v) => {
                        p.whole_local().filter(|l| special.contains(l) && flat(*l))
                    }
                    _ => None,
                },
                _ => None,
            })
            .collect()
    }

    fn body(&mut self, body: &Body) {
        let rel = self.rel;
        let special = self.special(body);
        // (a parameter or result of such a type: what callers pass is not followed — but for a bucket parameter of a
        // function that only the bodies call, each of which passes a link to a bucket, [`Check::call`])
        let params = self.bucket_params.get(&body.owner).cloned().unwrap_or_default();
        if special.iter().any(|l| l.0 == 0 || ((l.0 as usize) <= body.arg_count && !params.contains(&(l.0 as usize)))) {
            return self.reject("a parameter or the result holds index storage", Some(body));
        }
        if !params.is_empty() && self.entries.is_none_or(|e| e.contains(&body.owner)) {
            return self.reject("a function with a bucket parameter may be called from outside the program", Some(body));
        }
        // what each special local is, from its assignments
        let mut kinds: FxHashMap<Local, LocalKind> = params.iter().map(|i| (Local(*i as u32), LocalKind::Taken)).collect();
        // (a flat array in a variable that links are pushed into is a bag)
        let bags = self.bags(body, &special);
        let note = |kinds: &mut FxHashMap<Local, LocalKind>, l: Local, k: LocalKind, ok: &mut bool| match kinds.insert(l, k) {
            Some(old) if old != k => *ok = false,
            _ => {}
        };
        let mut ok = true;
        for bb in &body.blocks {
            for (i, st) in bb.statements.iter().enumerate() {
                let StatementKind::Assign(dest, rv) = &st.kind else { continue };
                let Some(l) = dest.whole_local().filter(|l| special.contains(l)) else { continue };
                let kind = match rv {
                    Rvalue::NewBuffer if bags.contains(&l) => LocalKind::Bag,
                    Rvalue::NewBuffer => LocalKind::Empty,
                    Rvalue::Use(Operand::Move(p)) if p.whole_local().is_some() => LocalKind::Empty,
                    Rvalue::Use(Operand::Move(p)) if self.reach(body, p).is_some_and(|(_, r)| matches!(r, Reach::Whole | Reach::Bucket)) => {
                        // a bucket (or the whole array) moved out to be destroyed right away
                        let next = bb.statements.get(i + 1).map(|s| &s.kind);
                        let destroyed = matches!(next, Some(StatementKind::DestroyGroup { places, .. }) if places.len() == 1 && places[0].whole_local() == Some(l))
                            || matches!(next, Some(StatementKind::Drop(p)) if p.whole_local() == Some(l));
                        if !destroyed {
                            ok = false;
                        }
                        LocalKind::Dropped
                    }
                    Rvalue::SliceOf { mutable: false, place, .. } if self.reach(body, place).is_some_and(|(_, r)| r == Reach::Bucket) => LocalKind::Slice,
                    Rvalue::Link { place, .. } if self.reach(body, place).is_some_and(|(_, r)| r == Reach::Bucket) => LocalKind::Taken,
                    // a link to the bucket a bucket parameter or a taken link points to
                    Rvalue::Use(Operand::Copy(p) | Operand::Move(p)) if p.whole_local().is_some_and(|q| kinds.get(&q) == Some(&LocalKind::Taken)) => {
                        LocalKind::Taken
                    }
                    Rvalue::Link { place, .. } if place.projection[..] == [Projection::Deref] && kinds.get(&place.local) == Some(&LocalKind::Taken) => {
                        LocalKind::Taken
                    }
                    _ => {
                        if super::trace().is_some() {
                            eprintln!("index storage in {l:?} = {rv:?}");
                        }
                        ok = false;
                        LocalKind::Empty
                    }
                };
                note(&mut kinds, l, kind, &mut ok);
            }
            if let TerminatorKind::Call { destination, .. } = &bb.terminator.kind
                && special.contains(&destination.local)
            {
                ok = false;
            }
        }
        if !ok || special.iter().any(|l| !kinds.contains_key(l)) {
            return self.reject("a variable holds index storage of an unknown kind", Some(body));
        }
        // (the buckets of an owning index are not lent, sliced or moved out: their owners stay where they are
        // followed)
        if self.owning() && kinds.values().any(|k| !matches!(k, LocalKind::Empty)) {
            return self.reject("a variable holds a link to, a slice of or a bucket of an owning index", Some(body));
        }
        let replacing = self.replacements(body);
        // (a local that is moved into an empty one is empty too)
        let moved_in = body.blocks.iter().flat_map(|bb| &bb.statements).filter_map(|st| match &st.kind {
            StatementKind::Assign(dest, Rvalue::Use(Operand::Move(p))) => Some((dest.whole_local()?, p.whole_local()?)),
            _ => None,
        });
        if moved_in.filter(|(d, _)| kinds.get(d) == Some(&LocalKind::Empty)).any(|(_, src)| kinds.get(&src) != Some(&LocalKind::Empty)) {
            return self.reject("an array with links is moved into an empty one", Some(body));
        }
        // every use of a special local and of a place that reaches an index field
        for (b, bb) in body.blocks.iter().enumerate() {
            for (i, st) in bb.statements.iter().enumerate() {
                match &st.kind {
                    StatementKind::Assign(..) if replacing.contains(&(b, i)) => {}
                    StatementKind::Assign(dest, rv) => {
                        if !self.assignment(body, &kinds, dest, rv) {
                            return self.reject(&format!("an assignment to {dest:?} that is no recognised form: {rv:?}"), Some(body));
                        }
                    }
                    StatementKind::SetNone(p) | StatementKind::Drop(p) => {
                        if self.reach(body, p).is_some_and(|(_, r)| r != Reach::Through) || matches!(st.kind, StatementKind::SetNone(_)) && kinds.contains_key(&p.local) {
                            return self.reject("index storage is dropped", Some(body));
                        }
                    }
                    StatementKind::DestroyGroup { places, .. }
                        if places.iter().any(|p| self.reach(body, p).is_some_and(|(_, r)| r != Reach::Through)) =>
                    {
                        return self.reject("index storage is destroyed", Some(body));
                    }
                    _ => {}
                }
            }
            match &bb.terminator.kind {
                TerminatorKind::Call { callee, args, destination, .. } => {
                    if !self.call(body, &kinds, callee, args, destination) {
                        return self.reject(&format!("a call that is no recognised form: {callee:?} {args:?}"), Some(body));
                    }
                }
                TerminatorKind::If { cond: o, .. } | TerminatorKind::Switch { value: o, .. } if !self.read(body, &kinds, o) => {
                    return self.reject("a branch on index storage", Some(body));
                }
                _ => {}
            }
        }
        let _ = rel;
    }

    /// Whether the index fields of this target own their elements ([`IndexField::owning`]).
    fn owning(&self) -> bool {
        self.fields.iter().any(|f| f.owning)
    }

    /// The statements (block, position) of the replacements of elements of an owning index: the element is moved
    /// into a variable that is destroyed by the next statement, and the same place is assigned a moved variable
    /// later in the block, with only storage markers and runtime checks between (`_e = move h.f[b][i]; DestroyGroup([_e]);
    /// StorageDead(_e); h.f[b][i] = move _n`): the two assignments. (The positions are locals, which nothing
    /// between assigns.)
    fn replacements(&self, body: &Body) -> FxHashSet<(usize, usize)> {
        let mut out = FxHashSet::default();
        if !self.owning() {
            return out;
        }
        for (b, bb) in body.blocks.iter().enumerate() {
            let sts = &bb.statements;
            for i in 0..sts.len() {
                let StatementKind::Assign(dest, Rvalue::Use(Operand::Move(elem))) = &sts[i].kind else { continue };
                let Some(l) = dest.whole_local() else { continue };
                if self.reach(body, elem).map(|(_, r)| r) != Some(Reach::Element) {
                    continue;
                }
                let destroyed = matches!(sts.get(i + 1).map(|s| &s.kind),
                    Some(StatementKind::DestroyGroup { places, partial, .. }) if partial.is_empty() && places.len() == 1 && places[0].whole_local() == Some(l));
                if !destroyed {
                    continue;
                }
                let markers = |k: &StatementKind| {
                    matches!(k, StatementKind::StorageDead(_) | StatementKind::StorageLive(_) | StatementKind::Nop | StatementKind::Rt(_))
                };
                let Some(j) = (i + 2..sts.len()).find(|j| !markers(&sts[*j].kind)) else { continue };
                if matches!(&sts[j].kind, StatementKind::Assign(d, Rvalue::Use(Operand::Move(q))) if d == elem && q.whole_local().is_some()) {
                    out.insert((b, i));
                    out.insert((b, j));
                }
            }
        }
        out
    }

    /// Whether an operand that is read (not as part of a recognised form) is allowed: a copy of an element, a place
    /// through an element, or no index storage at all.
    fn read(&self, body: &Body, kinds: &FxHashMap<Local, LocalKind>, o: &Operand) -> bool {
        let (Operand::Copy(p) | Operand::Move(p)) = o else { return true };
        let moved = matches!(o, Operand::Move(_));
        match self.reach(body, p) {
            Some((_, Reach::Through)) => true,
            Some((_, Reach::Element)) => !moved,
            Some(_) => false,
            None => match kinds.get(&p.local) {
                // an element of a slice, or a place through it
                Some(LocalKind::Slice | LocalKind::Bag) => {
                    let elem = matches!(p.projection.first(), Some(Projection::Index(_) | Projection::ConstIndex(_)));
                    elem && (!moved || p.projection.len() > 1)
                }
                // an element of the bucket a bucket parameter or a taken link points to, or a place through it
                Some(LocalKind::Taken) => {
                    let elem = matches!(p.projection[..], [Projection::Deref, Projection::Index(_) | Projection::ConstIndex(_), ..]);
                    elem && (!moved || p.projection.len() > 2)
                }
                Some(_) => false,
                None => true,
            },
        }
    }

    /// Whether an assignment is one of the recognised forms, or does not touch index storage.
    fn assignment(&self, body: &Body, kinds: &FxHashMap<Local, LocalKind>, dest: &Place, rv: &Rvalue) -> bool {
        let dest_reach = self.reach(body, dest);
        let special_dest = dest.whole_local().is_some_and(|l| kinds.contains_key(&l));
        // (a write through a local that holds a slice or a link of index storage)
        if dest_reach.is_none() && kinds.contains_key(&dest.local) && !special_dest {
            return false;
        }
        match dest_reach {
            None | Some((_, Reach::Through)) => {}
            // a bucket (or a flat index) replaced by an empty array; a nested index replaced only at construction
            Some((k, Reach::Bucket)) => {
                return !self.fields[k].owning && matches!(rv, Rvalue::Use(Operand::Move(p)) if p.whole_local().is_some_and(|l| kinds.get(&l) == Some(&LocalKind::Empty)));
            }
            Some((_, Reach::Whole | Reach::Element | Reach::Other)) => return false,
        }
        match rv {
            Rvalue::Use(o) | Rvalue::Some(o) | Rvalue::Cast(o, _) | Rvalue::Unary(_, o) | Rvalue::New(o) => {
                // the forms of `special` assignments were checked there
                if special_dest {
                    return true;
                }
                // an empty array moves only into index storage or the holder's construction
                if let Operand::Move(p) | Operand::Copy(p) = o
                    && p.whole_local().is_some_and(|l| kinds.contains_key(&l))
                {
                    return false;
                }
                self.read(body, kinds, o)
            }
            Rvalue::Binary(_, a, b) | Rvalue::UncheckedBinary(_, a, b) | Rvalue::Overflows(_, a, b) => {
                self.read(body, kinds, a) && self.read(body, kinds, b)
            }
            Rvalue::Aggregate(kind, ops) => {
                let holder = matches!(kind, AggregateKind::Struct(_)).then(|| self.rel.place_ty(&body.locals, dest)).flatten();
                ops.iter().enumerate().all(|(i, o)| {
                    let into_index = holder.is_some_and(|s| self.fields.iter().any(|f| f.field == FieldRef { strukt: s, field: i as u32 }));
                    match o {
                        Operand::Move(p) if p.whole_local().is_some_and(|l| kinds.contains_key(&l)) => {
                            into_index && kinds.get(&p.local) == Some(&LocalKind::Empty)
                        }
                        _ => !into_index && self.read(body, kinds, o),
                    }
                })
            }
            Rvalue::Len(p) => {
                let length_of = |k: &LocalKind| match k {
                    LocalKind::Slice | LocalKind::Empty | LocalKind::Bag => p.projection.is_empty(),
                    LocalKind::Taken => p.projection[..] == [Projection::Deref],
                    LocalKind::Dropped => false,
                };
                matches!(self.reach(body, p), None | Some((_, Reach::Whole | Reach::Bucket | Reach::Through)))
                    && kinds.get(&p.local).is_none_or(length_of)
            }
            Rvalue::SliceOf { place, lo, hi, .. } => {
                let ok_place = match self.reach(body, place) {
                    None => !kinds.contains_key(&place.local),
                    Some((_, Reach::Through)) => true,
                    Some((_, Reach::Bucket)) => special_dest,
                    Some(_) => false,
                };
                ok_place && self.read(body, kinds, lo) && hi.as_ref().is_none_or(|h| self.read(body, kinds, h))
            }
            Rvalue::Link { place, .. } | Rvalue::RawAddr { place, .. } => match self.reach(body, place) {
                None => match kinds.get(&place.local) {
                    None => true,
                    Some(LocalKind::Slice) => place.projection.len() > 1,
                    // a link to the bucket a taken link points to (checked as the assignment of a special local), or
                    // to the target of one of its elements
                    Some(LocalKind::Taken) => (special_dest && place.projection[..] == [Projection::Deref]) || place.projection.len() > 2,
                    Some(LocalKind::Bag) => place.projection.len() > 1,
                    Some(_) => false,
                },
                Some((_, Reach::Through)) => matches!(rv, Rvalue::Link { .. }),
                Some((_, Reach::Bucket)) => special_dest && matches!(rv, Rvalue::Link { .. }),
                Some(_) => false,
            },
            Rvalue::IsSome(p) | Rvalue::Discriminant(p) => {
                matches!(self.reach(body, p), None | Some((_, Reach::Through))) && !kinds.contains_key(&p.local)
            }
            Rvalue::NewBuffer => special_dest || !self.storage().contains(&self.rel.place_ty(&body.locals, dest).unwrap_or(TyId(u32::MAX))),
            Rvalue::Repeat(o, _) | Rvalue::Failure(o, _) => self.read(body, kinds, o),
            Rvalue::SizeOf(_) => true,
        }
    }

    /// Whether a call is one of the recognised forms, or does not touch index storage.
    fn call(&self, body: &Body, kinds: &FxHashMap<Local, LocalKind>, callee: &Callee, args: &[Operand], destination: &Place) -> bool {
        if self.reach(body, destination).is_some_and(|(_, r)| r != Reach::Through) {
            return false;
        }
        let arg_place = |o: &Operand| match o {
            Operand::Copy(p) | Operand::Move(p) => Some(p.clone()),
            Operand::Const(_) => None,
        };
        match callee {
            Callee::Intrinsic { kind: Intrinsic::Len, .. } => args.iter().all(|a| {
                let Some(p) = arg_place(a) else { return true };
                match self.reach(body, &p) {
                    Some((_, r)) => matches!(r, Reach::Whole | Reach::Bucket | Reach::Through),
                    None => kinds.get(&p.local).is_none_or(|k| matches!(k, LocalKind::Slice | LocalKind::Empty | LocalKind::Bag | LocalKind::Taken)),
                }
            }),
            Callee::Intrinsic { kind: Intrinsic::Push | Intrinsic::Pop, .. } => {
                let Some(first) = args.first().and_then(arg_place) else { return true };
                match self.reach(body, &first) {
                    // into a bucket of the index (of a nested index, never into the array of buckets)
                    Some((_, Reach::Bucket)) => args[1..].iter().all(|a| self.read(body, kinds, a) || matches!(a, Operand::Move(p) if p.whole_local().is_some())),
                    Some((_, Reach::Through)) => true,
                    Some(_) => false,
                    // an empty array pushed into a local array of buckets keeps it empty of links
                    None => match kinds.get(&first.local) {
                        Some(LocalKind::Empty) if first.projection.is_empty() => {
                            let outer = matches!(self.rel.kind(body.locals[first.local.0 as usize].ty), TyKind::Buffer(e) if matches!(self.rel.kind(*e), TyKind::Buffer(_)));
                            outer && matches!(args.get(1), Some(Operand::Move(p)) if p.whole_local().is_some_and(|l| kinds.get(&l) == Some(&LocalKind::Empty)))
                        }
                        // a link pushed into a bag, or one popped from it
                        Some(LocalKind::Bag) if first.projection.is_empty() => args[1..].iter().all(|a| self.read(body, kinds, a)),
                        // into (or from) the bucket a bucket parameter or a taken link points to
                        Some(LocalKind::Taken) if first.projection.is_empty() || first.projection[..] == [Projection::Deref] => {
                            args[1..].iter().all(|a| self.read(body, kinds, a))
                        }
                        Some(_) => false,
                        None => args[1..].iter().all(|a| self.read(body, kinds, a)),
                    },
                }
            }
            Callee::Fn(f) if self.swap_remove.contains(f) => {
                // `a.swap_remove(i)` on a bucket, through the local that holds the link to it
                let first = args.first().and_then(arg_place);
                let taken = first.as_ref().and_then(|p| p.whole_local()).and_then(|l| kinds.get(&l)) == Some(&LocalKind::Taken);
                let other = first.is_some_and(|p| !kinds.contains_key(&p.local) && self.reach(body, &p).is_none());
                (taken || other) && args[1..].iter().all(|a| self.read(body, kinds, a))
            }
            _ => {
                // (a bucket parameter of the callee takes a link to a bucket)
                let params = match callee {
                    Callee::Fn(f) => self.bucket_params.get(f),
                    _ => None,
                };
                args.iter().enumerate().all(|(i, a)| {
                    let taken = matches!(a, Operand::Copy(p) | Operand::Move(p)
                        if p.projection.is_empty() && kinds.get(&p.local) == Some(&LocalKind::Taken));
                    if params.is_some_and(|ps| ps.contains(&(i + 1))) {
                        return taken;
                    }
                    let special = matches!(a, Operand::Copy(p) | Operand::Move(p) if kinds.contains_key(&p.local));
                    !special && self.read(body, kinds, a)
                })
            }
        }
    }
}

/// What a local that holds index storage (or a slice or a link of it) is, by its assignments.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LocalKind {
    /// an array that holds no links: new, or filled with such arrays only
    Empty,
    /// a bucket (or a whole index) moved out of its field and destroyed right away
    Dropped,
    /// a read-only slice of a bucket
    Slice,
    /// a link to a bucket: a `for` loop holds one, `swap_remove` and bucket parameters get one
    Taken,
    /// a flat array of links that are pushed into it, read and destroyed with the variable ([`Check::bags`])
    Bag,
}
