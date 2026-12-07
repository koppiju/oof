//! Index fields: struct fields that hold growable arrays of links (`[&mut T] index`) or arrays of such arrays
//! (`[[&mut T]] buckets`), through which a structure finds its objects by key. The links in them are no struct
//! fields, so without more they make every link class into `T` "wild" ([`super::LinkClasses`]).
//!
//! This module finds the index fields the window check can follow completely ([`Indexes::of`]): every access to
//! their storage in the program is one of a few forms (reading the length, reading an element, a read-only slice of
//! a bucket, pushing a link, taking one out with `swap_remove`, replacing a bucket by an empty array, building the
//! holder), every array of such links that is not the value of an index field is empty, and nothing else stores
//! such arrays or slices of such links. For those fields the candidates of [`super::Candidate::ElemOwned`],
//! [`super::Candidate::ElemPlaced`] and [`super::Candidate::ElemDistinct`] are generated, and the window check
//! models their contents ([`super::state::Ix`]).
//!
//! It also finds the *stable* functions: functions whose result depends only on their scalar arguments and on the
//! outer lengths of index fields that never change after construction. A call of one is a term of its arguments
//! for the window check ([`super::state::Nums`]), not a sync point.

use std::collections::{BTreeSet, HashMap};

use super::{FieldRef, Written, field_count, field_ty, struct_behind, written};
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    AggregateKind, Body, Callee, Local, Operand, Place, Projection, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::hbc::types::TypeRel;
use crate::passes::mir_build::PTy;

/// A field of a struct whose value is a growable array of links to objects of a struct (or of such arrays).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct IndexField {
    pub field: FieldRef,
    /// the struct the links point to
    pub target: TyId,
    /// the array holds arrays of links (buckets), not links
    pub nested: bool,
    /// the integer fields of the target that no statement writes once an object is built: its keys
    pub keys: Vec<u32>,
    /// the stable functions that compute a bucket from an object of the holder's struct and a key, with the
    /// positions of those two parameters (nested indexes whose outer length never changes)
    pub placements: Vec<(DefId, usize, usize)>,
    /// (nested) the number of buckets never changes once the holder is built
    pub outer_fixed: bool,
}

/// The index fields of a program that the window check follows, and what goes with them.
#[derive(Debug, Default)]
pub(crate) struct Indexes {
    pub fields: Vec<IndexField>,
    /// the functions whose result depends only on their scalar arguments and on the lengths of the fixed outer
    /// arrays of index fields of the objects their link arguments point to
    pub stable: BTreeSet<DefId>,
    /// the instances of `std.prelude::buffer_swap_remove` (`a.swap_remove(i)`), which the window check executes
    /// as one operation on an index bucket
    pub swap_remove: BTreeSet<DefId>,
    /// the array types of index storage (their link elements are bounded by the index candidates)
    pub buffers: BTreeSet<TyId>,
    /// the index fields (by position) a call of each function may store a link into, by itself and through the
    /// functions it reaches; `None`: any
    growing: HashMap<DefId, Option<BTreeSet<usize>>>,
}

impl Indexes {
    /// The index field of the field `f`, if it is one.
    pub(crate) fn of_field(&self, f: FieldRef) -> Option<usize> {
        self.fields.iter().position(|x| x.field == f)
    }

    /// Whether the field is a key of the target of an index field: written by no statement but the construction of
    /// its object.
    pub(crate) fn is_key(&self, strukt: TyId, field: u32) -> bool {
        self.fields.iter().any(|f| f.target == strukt && f.keys.contains(&field))
    }

    /// The index fields whose links point to objects of the struct.
    pub(crate) fn linking_into(&self, target: TyId) -> impl Iterator<Item = usize> + '_ {
        (0..self.fields.len()).filter(move |k| self.fields[*k].target == target)
    }

    /// Finds the index fields of the program that the window check can follow (see the module documentation).
    pub(crate) fn of(rel: &TypeRel, bodies: &HashMap<DefId, Body>) -> Indexes {
        let swap_remove = swap_remove_instances(rel, bodies);
        let mut fields = Vec::new();
        for strukt in super::scan::structs(rel, bodies) {
            for i in 0..field_count(rel, strukt) {
                let Some(ty) = field_ty(rel, strukt, i) else { continue };
                if let Some((target, nested)) = index_shape(rel, ty) {
                    let field = FieldRef { strukt, field: i };
                    fields.push(IndexField { field, target, nested, keys: Vec::new(), placements: Vec::new(), outer_fixed: nested });
                }
            }
        }
        // every target has its fields checked together: one stray array of its links makes all of them wild
        let targets: BTreeSet<TyId> = fields.iter().map(|f| f.target).collect();
        let mut kept = Vec::new();
        for target in targets {
            let mut group: Vec<IndexField> = fields.iter().filter(|f| f.target == target).cloned().collect();
            let mut check = Check { rel, bodies, swap_remove: &swap_remove, fields: &mut group, ok: true };
            check.program();
            if check.ok {
                kept.extend(group);
            }
        }
        let mut out = Indexes { fields: kept, stable: BTreeSet::new(), swap_remove, buffers: BTreeSet::new(), growing: HashMap::new() };
        for f in &out.fields {
            let ty = field_ty(rel, f.field.strukt, f.field.field).expect("an index field has a type");
            out.buffers.insert(ty);
            if let TyKind::Buffer(inner) = rel.kind(ty) {
                out.buffers.insert(*inner);
            }
        }
        out.stable = bodies.iter().filter(|(d, b)| !out.swap_remove.contains(d) && out.is_stable(rel, b)).map(|(d, _)| *d).collect();
        for k in 0..out.fields.len() {
            out.fields[k].keys = keys(rel, bodies, out.fields[k].target);
            out.fields[k].placements = out.placements(rel, bodies, k);
        }
        out.growing = out.growing(rel, bodies);
        out
    }

    /// Whether a call of `f` may store a link into the index field `k` of some object.
    pub(crate) fn grows(&self, f: DefId, k: usize) -> bool {
        self.growing.get(&f).is_none_or(|g| g.as_ref().is_none_or(|g| g.contains(&k)))
    }

    /// [`Indexes::growing`]: the pushes of each body, closed over the calls (an unknown callee may push anywhere).
    fn growing(&self, rel: &TypeRel, bodies: &HashMap<DefId, Body>) -> HashMap<DefId, Option<BTreeSet<usize>>> {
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
        let mut out: HashMap<DefId, Option<BTreeSet<usize>>> = bodies.iter().map(|(d, b)| (*d, Some(own(b)))).collect();
        let reached: HashMap<DefId, Vec<Option<DefId>>> =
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
    pub(crate) fn candidates(&self, rel: &TypeRel, _bodies: &HashMap<DefId, Body>) -> Vec<super::Candidate> {
        let mut out = Vec::new();
        for f in &self.fields {
            if super::owns_by_fields(rel, f.field.strukt, f.target) {
                out.push(super::Candidate::ElemOwned(f.field));
            }
            for &key in &f.keys {
                out.push(super::Candidate::ElemDistinct { index: f.field, key });
                out.extend(f.placements.iter().map(|(place, ..)| super::Candidate::ElemPlaced { index: f.field, key, place: *place }));
            }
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
        if self.fields.is_empty() || !heads.contains(&true) {
            return out;
        }
        let root = copy_roots(body);
        let slices: HashMap<Local, (Local, usize, Option<Local>)> = body
            .blocks
            .iter()
            .flat_map(|bb| &bb.statements)
            .filter_map(|st| match &st.kind {
                StatementKind::Assign(dest, Rvalue::SliceOf { place, .. }) => {
                    let (k, _) = reach(rel, &self.fields, body, place).filter(|(_, r)| *r == Reach::Bucket)?;
                    Some((dest.whole_local()?, (place.local, k, bucket_local(place).map(&root))))
                }
                _ => None,
            })
            .collect();
        for (h, _) in heads.iter().enumerate().filter(|(_, h)| **h) {
            let blocks = loop_blocks(body, h);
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
                            if let Some((obj, k, b)) = slices.get(&p.local) {
                                reads.insert((*obj, *k, *b, Some(p.local)));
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
            for &(obj, k, bucket, slice) in &reads {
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
                if let Some(slice) = slice {
                    out.push((h, IxFact::Slice { obj, index, bucket, slice }));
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
    fn placements(&self, rel: &TypeRel, bodies: &HashMap<DefId, Body>, k: usize) -> Vec<(DefId, usize, usize)> {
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
    let mut assigned: HashMap<Local, Vec<Option<Local>>> = HashMap::new();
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

/// The blocks of the loop with head `h`: those reachable from it that reach it again.
fn loop_blocks(body: &Body, h: usize) -> Vec<usize> {
    let succ = |b: usize| -> Vec<usize> { crate::passes::mir_build::successors(&body.blocks[b].terminator.kind).into_iter().map(|t| t.0 as usize).collect() };
    let mut forward = BTreeSet::from([h]);
    let mut work = vec![h];
    while let Some(b) = work.pop() {
        for t in succ(b) {
            if forward.insert(t) {
                work.push(t);
            }
        }
    }
    // (those of them from which the head is reachable)
    let mut back = BTreeSet::from([h]);
    let mut changed = true;
    while changed {
        changed = false;
        for &b in &forward {
            if !back.contains(&b) && succ(b).iter().any(|t| back.contains(t)) {
                back.insert(b);
                changed = true;
            }
        }
    }
    back.into_iter().collect()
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

/// The instances of `std.prelude::buffer_swap_remove` among the bodies.
fn swap_remove_instances(rel: &TypeRel, bodies: &HashMap<DefId, Body>) -> BTreeSet<DefId> {
    let program = rel.tcx.program;
    let is_it = |g: DefId| program.def(g).name == "buffer_swap_remove" && Some(program.def(g).module) == program.prelude;
    bodies.keys().copied().filter(|d| rel.tcx.typed.generic_of.get(d).is_some_and(|g| is_it(*g))).collect()
}

/// The integer fields of `target` that only the construction of an object writes: no statement assigns, moves out
/// of or takes a mutable link of them, no write through a pointer or to an element may reach them, and no raw
/// pointer reaches a `target`.
fn keys(rel: &TypeRel, bodies: &HashMap<DefId, Body>, target: TyId) -> Vec<u32> {
    let ty_of = |g: u32| field_ty(rel, target, g);
    let integer = |g: &u32| ty_of(*g).is_some_and(|t| matches!(rel.kind(t), TyKind::Int(_) | TyKind::Char));
    let mut keys: Vec<u32> = (0..field_count(rel, target)).filter(integer).collect();
    let mut drop_written = |p: &Place, locals: &[crate::datastructures::ir::mir::LocalDecl]| match written(rel, locals, p) {
        Written::Field(f) if f.strukt == target => keys.retain(|g| *g != f.field),
        Written::Field(_) | Written::Local => {}
        // storage of some type, reached through a pointer or as an element: a key if it has a key's type, every
        // key if it holds a whole `target`
        Written::Target(t) | Written::Element(t) => match t {
            Some(t) if t == target || rel.inline_in(target, t) => keys.clear(),
            Some(t) => keys.retain(|g| ty_of(*g) != Some(t)),
            None => keys.clear(),
        },
    };
    for body in bodies.values() {
        for bb in &body.blocks {
            for st in &bb.statements {
                match &st.kind {
                    StatementKind::Assign(dest, rv) => {
                        drop_written(dest, &body.locals);
                        // a mutable link to a key, or to scalar storage that may be one (a link to a whole object
                        // is no write: what is written through it names the field, or is a write of the whole
                        // object at its own statement)
                        if let Rvalue::Link { mutable: true, place } | Rvalue::RawAddr { place, .. } = rv
                            && rel.place_ty(&body.locals, place).is_none_or(|t| !matches!(rel.kind(t), TyKind::Struct { .. }))
                        {
                            drop_written(place, &body.locals);
                        }
                    }
                    StatementKind::SetNone(p) => drop_written(p, &body.locals),
                    _ => {}
                }
            }
            if let TerminatorKind::Call { destination, callee, args, .. } = &bb.terminator.kind {
                drop_written(destination, &body.locals);
                // `swap` and `replace` write a whole object through a link without naming its fields
                let whole = |a: &Operand| match a {
                    Operand::Copy(p) | Operand::Move(p) => rel.place_ty(&body.locals, p).is_none_or(|t| {
                        matches!(rel.kind(t), TyKind::Link { target: x, mutable: true, .. } if *x == target || rel.inline_in(target, *x))
                    }),
                    Operand::Const(_) => false,
                };
                let written = match callee {
                    Callee::Intrinsic { kind: Intrinsic::Replace, .. } => &args[..args.len().min(1)],
                    Callee::Intrinsic { kind: Intrinsic::Push | Intrinsic::Pop | Intrinsic::Len | Intrinsic::Println | Intrinsic::Print, .. } => &[],
                    Callee::Intrinsic { .. } => &args[..],
                    _ => &[],
                };
                if written.iter().any(whole) {
                    return Vec::new();
                }
            }
        }
        let raw = body.locals.iter().any(|l| matches!(rel.kind(l.ty), TyKind::Raw { target: t, .. } if *t == target || rel.inline_in(target, *t)));
        if raw {
            return Vec::new();
        }
    }
    keys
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

/// The check of one target's index fields over the program ([`Indexes::of`]).
struct Check<'a, 'r> {
    rel: &'r TypeRel<'r>,
    bodies: &'a HashMap<DefId, Body>,
    swap_remove: &'a BTreeSet<DefId>,
    fields: &'a mut Vec<IndexField>,
    ok: bool,
}

impl Check<'_, '_> {
    fn reject(&mut self) {
        self.ok = false;
    }

    /// The array types of the index storage of the target: `[&T]`-like inner arrays and `[[&T]]`-like outer ones.
    fn storage(&self) -> BTreeSet<TyId> {
        let mut out = BTreeSet::new();
        for f in self.fields.iter() {
            let Some(ty) = field_ty(self.rel, f.field.strukt, f.field.field) else { continue };
            out.insert(ty);
            if let TyKind::Buffer(inner) = self.rel.kind(ty) {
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
                _ => true,
            };
            if !ok {
                return self.reject();
            }
        }
        if rel.tcx.typed.statics.values().any(|(ty, _)| self.holds_storage(*ty)) {
            return self.reject();
        }
        let defs: Vec<DefId> = self.bodies.keys().copied().filter(|d| !self.swap_remove.contains(d)).collect();
        for d in defs {
            self.body(&self.bodies[&d]);
            if !self.ok {
                return;
            }
        }
    }

    /// Whether a value of the type holds index storage inline: it is such an array, or an optional, tuple, array or
    /// result that holds one. (A struct is judged by its own fields.)
    fn holds_storage(&self, t: TyId) -> bool {
        let rel = self.rel;
        if self.storage().contains(&t) {
            return true;
        }
        match rel.kind(t) {
            TyKind::Buffer(e) => self.holds_storage(*e),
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

    fn body(&mut self, body: &Body) {
        let rel = self.rel;
        let special = self.special(body);
        // (a parameter or result of such a type: what callers pass is not followed)
        if special.iter().any(|l| l.0 == 0 || (l.0 as usize) <= body.arg_count) {
            return self.reject();
        }
        // what each special local is, from its assignments
        let mut kinds: HashMap<Local, LocalKind> = HashMap::new();
        let mut note = |l: Local, k: LocalKind, ok: &mut bool| match kinds.insert(l, k) {
            Some(old) if old != k => *ok = false,
            _ => {}
        };
        let mut ok = true;
        for bb in &body.blocks {
            for (i, st) in bb.statements.iter().enumerate() {
                let StatementKind::Assign(dest, rv) = &st.kind else { continue };
                let Some(l) = dest.whole_local().filter(|l| special.contains(l)) else { continue };
                let kind = match rv {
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
                    Rvalue::Link { mutable: true, place } if self.reach(body, place).is_some_and(|(_, r)| r == Reach::Bucket) => LocalKind::Taken,
                    _ => {
                        ok = false;
                        LocalKind::Empty
                    }
                };
                note(l, kind, &mut ok);
            }
            if let TerminatorKind::Call { destination, .. } = &bb.terminator.kind
                && special.contains(&destination.local)
            {
                ok = false;
            }
        }
        if !ok || special.iter().any(|l| !kinds.contains_key(l)) {
            return self.reject();
        }
        // (a local that is moved into an empty one is empty too)
        let moved_in = body.blocks.iter().flat_map(|bb| &bb.statements).filter_map(|st| match &st.kind {
            StatementKind::Assign(dest, Rvalue::Use(Operand::Move(p))) => Some((dest.whole_local()?, p.whole_local()?)),
            _ => None,
        });
        if moved_in.filter(|(d, _)| kinds.get(d) == Some(&LocalKind::Empty)).any(|(_, src)| kinds.get(&src) != Some(&LocalKind::Empty)) {
            return self.reject();
        }
        // every use of a special local and of a place that reaches an index field
        for bb in &body.blocks {
            for st in &bb.statements {
                match &st.kind {
                    StatementKind::Assign(dest, rv) => {
                        if !self.assignment(body, &kinds, dest, rv) {
                            return self.reject();
                        }
                    }
                    StatementKind::SetNone(p) | StatementKind::Drop(p) => {
                        if self.reach(body, p).is_some_and(|(_, r)| r != Reach::Through) || matches!(st.kind, StatementKind::SetNone(_)) && kinds.contains_key(&p.local) {
                            return self.reject();
                        }
                    }
                    StatementKind::DestroyGroup { places, .. }
                        if places.iter().any(|p| self.reach(body, p).is_some_and(|(_, r)| r != Reach::Through)) =>
                    {
                        return self.reject();
                    }
                    _ => {}
                }
            }
            match &bb.terminator.kind {
                TerminatorKind::Call { callee, args, destination, .. } => {
                    if !self.call(body, &kinds, callee, args, destination) {
                        return self.reject();
                    }
                }
                TerminatorKind::If { cond: o, .. } | TerminatorKind::Switch { value: o, .. } if !self.read(body, &kinds, o) => {
                    return self.reject();
                }
                _ => {}
            }
        }
        let _ = rel;
    }

    /// Whether an operand that is read (not as part of a recognised form) is allowed: a copy of an element, a place
    /// through an element, or no index storage at all.
    fn read(&self, body: &Body, kinds: &HashMap<Local, LocalKind>, o: &Operand) -> bool {
        let (Operand::Copy(p) | Operand::Move(p)) = o else { return true };
        let moved = matches!(o, Operand::Move(_));
        match self.reach(body, p) {
            Some((_, Reach::Through)) => true,
            Some((_, Reach::Element)) => !moved,
            Some(_) => false,
            None => match kinds.get(&p.local) {
                // an element of a slice, or a place through it
                Some(LocalKind::Slice) => {
                    let elem = matches!(p.projection.first(), Some(Projection::Index(_) | Projection::ConstIndex(_)));
                    elem && (!moved || p.projection.len() > 1)
                }
                Some(_) => false,
                None => true,
            },
        }
    }

    /// Whether an assignment is one of the recognised forms, or does not touch index storage.
    fn assignment(&self, body: &Body, kinds: &HashMap<Local, LocalKind>, dest: &Place, rv: &Rvalue) -> bool {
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
                let _ = k;
                return matches!(rv, Rvalue::Use(Operand::Move(p)) if p.whole_local().is_some_and(|l| kinds.get(&l) == Some(&LocalKind::Empty)));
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
                matches!(self.reach(body, p), None | Some((_, Reach::Whole | Reach::Bucket | Reach::Through)))
                    && kinds.get(&p.local).is_none_or(|k| matches!(k, LocalKind::Slice | LocalKind::Empty) && p.projection.is_empty())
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
                None => !kinds.contains_key(&place.local) || kinds.get(&place.local) == Some(&LocalKind::Slice) && place.projection.len() > 1,
                Some((_, Reach::Through)) => matches!(rv, Rvalue::Link { .. }),
                Some((_, Reach::Bucket)) => special_dest && matches!(rv, Rvalue::Link { mutable: true, .. }),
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
    fn call(&self, body: &Body, kinds: &HashMap<Local, LocalKind>, callee: &Callee, args: &[Operand], destination: &Place) -> bool {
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
                    None => kinds.get(&p.local).is_none_or(|k| matches!(k, LocalKind::Slice | LocalKind::Empty)),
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
            _ => args.iter().all(|a| {
                let special = matches!(a, Operand::Copy(p) | Operand::Move(p) if kinds.contains_key(&p.local));
                !special && self.read(body, kinds, a)
            }),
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
    /// a link to a bucket, which is passed to `swap_remove`
    Taken,
}
