//! What the window check ([`super::window`]) cannot follow, found by one pass over all bodies: the candidates about
//! fields that may be written without being named, about structs that are copied, reached by raw pointers or
//! foreign code, or stored in globals.

use std::collections::BTreeSet;

use super::{Candidate, Candidates, FieldRef, Written, field_ty, written};
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Body, Callee, Local, LocalDecl, Operand, Place, Projection, RtOpKind, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::hbc::types::TypeRel;
use crate::utils::fx_hash::FxHashMap;

/// The types a value of type `t` mentions, through every type constructor (pointers included). Returns whether a
/// generic parameter is among them.
fn mentioned(rel: &TypeRel, t: TyId, seen: &mut BTreeSet<TyId>) -> bool {
    if !seen.insert(t) {
        return false;
    }
    let typed = rel.tcx.typed;
    let mut generic = false;
    let mut visit = |x: TyId, seen: &mut BTreeSet<TyId>| generic |= mentioned(rel, x, seen);
    match rel.kind(t) {
        TyKind::Struct { def, .. } => {
            for f in typed.structs.get(def).map_or(&[][..], |s| &s.fields) {
                visit(f.ty, seen);
            }
        }
        TyKind::Enum { def, .. } => {
            for f in typed.enums.get(def).iter().flat_map(|e| e.variants.iter().flat_map(|v| &v.fields)) {
                visit(*f, seen);
            }
        }
        TyKind::Result { ok, err } => {
            visit(*ok, seen);
            visit(*err, seen);
        }
        TyKind::Array { elem: x, .. }
        | TyKind::Optional(x)
        | TyKind::Owner { target: x, .. }
        | TyKind::Buffer(x)
        | TyKind::Link { target: x, .. }
        | TyKind::Slice { elem: x, .. }
        | TyKind::Raw { target: x, .. }
        | TyKind::Future(x)
        | TyKind::Sync { inner: x, .. } => visit(*x, seen),
        TyKind::Tuple(xs) => xs.iter().for_each(|x| visit(*x, seen)),
        TyKind::Fn(f) => {
            f.params.iter().for_each(|x| visit(*x, seen));
            visit(f.ret, seen);
        }
        TyKind::Param { .. } | TyKind::Error | TyKind::Ext { .. } => generic = true,
        _ => {}
    }
    generic
}

/// The types a value of type `t` mentions ([`mentioned`]).
pub(super) fn mentioned_types(rel: &TypeRel, t: TyId) -> BTreeSet<TyId> {
    let mut seen = BTreeSet::new();
    mentioned(rel, t, &mut seen);
    seen
}

/// The types the bodies use (mentioned by the types of their locals).
pub(super) fn types(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> BTreeSet<TyId> {
    let mut seen = BTreeSet::new();
    for l in bodies.values().flat_map(|b| &b.locals) {
        mentioned(rel, l.ty, &mut seen);
    }
    for (ty, _) in rel.tcx.typed.statics.values() {
        mentioned(rel, *ty, &mut seen);
    }
    seen
}

/// The struct types the bodies use.
pub(super) fn structs(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> Vec<TyId> {
    types(rel, bodies).into_iter().filter(|t| matches!(rel.kind(*t), TyKind::Struct { .. })).collect()
}

/// Whether the program uses something the claim of the module does not cover: threads (another thread's window
/// could be open at this thread's sync point), or types that are not known (generic code that was not
/// monomorphized).
pub(super) fn unsupported(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> bool {
    let mut seen = BTreeSet::new();
    bodies.values().any(|body| {
        let threads = body.blocks.iter().any(|bb| {
            let locks = bb.statements.iter().any(|st| match &st.kind {
                StatementKind::ReleaseLocks { .. } | StatementKind::ReleaseInner { .. } => true,
                StatementKind::Rt(op) => matches!(op.kind, RtOpKind::AcquireLocks { .. } | RtOpKind::InnerMark { .. } | RtOpKind::InnerLock { .. }),
                _ => false,
            });
            let starts = matches!(
                &bb.terminator.kind,
                TerminatorKind::Call {
                    callee: Callee::Spawn(_)
                        | Callee::Intrinsic { kind: Intrinsic::Join | Intrinsic::Cancel, .. },
                    ..
                }
            );
            locks || starts
        });
        threads || body.locals.iter().any(|l| l.sync || mentioned(rel, l.ty, &mut seen))
    })
}

/// The scan of one program.
struct Scan<'r> {
    rel: &'r TypeRel<'r>,
    candidates: &'r Candidates,
    /// the fields the candidates speak about, with their types
    fields: Vec<(FieldRef, TyId)>,
    /// the structs the candidates speak about
    structs: BTreeSet<TyId>,
    /// the function being scanned
    at: String,
    out: Vec<(Candidate, String)>,
}

impl Scan<'_> {
    fn drop_field(&mut self, f: FieldRef, why: &str) {
        let about = self.candidates.about(f).to_vec();
        self.out.extend(about.into_iter().map(|c| (c, format!("{why}, in {}", self.at))));
    }

    fn drop_struct(&mut self, s: TyId, why: &str) {
        let fields: Vec<FieldRef> = self.fields.iter().map(|(f, _)| *f).filter(|f| f.strukt == s).collect();
        for f in fields {
            self.drop_field(f, why);
        }
    }

    /// A write of a value of type `ty` to storage that is no named field: it may be any tracked field whose type
    /// contains `ty` or is contained in it.
    fn wild_write(&mut self, ty: Option<TyId>, why: &str) {
        let rel = self.rel;
        let hit = |fty: TyId| ty.is_none_or(|t| rel.inline_in(t, fty) || rel.inline_in(fty, t));
        let fields: Vec<FieldRef> = self.fields.iter().filter(|(_, fty)| hit(*fty)).map(|(f, _)| *f).collect();
        for f in fields {
            self.drop_field(f, why);
        }
    }

    /// A raw pointer to storage of type `ty` exists: code the check does not follow may write the fields stored in
    /// it, or that it is a part of. (Premise: a raw pointer is used within the value it was taken of; it does not
    /// reach the neighbouring fields of the struct that value is stored in.)
    fn exposed(&mut self, ty: Option<TyId>, why: &str) {
        self.wild_write(ty, why);
    }

    /// Everything a value of type `ty` can reach is lost.
    fn reached(&mut self, ty: Option<TyId>, why: &str) {
        let mut seen = BTreeSet::new();
        let all = ty.is_none_or(|t| mentioned(self.rel, t, &mut seen));
        let structs: Vec<TyId> = self.structs.iter().copied().filter(|s| all || seen.contains(s)).collect();
        for s in structs {
            self.drop_struct(s, why);
        }
    }

    /// A write to (or a move out of) `place`.
    fn write(&mut self, locals: &[LocalDecl], place: &Place) {
        match written(self.rel, locals, place) {
            Written::Local => {}
            Written::Field(f) => {
                // a struct stored inline in the field is written without its fields being named
                let inline = field_ty(self.rel, f.strukt, f.field).map(|t| self.rel.inline_types(t));
                let nested: Vec<TyId> =
                    self.structs.iter().copied().filter(|s| inline.as_ref().is_none_or(|i| i.contains(s))).collect();
                for s in nested {
                    self.drop_struct(s, "a value of the struct is written as a part of a field");
                }
            }
            // The target of a pointer. If it holds no struct, the window check follows the pointer to the fields
            // of exactly this type (or gives the body up, with every candidate about such a field); what is left
            // here are the fields that contain such storage or are a part of it.
            Written::Target(Some(t)) if !self.rel.inline_types(t).iter().any(|x| self.structs.contains(x)) => {
                let rel = self.rel;
                let hit = |fty: TyId| fty != t && (rel.inline_in(t, fty) || rel.inline_in(fty, t));
                let fields: Vec<FieldRef> = self.fields.iter().filter(|(_, fty)| hit(*fty)).map(|(f, _)| *f).collect();
                for f in fields {
                    self.drop_field(f, "a write to a part of the field does not name it");
                }
            }
            Written::Target(ty) => self.wild_write(ty, "a write that does not name the field may reach it"),
            Written::Element(ty) => self.element_write(ty),
        }
    }

    /// A write of a value of type `ty` to an element: an element is no field, but the fields of a struct stored in
    /// it are written with it.
    fn element_write(&mut self, ty: Option<TyId>) {
        let inline = ty.map(|t| self.rel.inline_types(t));
        let stored: Vec<TyId> =
            self.structs.iter().copied().filter(|s| inline.as_ref().is_none_or(|i| i.contains(s))).collect();
        for s in stored {
            self.drop_struct(s, "a value of the struct is written as an element");
        }
    }

    /// An intrinsic the window check does not follow writes an element of type `ty`: an owner in it comes to be
    /// held by the object of an array field without being named. Drops the candidates that depend on what the
    /// array fields hold.
    fn elements_moved(&mut self, ty: Option<TyId>) {
        let rel = self.rel;
        let hit = |fty: TyId| match rel.kind(fty) {
            TyKind::Buffer(elem) => ty.is_none_or(|t| rel.inline_in(t, *elem) || rel.inline_in(*elem, t)),
            _ => false,
        };
        let fields: Vec<FieldRef> = self.fields.iter().filter(|(_, fty)| hit(*fty)).map(|(f, _)| *f).collect();
        for f in fields {
            self.drop_field(f, "an intrinsic moves an element of the array");
        }
    }

    fn operand(&mut self, locals: &[LocalDecl], o: &Operand) {
        match o {
            // a struct value moved out of the object a pointer points to is the same object in another place
            Operand::Move(p)
                if p.projection.last() == Some(&Projection::Deref)
                    && self.rel.place_ty(locals, p).is_some_and(|t| matches!(self.rel.kind(t), TyKind::Struct { .. })) => {}
            Operand::Move(p) => self.write(locals, p),
            Operand::Copy(p) => {
                let copied = self.rel.place_ty(locals, p).map(|t| self.rel.inline_types(t));
                let structs: Vec<TyId> =
                    self.structs.iter().copied().filter(|s| copied.as_ref().is_none_or(|c| c.contains(s))).collect();
                for s in structs {
                    self.drop_struct(s, "a value of the struct is copied");
                }
            }
            Operand::Const(_) => {}
        }
    }

    fn operand_ty(&self, locals: &[LocalDecl], o: &Operand) -> Option<Option<TyId>> {
        match o {
            Operand::Copy(p) | Operand::Move(p) => Some(self.rel.place_ty(locals, p)),
            Operand::Const(_) => None,
        }
    }

    /// The target type of a pointer type (`Some(None)`: a pointer whose target type is not known); `None` for a
    /// type that is no pointer.
    fn target(&self, ty: Option<TyId>) -> Option<Option<TyId>> {
        let Some(ty) = ty else { return Some(None) };
        let pointer = match self.rel.kind(ty) {
            TyKind::Optional(inner) => *inner,
            _ => ty,
        };
        match self.rel.kind(pointer) {
            TyKind::Owner { target, .. } | TyKind::Link { target, .. } | TyKind::Raw { target, .. } => {
                Some(Some(*target))
            }
            TyKind::Slice { elem, .. } | TyKind::Buffer(elem) => Some(Some(*elem)),
            _ => None,
        }
    }

    /// A `swap` the window check follows ([`super::swap`]) writes the two slots its arguments link to, like an
    /// assignment through each link: a link to an element writes an element, a link to a variable of the function
    /// a variable, any other link storage that may be a field ([`Self::write`]).
    fn followed_swap(&mut self, locals: &[LocalDecl], links: &Links, args: &[Operand]) {
        for arg in args {
            let Some(link) = arg.place() else { continue };
            if links.to_element(arg) {
                self.element_write(self.target(self.rel.place_ty(locals, link)).flatten());
            } else if !links.to_variable(arg) {
                self.write(locals, &link.clone().project(Projection::Deref));
            }
        }
    }

    fn body(&mut self, bodies: &FxHashMap<DefId, Body>, body: &Body) {
        let locals = &body.locals;
        let links = Links::of(self.rel, body);
        for bb in &body.blocks {
            for st in &bb.statements {
                match &st.kind {
                    StatementKind::Assign(dest, rv) => {
                        self.write(locals, dest);
                        for o in rv.operands() {
                            self.operand(locals, o);
                        }
                        match rv {
                            Rvalue::RawAddr { place, .. } => {
                                self.exposed(self.rel.place_ty(locals, place), "a raw pointer is taken into it");
                            }
                            Rvalue::Cast(o, to) if matches!(self.rel.kind(*to), TyKind::Raw { .. }) => {
                                if let Some(from) = self.operand_ty(locals, o).and_then(|t| self.target(t)) {
                                    self.exposed(from, "a pointer to it becomes a raw pointer");
                                }
                                if let Some(to) = self.target(Some(*to)) {
                                    self.exposed(to, "a raw pointer is cast to its type");
                                }
                            }
                            _ => {}
                        }
                    }
                    StatementKind::SetNone(p) => self.write(locals, p),
                    StatementKind::Rt(op) => {
                        if let RtOpKind::Expose { link, .. } = &op.kind
                            && let Some(target) = self.target(self.rel.place_ty(locals, link))
                        {
                            self.exposed(target, "a link to it becomes a raw pointer");
                        }
                    }
                    _ => {}
                }
            }
            let TerminatorKind::Call { callee, args, destination, .. } = &bb.terminator.kind else { continue };
            self.write(locals, destination);
            for a in args {
                self.operand(locals, a);
            }
            let arg_tys: Vec<Option<TyId>> = args.iter().filter_map(|a| self.operand_ty(locals, a)).collect();
            match callee {
                Callee::Fn(f) if bodies.contains_key(f) => {}
                Callee::Fn(_) | Callee::Indirect(_) => {
                    for t in arg_tys {
                        self.reached(t, "it is passed to code the compiler does not see");
                    }
                }
                Callee::Intrinsic { kind, .. } => match kind {
                    Intrinsic::Println
                    | Intrinsic::Print
                    | Intrinsic::Len
                    | Intrinsic::Push
                    | Intrinsic::Pop
                    | Intrinsic::Cancelled
                    | Intrinsic::Unlinked
                    | Intrinsic::Owns
                    | Intrinsic::Unviewed
                    | Intrinsic::Unlocked => {}
                    Intrinsic::Swap if super::swap::followed(self.rel, locals, &links, args).is_some() => {
                        self.followed_swap(locals, &links, args);
                    }
                    _ => {
                        // `swap`, `replace` and the low-level intrinsics write through their pointer arguments; a
                        // link that was taken of an element writes an element
                        // (`replace(place, value)` writes through its first argument only)
                        let written = if *kind == Intrinsic::Replace { &args[..args.len().min(1)] } else { &args[..] };
                        let pointers = written.iter().filter_map(|a| Some((a, self.target(self.operand_ty(locals, a)?)?)));
                        for (arg, target) in pointers.collect::<Vec<_>>() {
                            if links.to_element(arg) {
                                self.element_write(target);
                                // (the window check follows `replace` on an element; no other intrinsic)
                                if *kind != Intrinsic::Replace {
                                    self.elements_moved(target);
                                }
                            } else {
                                self.wild_write(target, "an intrinsic writes through a pointer that may reach the field");
                            }
                        }
                    }
                },
                Callee::Spawn(_) => {}
            }
        }
    }
}

/// The locals of a body that only ever hold a link taken of one kind of place: every assignment to them is such a
/// link (a parameter is assigned by the caller), and nothing points to the local itself, so no write through a pointer
/// gives it another link.
pub(super) struct Links {
    /// links taken of an element (of a buffer, a slice or an array; [`Written::Element`])
    pub elements: BTreeSet<Local>,
    /// links taken of a variable of the function ([`Written::Local`])
    pub variables: BTreeSet<Local>,
    /// the locals whose own storage is linked, with any kind of link
    pub linked: BTreeSet<Local>,
}

impl Links {
    pub(super) fn of(rel: &TypeRel, body: &Body) -> Links {
        let (mut elements, mut variables, mut linked) = (BTreeSet::new(), BTreeSet::new(), BTreeSet::new());
        let mut others: BTreeSet<Local> = (1..=body.arg_count as u32).map(Local).collect();
        for bb in &body.blocks {
            for st in &bb.statements {
                match &st.kind {
                    StatementKind::Assign(dest, Rvalue::Link { place, .. }) if dest.projection.is_empty() => {
                        match written(rel, &body.locals, place) {
                            Written::Element(_) => elements.insert(dest.local),
                            Written::Local => variables.insert(dest.local),
                            Written::Field(_) | Written::Target(_) => others.insert(dest.local),
                        };
                    }
                    StatementKind::Assign(dest, _) | StatementKind::SetNone(dest) => {
                        others.insert(dest.local);
                    }
                    _ => {}
                }
                // (a local whose own storage is linked can be given another link through that link)
                if let StatementKind::Assign(_, rvalue) = &st.kind {
                    linked.extend(storage_linked(rvalue));
                }
            }
            if let TerminatorKind::Call { destination, .. } = &bb.terminator.kind {
                others.insert(destination.local);
            }
        }
        // (a local with links of two kinds is of neither)
        let mixed: Vec<Local> = elements.intersection(&variables).copied().collect();
        others.extend(mixed);
        others.extend(&linked);
        elements.retain(|l| !others.contains(l));
        variables.retain(|l| !others.contains(l));
        Links { elements, variables, linked }
    }

    /// Whether the operand is a local that holds links to elements.
    fn to_element(&self, o: &Operand) -> bool {
        o.place().and_then(Place::whole_local).is_some_and(|l| self.elements.contains(&l))
    }

    /// Whether the operand is a local that holds links to variables of the function.
    fn to_variable(&self, o: &Operand) -> bool {
        o.place().and_then(Place::whole_local).is_some_and(|l| self.variables.contains(&l))
    }
}

/// The local whose own storage the rvalue takes a link, a raw pointer or a slice of (a place that reaches the
/// storage through a pointer is storage of something else).
fn storage_linked(rvalue: &Rvalue) -> Option<Local> {
    match rvalue {
        Rvalue::Link { place, .. } | Rvalue::RawAddr { place, .. } | Rvalue::SliceOf { place, .. } => {
            (!place.projection.contains(&Projection::Deref)).then_some(place.local)
        }
        _ => None,
    }
}

/// The candidates the window check cannot be trusted with, each with the reason.
pub(super) fn poisoned(
    rel: &TypeRel,
    bodies: &FxHashMap<DefId, Body>,
    candidates: &Candidates,
) -> Vec<(Candidate, String)> {
    // (the fields the candidates depend on: those they speak about, and those whose writes change what an object
    // owns or holds)
    let fields: Vec<(FieldRef, TyId)> = candidates
        .by_field
        .keys()
        .copied()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .filter_map(|f| Some((f, field_ty(rel, f.strukt, f.field)?)))
        .collect();
    let structs = fields.iter().map(|(f, _)| f.strukt).collect();
    let mut scan = Scan { rel, candidates, fields, structs, at: String::new(), out: Vec::new() };
    // (in a fixed order: the first reason found for a candidate is the one reported)
    for d in crate::passes::hbc::sorted_defs(bodies) {
        let body = &bodies[&d];
        scan.at = rel.tcx.program.def(body.owner).name.clone();
        scan.body(bodies, body);
    }
    scan.at = "a global".to_string();
    let globals: BTreeSet<TyId> = rel.tcx.typed.statics.values().map(|(ty, _)| *ty).collect();
    for ty in globals {
        let inline = rel.inline_types(ty);
        let stored: Vec<TyId> = scan.structs.iter().copied().filter(|s| inline.contains(s)).collect();
        for s in stored {
            scan.drop_struct(s, "a value of the struct is stored in a global");
        }
    }
    scan.out
}
