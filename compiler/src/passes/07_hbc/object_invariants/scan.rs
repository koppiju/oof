//! What the window check ([`super::window`]) cannot follow, found by one pass over all bodies: the candidates about
//! fields that may be written without being named, about structs that are copied, reached by raw pointers or
//! foreign code, stored in globals, or reached by other threads.

use std::collections::BTreeSet;

use super::{Candidate, Candidates, FieldRef, Written, field_ty, written};
use crate::datastructures::ir::hir::{CaptureMode, Intrinsic};
use crate::datastructures::ir::mir::{
    Body, Callee, Local, LocalDecl, Operand, Place, Projection, RtOpKind, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::hbc::types::{TySet, TypeRel};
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
            f.error_ty.iter().for_each(|x| visit(*x, seen));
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

/// Whether the program uses something the claim of the module does not cover: types that are not known (generic
/// code that was not monomorphized).
pub(super) fn unsupported(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> bool {
    let mut seen = BTreeSet::new();
    bodies.values().any(|body| body.locals.iter().any(|l| mentioned(rel, l.ty, &mut seen)))
}

/// The types of the values that more than one thread may reach (module documentation, "Threads"): what a task
/// start passes to the task and what the variables it passes by link were made of, the result of every task, every
/// `sync` value and every global, with all types they mention. None in a program that starts no task.
fn shared_with_tasks(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> BTreeSet<TyId> {
    let starts = |body: &Body| {
        body.blocks.iter().any(|bb| matches!(bb.terminator.kind, TerminatorKind::Call { callee: Callee::Spawn(_), .. }))
    };
    if !bodies.values().any(starts) {
        return BTreeSet::new();
    }
    let mut roots: BTreeSet<TyId> = rel.tcx.typed.statics.values().map(|(ty, _)| *ty).collect();
    roots.extend(types(rel, bodies).into_iter().filter(|t| matches!(rel.kind(*t), TyKind::Sync { .. })));
    for body in bodies.values() {
        roots.extend(body.locals.iter().filter(|l| l.sync).map(|l| l.ty));
        roots.extend(passed_to_tasks(body).into_iter().map(|l| body.local(l).ty));
    }
    let mut seen = BTreeSet::new();
    for t in roots {
        mentioned(rel, t, &mut seen);
    }
    seen
}

/// The types of the values that may live on after the function that made them returns without the function
/// handing them out ([`window`], "frame exits"): what a global, another thread (shared with it or moved into it), a
/// raw pointer or code the compiler does not see may hold, with all types they mention. All types in a program with generic code it does not know.
pub(super) fn escaping(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> TySet {
    if unsupported(rel, bodies) {
        return TySet::all();
    }
    let mut roots: BTreeSet<TyId> = rel.tcx.typed.statics.values().map(|(ty, _)| *ty).collect();
    roots.extend(raw_targets(rel, bodies));
    for (body, args, destination) in unseen_calls(bodies) {
        let places = args.iter().filter_map(Operand::place).chain([destination]);
        roots.extend(places.filter_map(|p| rel.place_ty(&body.locals, p)));
    }
    let mut set = shared_with_tasks(rel, bodies);
    for t in roots {
        mentioned(rel, t, &mut set);
    }
    TySet { all: false, set }
}

/// The types of the values that code the type rules do not govern may have made: what a raw pointer points to
/// (unsafe code may reinterpret any memory as it) and what code the compiler does not see returns, with all types
/// they mention.
pub(super) fn unchecked_values(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> BTreeSet<TyId> {
    let mut roots = raw_targets(rel, bodies);
    for (body, _, destination) in unseen_calls(bodies) {
        roots.extend(rel.place_ty(&body.locals, destination));
    }
    let mut set = BTreeSet::new();
    for t in roots {
        mentioned(rel, t, &mut set);
    }
    set
}

/// The types whose storage unsafe code may reinterpret as another type: the target `s` of every cast `#s as #t`
/// between raw pointer types with `s != t`. What is made of the reinterpreted memory (a slice of `t`'s elements, say)
/// may point into a root that holds `s`, not `t`.
pub(super) fn punned_types(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> BTreeSet<TyId> {
    let mut out = BTreeSet::new();
    for body in bodies.values() {
        for st in body.blocks.iter().flat_map(|bb| &bb.statements) {
            let StatementKind::Assign(_, Rvalue::Cast(from, to)) = &st.kind else { continue };
            let from = from.place().and_then(|p| rel.place_ty(&body.locals, p));
            if let (Some(from), Some(to)) = (from.and_then(|t| raw_target(rel, t)), raw_target(rel, *to))
                && from != to
            {
                out.insert(from);
            }
        }
    }
    out
}

/// The target types of the raw pointer types the bodies use.
fn raw_targets(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> BTreeSet<TyId> {
    types(rel, bodies).into_iter().filter_map(|t| raw_target(rel, t)).collect()
}

/// The target type of the raw pointer type `t`.
fn raw_target(rel: &TypeRel, t: TyId) -> Option<TyId> {
    match rel.kind(t) {
        TyKind::Raw { target, .. } => Some(*target),
        _ => None,
    }
}

/// The calls that hand values to code the window check does not follow — functions without a body, calls through
/// pointers, task starts —, with the body they are in, their arguments and their destination. (What a task is given
/// reaches the other thread, also when it is moved in: [`shared_with_tasks`] leaves such values out, since they
/// change threads as a whole, but the objects they link to stay behind.)
fn unseen_calls(bodies: &FxHashMap<DefId, Body>) -> impl Iterator<Item = (&Body, &[Operand], &Place)> {
    bodies.values().flat_map(move |body| {
        body.blocks.iter().filter_map(move |bb| {
            let TerminatorKind::Call { callee, args, destination, .. } = &bb.terminator.kind else { return None };
            let unseen = match callee {
                Callee::Fn(f) => !bodies.contains_key(f),
                Callee::Indirect(_) | Callee::Spawn(_) => true,
                Callee::Intrinsic { .. } => false,
            };
            unseen.then_some((body, &args[..], destination))
        })
    })
}

/// The locals of `body` whose values its task starts share with other threads: the arguments and the future of
/// every start, and, transitively, every local a value assigned to one of them was made of (a link taken of a
/// variable shares the variable, a call result what the call was given). A value that is moved into the task is
/// not shared: it is isolated (check `T`), so it changes threads as a whole, at a sync point of both.
fn passed_to_tasks(body: &Body) -> BTreeSet<Local> {
    let locals = |places: Vec<&Place>| -> Vec<Local> {
        places.into_iter().filter(|p| p.global.is_none()).map(|p| p.local).collect()
    };
    let mut out = BTreeSet::new();
    for bb in &body.blocks {
        if let TerminatorKind::Call { callee: Callee::Spawn(spawn), args, destination, .. } = &bb.terminator.kind {
            // (an executor's handle follows the arguments of the task: it has no mode)
            let moved = |i: usize| spawn.args.get(i).is_some_and(|a| a.mode == CaptureMode::Move);
            let shared = args.iter().enumerate().filter(|(i, _)| !moved(*i)).filter_map(|(_, a)| a.place());
            out.extend(locals(shared.chain([destination]).collect()));
        }
    }
    let mut grew = !out.is_empty();
    while grew {
        let before = out.len();
        for bb in &body.blocks {
            for st in &bb.statements {
                if let StatementKind::Assign(dest, rv) = &st.kind
                    && dest.global.is_none()
                    && out.contains(&dest.local)
                {
                    out.extend(locals(rv.operands().iter().filter_map(Operand::place).chain(rv.place()).collect()));
                }
            }
            // (a future is made of the task's result, which its type names, not of what the start passes)
            if let TerminatorKind::Call { callee, args, destination, .. } = &bb.terminator.kind
                && !matches!(callee, Callee::Spawn(_))
                && destination.global.is_none()
                && out.contains(&destination.local)
            {
                out.extend(locals(args.iter().filter_map(Operand::place).collect()));
            }
        }
        grew = out.len() > before;
    }
    out
}

/// Whether no value of type `t` holds a pointer, a struct or an enum with fields: such a value can be reached by
/// another thread only through the storage that holds it.
fn plain(rel: &TypeRel, t: TyId) -> bool {
    mentioned_types(rel, t).into_iter().all(|x| match rel.kind(x) {
        TyKind::Unit | TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::EnumSet(_) | TyKind::Never => true,
        TyKind::Array { .. } | TyKind::Buffer(_) | TyKind::Tuple(_) | TyKind::Optional(_) | TyKind::Result { .. } => true,
        TyKind::Enum { def, .. } => {
            rel.tcx.typed.enums.get(def).is_some_and(|e| e.variants.iter().all(|v| v.fields.is_empty()))
        }
        _ => false,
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
    // (an object another thread may reach may be in the middle of that thread's window at a sync point of this
    // one; the other objects are reached by one thread only, and that thread's windows are all there is to them)
    scan.at = "a task".to_string();
    let shared = shared_with_tasks(rel, bodies);
    let reached: Vec<TyId> = (scan.structs.iter().copied())
        .filter(|s| mentioned_types(rel, *s).into_iter().any(|t| shared.contains(&t) && !plain(rel, t)))
        .collect();
    for s in reached {
        scan.drop_struct(s, "another thread may reach a value of the struct, or what it links to");
    }
    scan.out
}
