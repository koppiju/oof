//! The writes of a body and of the code it runs that may change the variant of a frozen enum, and the proofs that a
//! write misses one (see the module documentation of [`super`], "The duty").

use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet};

use super::reach::reachable;
use super::Pin;
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Body, Callee, Const, Local, Operand, Place, RETURN_PLACE, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::hbc::dataflow::{forward, same_on_all_edges};
use crate::passes::hbc::lifetime::{LinkFlow, Location, Pts, Tgt};
use crate::passes::hbc::summaries::destroyed_values;
use crate::passes::hbc::types::TypeRel;
use crate::passes::mir_build::SingleAssignments;
use crate::passes::resolver::Program;
use crate::utils::items::item_path;

/// The locals of a body that a link, a raw address or a slice of whose own storage is taken (or that are bound in
/// place): all others are frame storage that only the body names, by the local itself.
pub(super) struct Linked<'b> {
    body: &'b Body,
    /// each with where that happens first
    taken: BTreeMap<Local, Span>,
    /// for each block, the locals of which a link may have been taken when it is entered
    entered: OnceCell<Vec<Option<BTreeSet<Local>>>>,
}

impl<'b> Linked<'b> {
    pub fn of(body: &'b Body) -> Linked<'b> {
        let bindings = body.in_place.iter().map(|b| (*b, body.local(*b).span));
        let mut taken: BTreeMap<Local, Span> = bindings.collect();
        for st in body.blocks.iter().flat_map(|b| &b.statements) {
            if let Some(l) = linked_by(&st.kind) {
                taken.entry(l).or_insert(st.origin.span);
            }
        }
        Linked { body, taken, entered: OnceCell::new() }
    }

    /// Where a link into the storage of `l` is taken, if that may have happened before the point `at`: a variable
    /// that is given its first value is no storage that a link leads to, even if one is taken of it later.
    pub fn before(&self, l: Local, at: Location) -> Option<Span> {
        let span = *self.taken.get(&l)?;
        (self.body.in_place.contains(&l) || self.may_be_linked(l, at)).then_some(span)
    }

    fn may_be_linked(&self, l: Local, (b, k): Location) -> bool {
        let entered = self.entered.get_or_init(|| self.solve());
        // (a block the analysis does not reach is not judged)
        let Some(mut linked) = entered[b].clone() else { return true };
        self.body.blocks[b].statements[..k].iter().for_each(|st| Self::step(&mut linked, &st.kind));
        linked.contains(&l)
    }

    fn solve(&self) -> Vec<Option<BTreeSet<Local>>> {
        let join = |acc: &mut BTreeSet<Local>, new: &BTreeSet<Local>| {
            let before = acc.len();
            acc.extend(new);
            acc.len() != before
        };
        forward(self.body, BTreeSet::new(), &join, &|b, linked| {
            let block = &self.body.blocks[b];
            let mut out = linked.clone();
            block.statements.iter().for_each(|st| Self::step(&mut out, &st.kind));
            same_on_all_edges(self.body, b, Some(out))
        })
    }

    /// (no link leads into storage that begins or has ended: one that is still held there is an error of its own)
    fn step(linked: &mut BTreeSet<Local>, st: &StatementKind) {
        match st {
            StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => _ = linked.remove(l),
            _ => linked.extend(linked_by(st)),
        }
    }
}

/// The local into whose storage a statement takes a link, a raw address or a slice.
fn linked_by(st: &StatementKind) -> Option<Local> {
    match st {
        StatementKind::Assign(
            _,
            Rvalue::Link { place, .. } | Rvalue::RawAddr { place, .. } | Rvalue::SliceOf { place, .. },
        ) if place.global.is_none() => Some(place.local),
        _ => None,
    }
}

/// A write that may change the variant of an enum: of a value of one of `types`, at `site`.
pub(super) struct Written<'a> {
    /// the types of the written values (`None`: any type)
    types: Option<BTreeSet<TyId>>,
    /// whether the writer may also write in place into the heap storage the written values own (an intrinsic given
    /// a link to a growable array)
    deep: bool,
    site: Site,
    /// what the write reaches its storage through, for messages
    through: Through<'a>,
    /// the operation, as the message says it
    pub what: String,
    /// whether the write moves a value out (an assignment moves the old value out before it writes the new one:
    /// the message names the assignment)
    pub moves: bool,
    /// the function whose call the write is part of (a callee, or a destructor that a destruction runs)
    pub inside: Option<DefId>,
}

/// Where a write may lie, as far as the proofs that it misses a frozen enum need to know.
enum Site {
    /// the frame storage of a local, reached without crossing a link, owner or growable array (`x`, `x.f`)
    Frame(Local),
    /// what a task writes in the starter's storage: only through what it is given (see [`written_by_call`]); for
    /// each argument, the types of the values it gives access to (`None`: not known)
    Task(Vec<Option<BTreeSet<TyId>>>),
    /// anywhere else
    Elsewhere,
}

/// What a write reaches the written storage through ([`Written::behind`]).
enum Through<'a> {
    /// the written place
    Place(&'a Place),
    /// the arguments of a call
    Arguments(&'a [Operand]),
    /// nothing that the body names (a destructor, a callee that is not known)
    Unknown,
}

impl<'a> Written<'a> {
    /// Whether a value of type `ty` (written in place into the heap storage it owns if `deep`) holds a value of type
    /// `e` whose variant the write may change: `e` itself, a value storing `e` inline (also in the elements of a
    /// growable array, which a write of the array's handle replaces), or one whose storage the program also uses as an
    /// `e` ([`TypeRel::share_reinterpreted`]).
    pub fn holds(rel: &TypeRel, ty: TyId, e: TyId, deep: bool) -> bool {
        let overwrites = |ty: TyId| ty == e || rel.inline_in(e, ty) || rel.share_reinterpreted(e, ty);
        overwrites(ty) || (deep && rel.stored_in_heap(ty).into_iter().any(overwrites))
    }

    /// The type of an enum `pin` freezes whose variant the write may change, unless it is proven to lie elsewhere
    /// (`linked`: the locals links are taken of; `at`: where the write is).
    pub fn conflict(&self, rel: &TypeRel, linked: &Linked, at: Location, pin: &Pin) -> Option<TyId> {
        let frozen = |ty: TyId| pin.enums.iter().any(|e| Self::holds(rel, ty, *e, false));
        let holds = |e: &TyId| match &self.types {
            None => true,
            Some(types) => types.iter().any(|ty| Self::holds(rel, *ty, *e, self.deep)),
        };
        let written = pin.enums.iter().copied().find(holds)?;
        // proven apart: a write of the frame storage of a local no link was taken of yet (only the body names it,
        // by the local itself, and the frozen enum was reached through a link); a task given access to no value
        // that may hold a frozen enum. Anything else may write the frozen storage, however its links are tracked:
        // moved owners, second bindings, aliasing parameters and links stored where the analysis does not see them
        // all reach it unnoticed.
        let apart = match &self.site {
            Site::Frame(r) => linked.before(*r, at).is_none(),
            Site::Task(given) => {
                given.iter().all(|g| g.as_ref().is_some_and(|types| !types.iter().any(|t| frozen(*t))))
            }
            Site::Elsewhere => false,
        };
        (!apart).then_some(written)
    }

    /// The local whose frame storage the write writes (`x`, `x.f`), if it does.
    pub fn frame_local(&self) -> Option<Local> {
        match self.site {
            Site::Frame(r) => Some(r),
            Site::Task(_) | Site::Elsewhere => None,
        }
    }

    /// The parameters behind which the write may lie, as far as the links of the body lead to them, if it may change
    /// an enum that `pin` freezes there: for messages only (the write may lie elsewhere as well).
    pub fn behind(&self, flow: &LinkFlow, s: &Pts, pin: &Pin) -> BTreeSet<u32> {
        let params = |targets: BTreeSet<Tgt>| targets.into_iter().filter_map(Tgt::param).collect::<Vec<u32>>();
        match self.through {
            Through::Place(p) => params(flow.link_root(s, p)).into_iter().collect(),
            Through::Arguments(args) => {
                let writable = args.iter().filter(|a| gives_write_access(flow, a, pin));
                writable.flat_map(|a| params(flow.operand_targets(s, a).unwrap_or_default())).collect()
            }
            Through::Unknown => BTreeSet::new(),
        }
    }

    /// The write as one that a call makes with the arguments `args`.
    fn with_arguments(self, args: &'a [Operand]) -> Written<'a> {
        Written { through: Through::Arguments(args), ..self }
    }

    /// The write as a move out of its place.
    fn moving(self) -> Written<'a> {
        Written { moves: true, ..self }
    }

    /// A write of the place `p` (of any type if its type is not known).
    fn place(flow: &LinkFlow, p: &'a Place, what: String) -> Written<'a> {
        let types = flow.rel.place_ty(&flow.body.locals, p).map(|ty| [ty].into());
        let site = match (flow.rel.crossings(&flow.body.locals, p).is_empty(), p.global) {
            (true, None) => Site::Frame(p.local),
            (true, Some(_)) | (false, _) => Site::Elsewhere,
        };
        Written { types, deep: false, site, through: Through::Place(p), what, moves: false, inside: None }
    }

    /// The writes of a callee with the summary of `f` (`None`: not known): nothing if it writes nothing of its
    /// callers' storage.
    fn callee(rel: &TypeRel, f: Option<DefId>, what: String) -> Option<Written<'a>> {
        let types = match f.map(|f| rel.writes_of(f)) {
            Some(Some(w)) if w.values_any => None,
            Some(Some(w)) if w.values.is_empty() => return None,
            Some(Some(w)) => Some(w.values),
            Some(None) | None => None,
        };
        Some(Written { types, inside: f, ..Written::anything(what) })
    }

    /// A write of any value anywhere.
    fn anything(what: String) -> Written<'a> {
        Written {
            types: None,
            deep: false,
            site: Site::Elsewhere,
            through: Through::Unknown,
            what,
            moves: false,
            inside: None,
        }
    }
}

/// The types of the values the operand `a` gives access to (`None`: not known).
fn given(flow: &LinkFlow, a: &Operand) -> Option<BTreeSet<TyId>> {
    let Some(p) = a.place() else { return Some(BTreeSet::new()) };
    reachable(flow.rel, flow.rel.place_ty(&flow.body.locals, p)?)
}

/// Whether the operand gives a callee write access, through a link in it, to a value that may hold an enum `pin`
/// freezes.
fn gives_write_access(flow: &LinkFlow, a: &Operand, pin: &Pin) -> bool {
    let ty = a.place().and_then(|p| flow.rel.place_ty(&flow.body.locals, p));
    let shared = ty.is_some_and(|ty| {
        matches!(flow.rel.kind(ty), TyKind::Link { mutable: false, .. } | TyKind::Slice { mutable: false, .. })
    });
    let frozen = |ty: &TyId| pin.enums.iter().any(|e| Written::holds(flow.rel, *ty, *e, false));
    !shared && given(flow, a).is_none_or(|types| types.iter().any(frozen))
}

/// The writes of a statement that may change the variant of an enum: of the places it overwrites, moves out of,
/// takes the value out of or destroys, and those of the destructors a destruction runs.
pub(super) fn written_by_statement<'a>(flow: &LinkFlow, st: &'a StatementKind) -> Vec<Written<'a>> {
    let at = |p: &'a Place, what: &str| Written::place(flow, p, format!("{what} {}", shown(flow, p)));
    let mut out = Vec::new();
    match st {
        StatementKind::Assign(dest, rv) => {
            out.push(at(dest, "overwriting"));
            let moves = rv.operands().into_iter().filter_map(moved);
            out.extend(moves.map(|p| at(p, "moving out of").moving()));
        }
        StatementKind::SetNone(p) => out.push(at(p, "taking the value out of")),
        StatementKind::Drop(p) => out.push(at(p, "destroying")),
        // (a local destroyed as a whole ends the links into it, which the lifetime analysis judges)
        StatementKind::DestroyGroup { places, .. } => {
            out.extend(places.iter().filter(|p| !p.projection.is_empty()).map(|p| at(p, "destroying")))
        }
        StatementKind::StorageLive(_)
        | StatementKind::StorageDead(_)
        | StatementKind::Rt(_)
        | StatementKind::EmptyObligation(_)
        | StatementKind::CondObligation(_)
        | StatementKind::ReleaseLocks { .. }
        | StatementKind::ReleaseInner { .. }
        | StatementKind::Nop
        | StatementKind::OverwriteEnd(_) => {}
    }
    // the destructors the destruction runs, given the destroyed value (a type that is not known may run any)
    for p in destroyed_values(st) {
        let what = || format!("destroying {} (whose destructor may write the enum)", shown(flow, p));
        match flow.rel.place_ty(&flow.body.locals, p) {
            Some(t) => {
                for d in flow.rel.destructors(t) {
                    out.extend(Written::callee(flow.rel, Some(d), what()));
                }
            }
            None => out.extend(Written::callee(flow.rel, None, what())),
        }
    }
    out
}

/// The writes of a call that may change the variant of an enum: of its destination and of the places it moves out
/// of, and those of the callee: by its write summary for a function, which covers what it writes through its
/// arguments, through globals and in the destructors it runs; by the links it is given for an intrinsic; anything
/// for a function value that is not known.
/// (`assigned`: the single assignments of the body.)
pub(super) fn written_by_call<'a>(
    program: &Program,
    flow: &LinkFlow,
    assigned: &SingleAssignments,
    t: &'a TerminatorKind,
) -> Vec<Written<'a>> {
    let TerminatorKind::Call { callee, args, destination, .. } = t else { return Vec::new() };
    let mut out = Vec::new();
    let what = format!("storing the result into {}", shown(flow, destination));
    out.push(Written::place(flow, destination, what));
    for p in args.iter().filter_map(moved) {
        out.push(Written::place(flow, p, format!("moving out of {}", shown(flow, p))).moving());
    }
    let called = |f: DefId| {
        let what = format!("calling `{}` (which may write the enum)", item_path(program, f));
        Written::callee(flow.rel, Some(f), what).map(|w| w.with_arguments(args))
    };
    match callee {
        Callee::Fn(f) => out.extend(called(*f)),
        // a task reaches the starter's storage only through what it is given (lent under a view until the join),
        // `sync` storage (written under its lock, which no pinning link outlives) and the starter's `@tls` globals
        // never (it has instances of its own)
        Callee::Spawn(spawn) => {
            let what = "starting a task (which may write the enum)".to_string();
            if let Some(mut w) = Written::callee(flow.rel, Some(spawn.func), what) {
                w.site = Site::Task(args.iter().map(|a| given(flow, a)).collect());
                out.push(w);
            }
        }
        Callee::Indirect(f) => out.extend(match known_function(assigned, f) {
            Some(f) => called(f),
            None => {
                let what = "calling a function value (which may write anything)".to_string();
                Some(Written::anything(what).with_arguments(args))
            }
        }),
        Callee::Intrinsic { kind, .. } => out.extend(written_by_intrinsic(flow, assigned, *kind, args)),
    }
    out
}

/// The function that the function value `f` is, if a variable with a single assignment holds it (a lambda without
/// captures that is called by its name).
fn known_function(assigned: &SingleAssignments, f: &Operand) -> Option<DefId> {
    let mut f = f;
    loop {
        match f {
            Operand::Const(Const::Fn(def)) => return Some(*def),
            Operand::Const(_) => return None,
            // (a single assignment never reads its own variable, so this ends)
            Operand::Copy(p) | Operand::Move(p) => match assigned.assignment(p.whole_local()?)?.0 {
                Rvalue::Use(value) => f = value,
                _ => return None,
            },
        }
    }
}

/// The writes of an intrinsic: through the mutable links it is given, for those that write there.
fn written_by_intrinsic<'a>(
    flow: &LinkFlow,
    assigned: &SingleAssignments,
    kind: Intrinsic,
    args: &'a [Operand],
) -> Vec<Written<'a>> {
    let rel = flow.rel;
    match kind {
        Intrinsic::Println
        | Intrinsic::Print
        | Intrinsic::Len
        | Intrinsic::Cancelled
        | Intrinsic::Ignore
        | Intrinsic::Unlinked
        | Intrinsic::Owns
        | Intrinsic::Unviewed
        | Intrinsic::Unlocked
        // (what a task writes is judged at its start: see `written_by_call`)
        | Intrinsic::Join
        | Intrinsic::Cancel
        // (lowering replaces it by statements)
        | Intrinsic::InPlace(_) => Vec::new(),
        Intrinsic::Cix(call) if call.op.is_pure() => Vec::new(),
        Intrinsic::Cix(_) => {
            vec![Written::anything(format!("calling `{}` (which may write anything)", kind.name()))]
        }
        Intrinsic::Replace | Intrinsic::Swap | Intrinsic::Push | Intrinsic::Pop | Intrinsic::Reserve => {
            let mut out = Vec::new();
            for a in args {
                let Some(p) = a.place() else { continue };
                // (a link of a type that is not known may be a mutable one to anything)
                let types = match rel.place_ty(&flow.body.locals, p).map(|ty| rel.kind(ty)) {
                    Some(TyKind::Link { mutable: true, target } | TyKind::Slice { mutable: true, elem: target }) => {
                        Some([*target].into())
                    }
                    Some(TyKind::Param { .. } | TyKind::Error) | None => None,
                    Some(_) => continue,
                };
                let temporary = p.whole_local().filter(|t| flow.body.local(*t).name.is_none());
                let shown = match temporary.and_then(|t| assigned.link(t)) {
                    Some((src, true)) => format!("`&mut {}`", flow.desc(src)),
                    Some((src, false)) => format!("`&{}`", flow.desc(src)),
                    None => rel.tcx.place_ref_in(flow.body, p),
                };
                let what = format!("calling `{}` with {shown}", kind.name());
                let through = Through::Arguments(std::slice::from_ref(a));
                out.push(Written { types, deep: true, through, ..Written::anything(what) });
            }
            out
        }
    }
}

/// The place `p` as a message names it: in backticks, or as a temporary value (or one behind a temporary link,
/// such as the result of an indexing operator).
fn shown(flow: &LinkFlow, p: &Place) -> String {
    let temporary =
        p.global.is_none() && p.local != RETURN_PLACE && flow.body.local(p.local).name.is_none();
    match (temporary, p.projection.is_empty()) {
        (true, true) => "a temporary value".to_string(),
        (true, false) => "a value behind a temporary link".to_string(),
        (false, _) => format!("`{}`", flow.desc(p)),
    }
}

/// The place an operand moves out of.
fn moved(o: &Operand) -> Option<&Place> {
    match o {
        Operand::Move(p) => Some(p),
        Operand::Copy(_) | Operand::Const(_) => None,
    }
}
