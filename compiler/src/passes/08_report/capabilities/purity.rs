//! The purity check (D213; book: `items/capabilities.md#pure-functions-pure`): a function declared `@pure` has no
//! side effects, so that conditions and `assume` may call it (`hbc::conditions` treats such a call as a value of its
//! arguments).
//!
//! The type checker enforces the rules it sees in the signature and the source: no mutable link parameter and no
//! `mut` receiver, no read of a global whose value may change, calls through function pointers only of `@pure`
//! function types (`type_checker::purity`). This check reads the MIR bodies of the monomorphized program, in every
//! mode and before hybrid borrow checking (the conditions analysis relies on it), so it sees every call, also the
//! implicit ones.
//!
//! **Sites** are what a body does itself that is a side effect. A body must not
//!
//! - write text, wait for a task, start one, acquire a lock, ask whether its task is cancelled or ask the memory
//!   predicates (their answers change without an argument changing), or call a `cix` operation that accesses memory
//!   (atomic, volatile and raw memory operations; the arithmetic ones are pure);
//! - read or write a global whose value may change: a `mut`, `@tls` or `sync` global, or one whose value holds an
//!   owner, a link, a raw pointer or a growable array (the memory it reaches may change);
//! - take a raw address or turn a value into a raw pointer: the result could depend on where a value is stored,
//!   not only on the value (the conditions analysis treats links to places with equal values as equal arguments),
//!   and a raw pointer made of a shared link is the start of every write through one (`hbc::shared_writes`);
//! - write a place reached through a shared link or slice, or make a mutable link to one. What a shared link reaches is
//!   frozen, so no program does (the type checker and MIR construction see to it); but everything else here relies on
//!   it, since a function that takes only shared links counts as one that writes nothing of its caller;
//! - learn whether an allocation failed (`try_push` and the like): that depends on how much memory is left;
//! - dereference a raw pointer, to read or to write: unsafe code could reach any memory through it. An `unsafe`
//!   block is allowed otherwise, so that unsafe pure operations keep a function pure;
//! - call a function without a body (a foreign function) that does not declare `@pure`, or call through a function
//!   pointer whose type does not promise `@pure`.
//!
//! **Calls** of functions with bodies (and the destructors that destructions run) pass the callee's sites on to the
//! caller, like the other capabilities (`hbc::call_summaries`): purity is the greatest fixpoint over the call graph,
//! so functions that call each other without a site are pure. A callee that declares `@pure` is checked where it
//! is declared and not followed.
//!
//! A function declared `@pure` must also not take a parameter that holds a mutable link (an instance of a generic
//! function, or a lambda converted to a `@pure` function type that captures a variable by mutable link). A function
//! without the attribute may: it changes only what its caller passes, and a pure caller can only pass links to its
//! own locals and the values moved into it. It may allocate and panic (`@noalloc` and `@nopanic` exclude those),
//! and it may change its own locals and the values moved into it. A generic function is checked for each instance;
//! an implementation of a `@pure` trait member is `@pure` itself and checked like a declared one.
//!
//! *What the conditions analysis relies on* ([`Purity::pure`]). A call of a pure function without mutable link
//! parameters changes no memory its caller can reach (it receives no mutable link and makes no writable pointer,
//! and everything it calls keeps that promise), and its result is a function of the values its arguments reach and
//! of constant globals: it reads no other storage.
//!
//! Each `@pure` function that breaks a rule is one error, with the attribute, its own sites (up to a limit) and, for
//! each call that leads to a site, the chain of calls down to it (D87). A call in a condition or an `assume` of a
//! function without the attribute ([`Typed::pure_uses`]) is an error if that function is not pure.

use std::collections::BTreeMap;

use crate::datastructures::capabilities::Capability;
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{Body, Callee, Operand, Place, Projection, RtOpKind, Rvalue, StatementKind, TerminatorKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::conditions::CondExpr;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::{PureUse, Typed};
use crate::datastructures::types::ty::TyKind;
use super::inferred;
use crate::passes::hbc::call_summaries::{self, Cause, Summary, Wording, known_calls};
use crate::passes::hbc::sorted_defs;
use crate::passes::hbc::summaries::destroyed_places;
use crate::passes::hbc::types::TypeRel;
use crate::passes::mir_build::{Freezer, TyCx};
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};
use crate::utils::items::{def_module, item_path};

/// At most this many sites and callees are labelled in one error.
const MAX_LABELS: usize = 6;

/// What a `@pure` function promises (the note of the errors).
const PURE_NOTE: &str = "a `@pure` function has no side effects: it writes nothing its caller can see, reads no \
                         mutable global, does no I/O, never waits or locks, nor does anything it calls, so that \
                         conditions and `assume` may call it";

/// The label of an allocation whose failure the program sees as a value (`try_push` and the like), so that a result can
/// depend on it. One that ends the program is allowed: then there is no result.
const REPORTS_FREE_MEMORY: &str = "reports whether enough memory is left, which may change between two calls with the same \
                                   arguments";

/// What a body does itself that is a side effect: where, and what (a label text).
struct Impurity {
    span: Span,
    what: String,
}

/// The result of the check.
pub struct Purity {
    /// one error per `@pure` function with side effects and per call in a condition of a function that has some
    pub diags: Vec<Diag>,
    /// the functions without side effects that take no mutable link, declared `@pure` or not: what
    /// [`Typed::pure_fns`] holds for hybrid borrow checking
    pub pure: FxHashSet<DefId>,
    /// the functions with side effects (themselves or through a call), with why: for the language server
    /// ([`reasons`])
    pub(crate) impure: Summary<()>,
}

/// Checks the `@pure` functions and the calls in conditions of the program's `bodies`.
pub fn check(program: &Program, typed: &Typed, bodies: &FxHashMap<DefId, Body>) -> Purity {
    let tcx = TyCx::new(program, typed);
    let rel = TypeRel::new(&tcx);
    let own = |b: &Body| impurities(&rel, bodies, b).into_iter().map(|i| ((), i.span)).collect();
    let summary = call_summaries::summarize(&rel, bodies, &own, &|g| declares_pure(typed, g));
    let check = Check { program, typed, rel: &rel, bodies, summary };
    let mut diags: Vec<Diag> = sorted_defs(bodies)
        .into_iter()
        .filter(|f| declares_pure(typed, *f))
        .filter_map(|f| check.violation(f))
        .collect();
    let mut seen = FxHashSet::default();
    for u in &typed.pure_uses {
        if seen.insert((u.module, u.span, u.callee)) && !check.is_pure(u.callee) {
            diags.push(check.impure_use(u));
        }
    }
    let inferred = bodies.iter().filter(|(f, b)| check.is_pure(**f) && mutable_link_params(&rel, b).is_empty());
    let declared = typed.fns.iter().filter(|(_, s)| s.caps.caps.contains(Capability::Pure));
    let pure = inferred.map(|(f, _)| *f).chain(declared.map(|(f, _)| *f)).collect();
    Purity { diags, pure, impure: check.summary }
}

/// Why each function with a body that is not pure ([`Typed::pure_fns`]) is not, in one line
/// (`inferred::reason`): its first side effect, the call through which it has one (`impure`: [`Purity::impure`]) or
/// its first parameter that holds a mutable link.
pub(crate) fn reasons(
    program: &Program,
    typed: &Typed,
    bodies: &FxHashMap<DefId, Body>,
    impure: &Summary<()>,
) -> FxHashMap<DefId, String> {
    let tcx = TyCx::new(program, typed);
    let rel = TypeRel::new(&tcx);
    let reason = |f: DefId, body: &Body| match impure.get(&f).and_then(|m| m.get(&())) {
        Some(cause) => {
            let sites = impurities(&rel, bodies, body);
            let site = |span: Span| sites.iter().find(|s| s.span == span);
            let here = |span: Span| site(span).map_or("has side effects".into(), |s| s.what.clone());
            Some(inferred::reason(program, f, *cause, &here, "has side effects"))
        }
        None => {
            let param = mutable_link_params(&rel, body).into_iter().next()?;
            Some(inferred::reason(program, f, Cause::Here(param.span), &|_| param.what.clone(), "has side effects"))
        }
    };
    let impure_fns = bodies.iter().filter(|(f, _)| !typed.pure_fns.contains(f));
    impure_fns.filter_map(|(f, body)| Some((*f, reason(*f, body)?))).collect()
}

/// Whether the function declares `@pure`: by the attribute, by implementing a `@pure` trait member, or as a lambda
/// converted to a `@pure` function type.
fn declares_pure(typed: &Typed, f: DefId) -> bool {
    typed.fns.get(&f).is_some_and(|s| s.caps.caps.contains(Capability::Pure))
}

/// Drops the preconditions of library functions that call a function with side effects in this program, from the
/// signatures in `typed` (`pure`: the pure functions, [`Purity::pure`]); whether it dropped one. A precondition of the
/// library may call a generic function without `@pure` (`Map.index`: `this.contains(key)`), whose purity depends on
/// the type arguments (`Hash` of the key type); an instance where the call has side effects has no precondition, and
/// MIR construction must run again: then no call checks it and the function's body does not rely on it.
pub fn drop_impure_preconditions(program: &Program, typed: &mut Typed, pure: &FxHashSet<DefId>) -> bool {
    let library = |f: DefId| program.module(program.def(f).module).is_library();
    let impure = |c: &CondExpr| c.called_fns().iter().any(|g| !pure.contains(g));
    let mut dropped = false;
    for (_, sig) in typed.fns.iter_mut().filter(|(f, _)| library(**f)) {
        for p in &mut sig.params {
            if p.cond.as_ref().is_some_and(|c| impure(&c.expr)) {
                p.cond = None;
                dropped = true;
            }
        }
    }
    dropped
}

/// The check, with the summary of the functions that have side effects (themselves or through their callees).
struct Check<'c> {
    program: &'c Program,
    typed: &'c Typed,
    rel: &'c TypeRel<'c>,
    bodies: &'c FxHashMap<DefId, Body>,
    summary: Summary<()>,
}

impl Check<'_> {
    /// Whether `f` has no side effects: a function with a body without sites that calls only such functions, or one
    /// that declares `@pure` (checked at its declaration).
    fn is_pure(&self, f: DefId) -> bool {
        match self.bodies.contains_key(&f) {
            true => declares_pure(self.typed, f) || !self.summary.contains_key(&f),
            false => declares_pure(self.typed, f),
        }
    }

    /// Whether a call of `g` passes side effects on to its caller: `g` has some and does not declare `@pure`.
    fn breaks(&self, g: DefId) -> bool {
        self.summary.contains_key(&g) && !declares_pure(self.typed, g)
    }

    /// The error of the `@pure` function `f`, if it has side effects.
    fn violation(&self, f: DefId) -> Option<Diag> {
        let (program, typed) = (self.program, self.typed);
        let body = &self.bodies[&f];
        let mut own = mutable_link_params(self.rel, body);
        if !own.is_empty() {
            own.extend(copied_link(self.rel, body));
        }
        own.extend(impurities(self.rel, self.bodies, body));
        let callees = self.impure_callees(body);
        if own.is_empty() && callees.is_empty() {
            return None;
        }
        let module = def_module(program, f);
        let name = item_path(program, f);
        let decl = &typed.fns[&f].caps;
        let msg = match (decl.attr(Capability::Pure), decl.pure_member) {
            (Some(_), _) => format!("`{name}` is declared `@pure`, but it has side effects"),
            (None, Some(m)) => {
                format!("`{name}` implements `{}`, which is declared `@pure`, but it has side effects", item_path(program, m))
            }
            (None, None) => "this lambda is converted to a `@pure` function type, but it has side effects".to_string(),
        };
        let mut d = Diag::error(module, program.def(f).span, msg);
        if let Some(at) = decl.attr(Capability::Pure) {
            d = d.label(module, at, "`@pure` is declared here");
        } else if let Some(m) = decl.pure_member {
            d = d.label(def_module(program, m), program.def(m).span, "the trait member is declared `@pure` here");
        }
        for site in own.iter().take(MAX_LABELS) {
            d = d.label(module, site.span, site.what.clone());
        }
        for (g, span) in callees.iter().take(MAX_LABELS) {
            let callee = item_path(program, *g);
            d = d.label(module, *span, format!("`{name}` calls `{callee}` here, which has side effects"));
            d = self.explain(*g, d);
        }
        let hidden = own.len().saturating_sub(MAX_LABELS) + callees.len().saturating_sub(MAX_LABELS);
        if hidden > 0 {
            d = d.note(format!("{hidden} more side effects of `{name}` are not shown here"));
        }
        let d = d.note(PURE_NOTE);
        let asks_for_memory = |g: &DefId| self.reports_free_memory(*g);
        if own.iter().all(|s| s.what == REPORTS_FREE_MEMORY) && callees.keys().all(asks_for_memory) {
            return Some(d.hint(
                "use the function without `try_` (`push` instead of `try_push`), which ends the program if no memory is left, \
                 or remove `@pure`",
            ));
        }
        Some(match callees.keys().next() {
            Some(g) => d.hint(format!(
                "move the side effect out of `{}` (the labels lead to it) or out of `{name}`, or remove `@pure`",
                item_path(program, *g)
            )),
            None => d.hint(format!("move the effect out of `{name}` (to its caller), or remove `@pure`")),
        })
    }

    /// Whether the side effect of `f`, or of the function it gets it from, is that it reports a failed allocation.
    fn reports_free_memory(&self, mut f: DefId) -> bool {
        let mut seen = FxHashSet::default();
        while seen.insert(f) {
            match self.summary.get(&f).and_then(|m| m.get(&())) {
                Some(Cause::Calls(_, g)) => f = *g,
                Some(Cause::Here(span)) => {
                    let sites = impurities(self.rel, self.bodies, &self.bodies[&f]);
                    return sites.iter().any(|s| s.span == *span && s.what == REPORTS_FREE_MEMORY);
                }
                None => return false,
            }
        }
        false
    }

    /// The error of the call `u` in a condition of a function that has side effects.
    fn impure_use(&self, u: &PureUse) -> Diag {
        let program = self.program;
        let name = item_path(program, u.callee);
        let d = Diag::error(u.module, u.span, format!("this condition calls `{name}`, which has side effects"));
        let d = match self.bodies.contains_key(&u.callee) {
            true => self.explain(u.callee, d),
            false => d.label(
                def_module(program, u.callee),
                program.def(u.callee).span,
                format!("`{name}` is declared here; its body is not part of the program, so it is not known to be pure"),
            ),
        };
        d.note(
            "the compiler reasons about a condition without running it (and `assume` runs it as a check): a function \
             it calls must have no side effects, nor anything that function calls",
        )
        .hint(format!("remove the side effect from `{name}` (the labels lead to it), or mark `{name}` `@pure` to have it checked at its declaration"))
    }

    /// The callees of `body` (also destructors) that pass side effects on to it, each with the span of one call.
    fn impure_callees(&self, body: &Body) -> BTreeMap<DefId, Span> {
        let mut out = BTreeMap::new();
        for (span, g) in known_calls(self.rel, body) {
            if self.breaks(g) {
                out.entry(g).or_insert(span);
            }
        }
        out
    }

    /// `d` with the chain of calls from `g` down to a site, as labels.
    fn explain(&self, g: DefId, d: Diag) -> Diag {
        let here = |f: DefId, span: Span, name: &str| {
            let sites = impurities(self.rel, self.bodies, &self.bodies[&f]);
            let what = sites.into_iter().find(|s| s.span == span).map(|s| s.what);
            format!("in `{name}`: {}", what.unwrap_or_else(|| "has side effects".into()))
        };
        let w = Wording { here: &here, which: "has side effects" };
        call_summaries::explain(self.program, &self.summary, (g, &()), &w, d)
    }
}

/// The sites of the body, in the order of its blocks (not the mutable link parameters: [`mutable_link_params`]).
fn impurities(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>, body: &Body) -> Vec<Impurity> {
    let mut out = Vec::new();
    for bb in &body.blocks {
        for st in &bb.statements {
            statement_impurities(rel, bodies, body, &st.kind, st.origin.span, &mut out);
        }
        let span = bb.terminator.origin.span;
        let operands: Vec<&Operand> = match &bb.terminator.kind {
            TerminatorKind::If { cond: o, .. } | TerminatorKind::Switch { value: o, .. } => vec![o],
            TerminatorKind::PanicError { error, text, .. } => std::iter::once(error).chain(text).collect(),
            _ => Vec::new(),
        };
        out.extend(changing_globals(rel, operands.into_iter().filter_map(Operand::place), span));
        let TerminatorKind::Call { callee, args, destination, .. } = &bb.terminator.kind else { continue };
        let places: Vec<&Place> = args.iter().filter_map(Operand::place).chain(std::iter::once(destination)).collect();
        if places.iter().any(|p| through_raw_pointer(rel, body, p)) {
            out.push(raw_deref(span));
        }
        let callee_place = match callee {
            Callee::Indirect(o) => o.place(),
            _ => None,
        };
        out.extend(changing_globals(rel, places.into_iter().chain(callee_place), span));
        let resized = match callee {
            Callee::Intrinsic { kind: Intrinsic::Push | Intrinsic::Pop, .. } => args.first().and_then(Operand::place),
            _ => None,
        };
        out.extend(frozen_writes(rel, body, std::iter::once(destination).chain(resized), span));
        out.extend(call_impurity(rel, bodies, body, callee).map(|what| Impurity { span, what }));
    }
    out
}

/// The sites of a statement at `span`, appended to `out`.
fn statement_impurities(
    rel: &TypeRel,
    bodies: &FxHashMap<DefId, Body>,
    body: &Body,
    st: &StatementKind,
    span: Span,
    out: &mut Vec<Impurity>,
) {
    let typed = rel.tcx.typed;
    let places: Vec<&Place> = match st {
        StatementKind::Assign(dest, rv) => {
            std::iter::once(dest).chain(rv.operands().into_iter().filter_map(Operand::place)).chain(rv.place()).collect()
        }
        StatementKind::SetNone(p) | StatementKind::Drop(p) => vec![p],
        StatementKind::DestroyGroup { places, .. } => places.iter().collect(),
        _ => Vec::new(),
    };
    if places.iter().any(|p| through_raw_pointer(rel, body, p)) {
        out.push(raw_deref(span));
    }
    out.extend(changing_globals(rel, places.into_iter(), span));
    out.extend(frozen_writes(rel, body, written_places(st).into_iter(), span));
    let what = match st {
        StatementKind::Assign(_, Rvalue::RawAddr { .. }) => {
            Some("takes a raw address, so its result could depend on where a value is stored")
        }
        StatementKind::Assign(_, Rvalue::Cast(o, to)) if o.place().is_some() && matches!(rel.kind(*to), TyKind::Raw { .. }) => {
            Some("turns a value into a raw pointer, which unsafe code could write through")
        }
        StatementKind::Rt(op) if matches!(op.kind, RtOpKind::AcquireLocks { .. } | RtOpKind::InnerLock { .. }) => {
            Some("acquires a lock (a `lock` block)")
        }
        _ => None,
    };
    out.extend(what.map(|w| Impurity { span, what: w.into() }));
    // a destructor with a body is followed like a call (`call_summaries::known_calls`)
    for p in destroyed_places(st).map(|(ps, _)| ps).unwrap_or_default() {
        let destructors = rel.place_ty(&body.locals, p).map(|t| rel.destructors(t)).unwrap_or_default();
        for d in destructors.into_iter().filter(|d| !bodies.contains_key(d) && !declares_pure(typed, *d)) {
            let what = format!("runs the destructor `{}`, which has no body and is not `@pure`", item_path(rel.tcx.program, d));
            out.push(Impurity { span, what });
        }
    }
}

/// The sites of the accesses at `span` to the `places` that lie in globals whose value may change.
fn changing_globals<'p>(rel: &TypeRel, places: impl Iterator<Item = &'p Place>, span: Span) -> Vec<Impurity> {
    let mut found: Vec<DefId> = places.filter_map(|p| p.global).filter(|g| !constant_global(rel, *g)).collect();
    found.dedup();
    found
        .into_iter()
        .map(|g| {
            let what = format!("accesses the global `{}`, whose value may change", item_path(rel.tcx.program, g));
            Impurity { span, what }
        })
        .collect()
}

/// The places a statement writes, links mutably or destroys.
fn written_places(st: &StatementKind) -> Vec<&Place> {
    match st {
        StatementKind::Assign(dest, rv) => std::iter::once(dest).chain(rv.mutably_linked_place()).collect(),
        StatementKind::SetNone(p) | StatementKind::Drop(p) => vec![p],
        StatementKind::DestroyGroup { places, .. } => places.iter().collect(),
        _ => Vec::new(),
    }
}

/// The sites of the writes at `span` to the `places` that are reached through a shared link or slice.
fn frozen_writes<'p>(
    rel: &TypeRel,
    body: &Body,
    mut places: impl Iterator<Item = &'p Place>,
    span: Span,
) -> Option<Impurity> {
    let shared = |p: &Place| match rel.tcx.freezer(&body.locals, p)? {
        Freezer::Handle(t) if matches!(rel.kind(t), TyKind::Link { .. } | TyKind::Slice { .. }) => Some(t),
        _ => None,
    };
    let link = places.find_map(shared)?;
    let what = format!("writes a value that is reached through the shared link `{}`", rel.name(link));
    Some(Impurity { span, what })
}

/// Whether the value of the global `g` never changes: it is neither `mut`, `@tls` nor `sync`, and it holds no owner,
/// link, raw pointer, growable array or function pointer (what those reach may change).
fn constant_global(rel: &TypeRel, g: DefId) -> bool {
    let typed = rel.tcx.typed;
    if typed.mut_statics.contains(&g) || typed.sync_statics.contains(&g) || typed.tls_statics.contains(&g) {
        return false;
    }
    let indirect = |k: &TyKind| {
        matches!(
            k,
            TyKind::Owner { .. }
                | TyKind::Link { .. }
                | TyKind::Slice { .. }
                | TyKind::Raw { .. }
                | TyKind::Buffer(_)
                | TyKind::Sync { .. }
                | TyKind::Fn(_)
                | TyKind::Param { .. }
        )
    };
    let known = typed.statics.contains_key(&g) || typed.unknown_statics.contains_key(&g);
    known && !rel.tcx.reaches(rel.tcx.static_ty(g), true, &indirect)
}

/// What a call of `callee` does itself that is a side effect. A call of a function with a body is no site: its
/// sites count for the caller ([`call_summaries::summarize`]).
fn call_impurity(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>, body: &Body, callee: &Callee) -> Option<String> {
    let typed = rel.tcx.typed;
    match callee {
        Callee::Fn(g) if !bodies.contains_key(g) && !declares_pure(typed, *g) => {
            let name = item_path(rel.tcx.program, *g);
            let foreign = if typed.fns.get(g).is_some_and(|s| s.is_extern) { "a foreign function" } else { "a function without a body" };
            Some(format!("calls `{name}`, {foreign} not declared `@pure`"))
        }
        Callee::Fn(_) => None,
        Callee::Indirect(op) => {
            let ty = op.place().and_then(|p| rel.place_ty(&body.locals, p));
            let pure = matches!(ty.map(|t| rel.kind(t)), Some(TyKind::Fn(f)) if f.caps.contains(Capability::Pure));
            let name = ty.map(|t| rel.name(t)).unwrap_or_else(|| "fn".into());
            (!pure).then(|| format!("calls through a pointer of type `{name}`, which does not promise `@pure`"))
        }
        Callee::Spawn(_) => Some("starts a task (a `context` block)".into()),
        Callee::Intrinsic { kind, .. } => impure_intrinsic(*kind),
    }
}

/// The impurity of a dereference of a raw pointer at `span`.
fn raw_deref(span: Span) -> Impurity {
    Impurity { span, what: "dereferences a raw pointer (unsafe code may read or write any memory through it)".into() }
}

/// Whether the place is reached through a raw pointer.
fn through_raw_pointer(rel: &TypeRel, body: &Body, p: &Place) -> bool {
    (0..p.projection.len()).filter(|k| p.projection[*k] == Projection::Deref).any(|k| {
        let holder = Place { projection: p.projection[..k].to_vec(), ..p.clone() };
        rel.place_ty(&body.locals, &holder).is_some_and(|t| matches!(rel.kind(t), TyKind::Raw { .. }))
    })
}

/// What the intrinsic does that a `@pure` function must not, if anything. `replace`, `swap`, `push` and `pop` only
/// change what the function's own mutable links reach: its own locals and the values moved into it.
fn impure_intrinsic(kind: Intrinsic) -> Option<String> {
    let what = match kind {
        Intrinsic::Print | Intrinsic::Println => "writes text (I/O)".to_string(),
        Intrinsic::Reserve => REPORTS_FREE_MEMORY.to_string(),
        Intrinsic::Join | Intrinsic::Cancel => format!("waits for a task to end (`{}`)", kind.name()),
        Intrinsic::Cancelled => {
            "asks whether its task is cancelled, which may change between two calls with the same arguments".into()
        }
        k if k.is_memory_predicate() => format!(
            "asks the memory predicate `{}`, whose answer may change between two calls with the same arguments",
            k.name()
        ),
        Intrinsic::Cix(call) if !call.op.is_pure() => {
            format!("calls the `cix` operation `{}` (an atomic, volatile or raw memory access)", kind.name())
        }
        _ => return None,
    };
    Some(what)
}

/// The parameters that hold a mutable link: of an instance of a generic function whose type arguments are or
/// contain mutable links, of a lambda that captures a variable by mutable link, or of a function without `@pure`.
/// (The type checker reports those of the declared signature of a `@pure` function.)
fn mutable_link_params(rel: &TypeRel, body: &Body) -> Vec<Impurity> {
    let writable = |k: &TyKind| {
        rel.tcx.writable_target(k).is_some() || matches!(k, TyKind::Sync { writable: true, .. })
    };
    (1..=body.arg_count)
        .filter_map(|i| {
            let d = &body.locals[i];
            let ty = rel.tcx.find_stored(d.ty, true, &writable)?;
            let name = d.name.clone().unwrap_or_else(|| format!("#{i}"));
            let what = format!("takes `{name}`, which holds the mutable link `{}`", rel.name(ty));
            Some(Impurity { span: d.span, what })
        })
        .collect()
}

/// The first copy of a mutable link out of a parameter, such as the variable of a loop over links: why a lambda captures a
/// variable by mutable link that it does not write. (A copy that only reads, to a `&T`, is none.)
fn copied_link(rel: &TypeRel, body: &Body) -> Option<Impurity> {
    let stores_links = |p: &Place| {
        rel.place_ty(&body.locals, p).is_some_and(|ty| rel.tcx.stores_mutable_handles(ty))
    };
    let of_param = |p: &Place| {
        p.global.is_none() && (1..=body.arg_count).contains(&(p.local.0 as usize)) && !p.projection.is_empty()
    };
    body.blocks.iter().flat_map(|bb| &bb.statements).find_map(|st| {
        let StatementKind::Assign(dest, Rvalue::Use(Operand::Copy(p))) = &st.kind else { return None };
        if !of_param(p) || !stores_links(p) || !stores_links(dest) {
            return None;
        }
        let name = body.locals[p.local.0 as usize].name.as_ref()?;
        let what = format!(
            "copies a mutable link out of `{name}`, which allows writes (a loop `for &x in ..` links to the elements \
             instead)"
        );
        Some(Impurity { span: st.origin.span, what })
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::datastructures::library::LibraryFns;
    use crate::passes::resolver::load_source;
    use crate::passes::type_checker::check_program;
    use crate::passes::{mir_build, monomorphization};
    use crate::utils::diag::Diags;

    /// The purity errors of `src`, which must pass the passes before.
    fn errors(src: &str) -> Vec<Diag> {
        let mut diags = Diags::default();
        let mut program = load_source(src, &mut diags);
        let typed = check_program(&program, &mut diags);
        let front: Vec<&String> = diags.errors().map(|d| &d.msg).collect();
        assert!(front.is_empty(), "front end errors: {front:#?}");
        let (mut typed, mono) = monomorphization::run(&mut program, typed, LibraryFns::Reached);
        assert!(mono.is_empty(), "{mono:#?}");
        assert!(mir_build::lift(&mut program, &mut typed).is_empty());
        let mir = mir_build::build(&program, &typed);
        check(&program, &typed, &mir.bodies).diags
    }

    /// The one error of `src`: its message contains `msg`, and it has a label containing each of `labels`.
    #[track_caller]
    fn impure(src: &str, msg: &str, labels: &[&str]) -> Diag {
        let errors = errors(src);
        assert_eq!(errors.len(), 1, "{errors:#?}");
        let d = errors.into_iter().next().unwrap();
        assert!(d.msg.contains(msg), "expected {msg:?} in {:?}", d.msg);
        for l in labels {
            assert!(d.labels.iter().any(|x| x.msg.contains(l)), "expected a label {l:?} in {:#?}", d.labels);
        }
        d
    }

    #[test]
    fn pure_functions_may_allocate_panic_and_change_their_locals() {
        let src = "@pure\nu32 sum([]u32 xs) {\n mut [u32] copy = new [u32]\n for x in xs { copy.push(x) }\n \
                   mut u32 s = 0\n for x in copy { s += x }\n s\n}\n\
                   @pure\nu32 first([]u32 xs) { xs[0] }\n\
                   u8 main() { [u32; 2] a = [1, 2]\n (sum(a[..]) + first(a[..])) as u8 }";
        assert!(errors(src).is_empty(), "{:#?}", errors(src));
    }

    /// Purity follows calls: a helper without the attribute keeps a `@pure` caller pure if it has no side effects,
    /// also in an implementation of `Eq::eq` (a `@pure` trait member) and in a recursion.
    #[test]
    fn pure_functions_may_call_helpers_without_side_effects() {
        let helper = "u32 helper(u32 x) { x + 1 }\n@pure\nu32 f(u32 x) { helper(x) }\nu8 main() { f(1) as u8 }";
        assert!(errors(helper).is_empty(), "{:#?}", errors(helper));
        let eq = "struct P(u32 a)\nimpl P {\n u1 .zero() { this.a == 0 }\n}\n\
                  impl Eq for P {\n u1 .eq(&P o) { this.zero() == o.zero() && this.a == o.a }\n}\n\
                  u8 main() { if P(1) == P(1) { 0 } else { 1 } }";
        assert!(errors(eq).is_empty(), "{:#?}", errors(eq));
        let even_odd = "u1 even(u32 n) { if n == 0 { true } else { odd(n - 1) } }\n\
                        u1 odd(u32 n) { if n == 0 { false } else { even(n - 1) } }\n\
                        @pure\nu1 f(u32 n) { even(n) }\nu8 main() { f(3) as u8 }";
        assert!(errors(even_odd).is_empty(), "{:#?}", errors(even_odd));
        // changing what the caller's own mutable link reaches is no side effect for the caller
        let local = "u0 bump(&mut u32 x) { *x += 1 }\n@pure\nu32 f(u32 n) { mut m := n\n bump(&mut m)\n m }\n\
                     u8 main() { f(1) as u8 }";
        assert!(errors(local).is_empty(), "{:#?}", errors(local));
    }

    /// Whether memory is left may change between two calls, so a result must not depend on it.
    #[test]
    fn pure_functions_do_not_catch_failed_allocations() {
        let used = ["v.try_push(1)", "v.try_reserve(9)", "v.try_append([1u8])"];
        for call in used {
            let src = format!("@pure\nusize f() {{ mut v := new [u8]\n {call} catch {{ return 9 }}\n 1 }}\nu8 main() {{ f() as u8 }}");
            let d = impure(&src, "`f` is declared `@pure`, but it has side effects", &["reports whether enough memory is left"]);
            assert!(d.hints().iter().any(|h| h.contains("`push` instead of `try_push`")), "{d:#?}");
        }
        let condition = "usize f(usize n) { mut v := new [u8]\n v.try_reserve(n) catch { return 9 }\n 1 }\n\
                         u32 at([]u32 xs, usize n: f(n) < xs.len) { xs[0] }\nu8 main() { at([1u32, 2], 3) as u8 }";
        impure(condition, "this condition calls `f`, which has side effects", &["reports whether enough memory is left"]);
    }

    /// A side effect deep in a chain of helpers: the error shows every call down to the site.
    #[test]
    fn side_effects_of_helpers_are_shown_with_their_chain() {
        let src = "use std.io\nu0 log(u32 x) { io::println(f\"{x}\") }\nu32 step(u32 x) { log(x)\n x + 1 }\n\
                   u32 helper(u32 x) { step(x) }\n@pure\nu32 f(u32 x) { helper(x) }\nu8 main() { f(1) as u8 }";
        let d = impure(
            src,
            "`f` is declared `@pure`, but it has side effects",
            &[
                "`@pure` is declared here",
                "`f` calls `helper` here, which has side effects",
                "`helper` calls `step` here",
                "`step` calls `log` here",
                "in `log`: writes text (I/O)",
            ],
        );
        assert!(d.hints().iter().any(|h| h.contains("move the side effect out of `helper`")), "{:?}", d.hints());
        let eq = "use std.io\nstruct P(u32 a)\nu1 same(u32 a, u32 b) { io::println(\"eq\")\n a == b }\n\
                  impl Eq for P {\n u1 .eq(&P o) { same(this.a, o.a) }\n}\nu8 main() { if P(1) == P(1) { 0 } else { 1 } }";
        impure(eq, "which is declared `@pure`, but it has side effects", &["calls `same` here", "in `same`: writes text"]);
        let global = "@tls\nmut u32 COUNT = 0\nu32 count() { COUNT }\n@pure\nu32 f() { count() }\nu8 main() { f() as u8 }";
        impure(global, "has side effects", &["in `count`: accesses the global `COUNT`, whose value may change"]);
    }

    /// A condition may call a function without `@pure` that has no side effects; one with side effects is an error
    /// at the call, with the chain down to the side effect.
    #[test]
    fn conditions_call_only_functions_without_side_effects() {
        let ok = "u1 even(u32 n) { n % 2 == 0 }\nu32 half(u32 n: even(n)) { n / 2 }\n\
                  u8 main() { if even(4) { half(4) as u8 } else { 0 } }";
        assert!(errors(ok).is_empty(), "{:#?}", errors(ok));
        let src = "use std.io\nu1 even(u32 n) { io::println(\"x\")\n n % 2 == 0 }\nu32 half(u32 n: even(n)) { n / 2 }\n\
                   u8 main() { 0 }";
        impure(src, "this condition calls `even`, which has side effects", &["in `even`: writes text (I/O)"]);
    }

    #[test]
    fn foreign_functions_declare_purity() {
        let ext = "extern \"C\" {\n i32 abs(i32 x)\n}\n@pure\ni32 f(i32 x) { unsafe abs(x) }\nu8 main() { f(1) as u8 }";
        impure(ext, "has side effects", &["calls `abs`, a foreign function not declared `@pure`"]);
        let declared = "extern \"C\" {\n @pure\n i32 abs(i32 x)\n}\n@pure\ni32 f(i32 x) { unsafe abs(x) }\nu8 main() { f(1) as u8 }";
        assert!(errors(declared).is_empty());
    }

    #[test]
    fn pure_functions_do_no_io_never_wait_and_never_lock() {
        impure("use std.io\n@pure\nu0 f() { io::println(\"x\") }\nu8 main() { f()\n 0 }", "has side effects", &["writes text (I/O)"]);
        impure(
            "use std.thread\n@pure\nu32 f() { p := thread::spawn { 1u32 }\n p->join() }\nu8 main() { f() as u8 }",
            "has side effects",
            &["starts a task", "waits for a task to end"],
        );
        impure(
            "@pure\nu32 f() {\n sync u32 c = 0\n lock c as mut v { v += 1 }\n 0\n}\nu8 main() { f() as u8 }",
            "has side effects",
            &["acquires a lock"],
        );
    }

    #[test]
    fn pure_functions_do_not_use_raw_pointers() {
        impure("@pure\nu8 f(#u8 p) { unsafe { *p } }\nu8 main() { 0 }", "has side effects", &["dereferences a raw pointer"]);
        impure("@pure\nusize f(&u8 p) { (p as #u8) as usize }\nu8 main() { 0 }", "has side effects", &["into a raw pointer"]);
    }

    #[test]
    fn implementations_and_lambdas_are_checked_like_declared_functions() {
        let eq = "use std.io\nstruct P(u32 a)\nimpl Eq for P {\n u1 .eq(&P o) { io::println(\"eq\")\n this.a == o.a }\n}\n\
                  u8 main() { if P(1) == P(1) { 0 } else { 1 } }";
        impure(eq, "which is declared `@pure`, but it has side effects", &["writes text (I/O)", "the trait member is declared `@pure` here"]);
        let lambda = "use std.io\nu8 main() {\n @pure fn u0 () f = () => io::println(\"x\")\n f()\n 0\n}";
        impure(lambda, "this lambda is converted to a `@pure` function type, but it has side effects", &["writes text"]);
    }
}
