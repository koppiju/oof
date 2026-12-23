//! Which functions are run: functions of the program (not of liboof, not instances of generic functions) whose
//! parameters are all integers, at least one with a precondition that can be evaluated on the parameter values, that
//! are pure, and that may panic (themselves or through what they call).
//!
//! *Pure* is the inferred purity of D213 ([`Typed::pure_fns`]): the function, and everything it calls, does no I/O,
//! never waits, locks or starts a task, reads no global whose value may change and writes nothing its caller can
//! see. So a run affects nothing outside the probe process, its result depends on its input alone, and the runs of
//! one process do not see each other. Since the probe process initializes the globals before the first run, nothing
//! is run if the initializer of a global is not pure.

use super::PLAN;
use crate::testing::domain;
use crate::datastructures::capabilities::Capability;
use crate::datastructures::ir::mir::Body;
use crate::datastructures::types::conditions::{CondExpr, Condition, TermBase};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::{FnSig, Typed};
use crate::datastructures::types::ty::{IntTy, TyKind};
use crate::passes::hbc::HbcOutput;
use crate::passes::hbc::call_summaries;
use crate::passes::hbc::sorted_defs;
use crate::passes::hbc::types::TypeRel;
use crate::passes::mir_build::TyCx;
use crate::passes::report::capabilities::sites::Sites;
use crate::passes::resolver::Program;
use crate::utils::fx_hash::FxHashMap;
use crate::utils::items::def_module;

/// At most this many parameters (the runner's limit is higher).
const MAX_ARITY: usize = 4;

/// A function to run.
#[derive(Debug)]
pub(super) struct Candidate<'t> {
    pub def: DefId,
    /// the names and types of the parameters
    pub params: Vec<(String, IntTy)>,
    /// the preconditions of the parameters that have one
    pub conds: Vec<&'t Condition>,
    pub inputs: domain::Inputs,
}

impl Candidate<'_> {
    /// Whether the preconditions admit `input`.
    pub fn admits(&self, input: &[i128]) -> bool {
        admits(&self.conds, input)
    }
}

/// Whether the preconditions `conds` admit `input`.
fn admits(conds: &[&Condition], input: &[i128]) -> bool {
    conds.iter().all(|c| c.expr.eval(&|b| input.get(b.arg()?).copied()) == Some(true))
}

/// The functions to run, in the order of their definitions. `bodies` are the bodies after hybrid borrow checking,
/// `hbc` what it found.
pub(super) fn select<'t>(
    program: &Program,
    typed: &'t Typed,
    bodies: &FxHashMap<DefId, Body>,
    hbc: &HbcOutput,
) -> Vec<Candidate<'t>> {
    if !globals_pure(typed, bodies) {
        return Vec::new();
    }
    let tcx = TyCx::new(program, typed);
    let rel = TypeRel::new(&tcx);
    let mut out: Vec<Candidate> = sorted_defs(bodies)
        .into_iter()
        .filter(|f| typed.pure_fns.contains(f))
        .filter_map(|f| candidate(program, typed, &rel, &bodies[&f]))
        .collect();
    if !out.is_empty() {
        let panics = may_panic(typed, &rel, bodies, hbc);
        out.retain(|c| panics.contains_key(&c.def));
    }
    out
}

/// Whether the initializers of the globals (with `bodies`) are pure: then a run of a pure function sees the same
/// globals whatever ran before it (also for `oofc check-fn`).
pub(crate) fn globals_pure(typed: &Typed, bodies: &FxHashMap<DefId, Body>) -> bool {
    typed.statics.keys().filter(|g| bodies.contains_key(g)).all(|g| typed.pure_fns.contains(g))
}

/// The functions that may panic, themselves or through what they call (a function that declares `@nopanic` is
/// checked where it is declared).
fn may_panic(
    typed: &Typed,
    rel: &TypeRel,
    bodies: &FxHashMap<DefId, Body>,
    hbc: &HbcOutput,
) -> call_summaries::Summary<()> {
    let finder = Sites::new(rel, hbc, bodies);
    let own = |b: &Body| finder.of(b).into_iter().filter(|s| s.cap == Capability::NoPanic).map(|s| ((), s.span)).collect();
    let declares = |g: DefId| typed.fns.get(&g).is_some_and(|s| s.caps.caps.contains(Capability::NoPanic));
    call_summaries::summarize(rel, bodies, &own, &declares)
}

/// The candidate for `body` if its function is one of the program's own with integer parameters and an evaluable
/// precondition (whether it may panic aside).
fn candidate<'t>(program: &Program, typed: &'t Typed, rel: &TypeRel, body: &Body) -> Option<Candidate<'t>> {
    let f = body.owner;
    let sig = typed.fns.get(&f)?;
    let own = (f.0 as usize) < program.defs.len() && !program.module(def_module(program, f)).is_library();
    if !own || !plain_function(typed, sig, f, body) {
        return None;
    }
    let mut params = Vec::new();
    for (p, local) in sig.params.iter().zip(body.args()) {
        let TyKind::Int(int) = rel.kind(body.local(local).ty) else { return None };
        params.push((p.name.clone(), *int));
    }
    let conds: Vec<&Condition> = sig.params.iter().filter_map(|p| p.cond.as_ref()).collect();
    if conds.is_empty() || !conds.iter().all(|c| c.expr.evaluable(&|b| b.arg().is_some())) {
        return None;
    }
    let exprs: Vec<&CondExpr> = conds.iter().map(|c| &c.expr).collect();
    let intervals: Vec<(i128, i128)> =
        params.iter().enumerate().map(|(i, (_, ty))| domain::interval(&exprs, TermBase::Arg(i as u32), ty.range())).collect();
    let inputs = domain::inputs(&intervals, &|input| admits(&conds, input), PLAN);
    (!inputs.values.is_empty()).then_some(Candidate { def: f, params, conds, inputs })
}

/// Whether `f` is an ordinary function the probe can call directly ([`directly_callable`]) with 1 to [`MAX_ARITY`]
/// parameters.
fn plain_function(typed: &Typed, sig: &FnSig, f: DefId, body: &Body) -> bool {
    directly_callable(typed, sig, f, body) && (1..=MAX_ARITY).contains(&sig.params.len())
}

/// Whether `f` (with the signature `sig` and the body `body`) is an ordinary function that can be called directly
/// with the values of its parameters: not `main`, a test, an entry hook, exported, `unsafe`, foreign or a destructor, and
/// without hidden parameters (also for `oofc check-fn`).
pub(crate) fn directly_callable(typed: &Typed, sig: &FnSig, f: DefId, body: &Body) -> bool {
    let special = typed.main == Some(f)
        || typed.tests.contains(&f)
        || sig.entry_hook
        || sig.export.is_some()
        || sig.is_unsafe
        || sig.is_extern;
    !special
        && typed.implicit_destructor_owner(f).is_none()
        && body.lending_flags.is_empty()
        && body.arg_count == sig.params.len()
}
