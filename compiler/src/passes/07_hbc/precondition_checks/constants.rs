//! The preconditions of calls whose arguments are constants (D-2026-12-29l; book: `conditions.md`, "Constant
//! arguments"): `Regex("a+")`, `go(NAME)`. The facts do not decide a condition that calls a function, but where every
//! value it reads is known, the compiler *evaluates* it: it runs the code of the precondition check in the MIR interpreter.
//! A condition that is true is proven, a false one is an error at the call; where the evaluation does not end with an
//! answer, the check stays.
//!
//! **What runs.** The evaluation of every such condition is copied into one function of the compiler ([`host`]), each
//! as a case of its own: first the values it reads, then the blocks of the check. This function and those it reaches
//! are a small program of their own, which goes through hybrid borrow checking with every check kept and is run once
//! per case, within [`STEP_LIMIT`] steps (and [`TOTAL_STEPS`] for all of them).
//!
//! **Soundness.** A proven check is removed, so a condition may count as true only if the program would compute `true` whenever
//! it reaches the call:
//!
//! - The *values* are those of the program: [`host`] copies a value only if it is computed from literals and constant
//!   globals alone, stored once in its variable and never changed after that.
//! - The *code* is that of the program: the blocks of the check itself, with the bodies of the functions they reach. The
//!   interpreter runs them with the integer widths, layouts and checks of a native build. A failed check, a panic, undefined
//!   behaviour and a limit stop the run, which then says nothing.
//! - Its result is a *function of the values*. Conditions call only functions without side effects, which read no
//!   storage that can change (`report::capabilities::purity`). Beyond that, everything they reach must run at compile
//!   time ([`Closure`]): no foreign function of the program, no `unsafe` code of it, and no global whose value is only known
//!   at run time. What the library asks of the system, and addresses used as numbers, stop the run
//!   ([`Stop::OnlyAtRunTime`]).
//! - The language *fixes* that result: the interpreter and the program compute the same bits. This holds for integers, and
//!   for the operations of floating point numbers that IEEE 754 rounds exactly (`+`, `-`, `*`, `/`, `%`, `sqrt`, `fma`,
//!   comparisons, conversions, rounding to integral values) or whose steps the language defines (`powi`, `min`, `max`,
//!   `copy_sign`). It does not hold for `sin` and the other functions of the C math library, nor for the texts of floating
//!   point numbers, so a condition that reaches one of these is not evaluated ([`is_fixed`]). The sign of a NaN is not
//!   fixed either, but only the bytes of the number show it; reading them takes `unsafe` code or a raw pointer, which are
//!   refused.
//!
//! **Errors.** A false condition is an error only if the call is reached whenever its function runs ([`reached`]).
//! Elsewhere the program may have a test that keeps it from the call (`if fits(N) { store(N) }`), so the check stays.

mod host;
mod reached;

pub(crate) use self::host::NamedInput;
use self::host::{Assignments, Host};
use super::super::call_summaries::known_calls;
use super::super::conditions::UnprovenPrecondition;
use super::super::types::TypeRel;
use super::super::{Settings, run};
use crate::datastructures::instrumentation::{HbcMode, SolverSettings};
use crate::datastructures::ir::hir::{ExprKind, Intrinsic};
use crate::datastructures::ir::mir::{Body, Callee, Const, InstrId, Operand, TerminatorKind};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::Typed;
use crate::datastructures::types::ty::TyKind;
use crate::interpreter::{self, Limits, Parts, Sandbox, Stop};
use crate::passes::const_stages::{STEP_LIMIT, check_evaluable};
use crate::passes::mir_build::{MirOutput, is_lifted};
use crate::passes::resolver::Program;
use crate::utils::diag::Severity;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};

/// The steps that the evaluations of one program may execute together: a program with many expensive conditions keeps the
/// checks of the last ones instead of compiling for minutes.
const TOTAL_STEPS: u64 = 20 * STEP_LIMIT;

/// The outcome of evaluating a condition.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Evaluated {
    Holds,
    /// it is false; the variables and constants whose values it was evaluated with
    Fails(Vec<NamedInput>),
    /// it has no answer that settles the check, with why
    Stopped(String),
}

/// Evaluates the conditions of the precondition checks `unproven` of `mir` whose arguments are constants; the others are not
/// in the result. `settings`: those of the hybrid borrow checking that did not prove them.
pub(crate) fn evaluate(
    rel: &TypeRel,
    mir: &MirOutput,
    settings: Settings,
    unproven: &FxHashMap<InstrId, UnprovenPrecondition>,
) -> FxHashMap<InstrId, Evaluated> {
    let (program, typed) = (rel.tcx.program, rel.tcx.typed);
    let Some(def) = program.evaluation.filter(|_| !unproven.is_empty()) else { return FxHashMap::default() };
    let mut checks: Vec<InstrId> = unproven.keys().copied().collect();
    checks.sort();
    let mut host = Host::new(def, typed);
    let mut reached = Closure::new(rel, mir);
    let mut cases: Vec<(InstrId, Vec<NamedInput>)> = Vec::new();
    for of_body in checks.chunk_by(|a, b| a.item == b.item) {
        let body = &mir.bodies[&of_body[0].item];
        let values = Assignments::new(rel, body);
        for check in of_body {
            let runs = |roots: &[DefId]| roots.iter().all(|f| reached.add(*f));
            if let Some(inputs) = host.add_case(rel, mir, &values, *check, runs) {
                cases.push((*check, inputs));
            }
        }
    }
    if cases.is_empty() {
        return FxHashMap::default();
    }
    let results = run_cases(program, typed, host, reached, cases.len(), settings);
    let evaluated = |((check, inputs), result): ((InstrId, Vec<NamedInput>), Result<bool, Stop>)| {
        let outcome = match result {
            Ok(true) => Evaluated::Holds,
            Ok(false) => match may_not_run(rel, mir, check) {
                Some(why) => Evaluated::Stopped(format!("the condition is false if the call is reached, and {why}")),
                None => Evaluated::Fails(inputs),
            },
            Err(stop) => Evaluated::Stopped(why_stopped(&stop)),
        };
        (check, outcome)
    };
    cases.into_iter().zip(results).map(evaluated).collect()
}

/// Why the program may never reach the call of the precondition check `check`, as the end of a sentence; `None` if the call
/// is reached whenever its function runs.
fn may_not_run(rel: &TypeRel, mir: &MirOutput, check: InstrId) -> Option<&'static str> {
    let (program, typed, f) = (rel.tcx.program, rel.tcx.typed, check.item);
    if typed.contexts.contains_key(&f) {
        Some("its task may never be started")
    } else if is_lifted(program, f) {
        Some("its lambda may never be called")
    } else if typed.generic_of.contains_key(typed.closure_copy_of.get(&f).unwrap_or(&f)) {
        Some("this instance of the generic function may never be called")
    } else if !reached::always(rel, mir, check) {
        Some("what comes before it may keep the program from it")
    } else {
        None
    }
}

/// Runs the first `cases` cases of `host` with the functions `reached`: whether each condition is true. Empty if one of
/// them always fails.
fn run_cases(
    program: &Program,
    typed: &Typed,
    host: Host,
    reached: Closure,
    cases: usize,
    settings: Settings,
) -> Vec<Result<bool, Stop>> {
    let (body, mut instrs) = host.finish();
    let def = body.owner;
    instrs.extend(reached.mir.instrs.iter().filter(|i| reached.included.contains(&i.id.item)).cloned());
    instrs.sort_by_key(|i| i.id);
    let mut bodies: FxHashMap<_, _> =
        reached.included.iter().filter_map(|f| Some((*f, reached.mir.bodies.get(f)?.clone()))).collect();
    bodies.insert(def, body);
    let mut mir = MirOutput { bodies, instrs, ..MirOutput::default() };
    let solver = SolverSettings { enabled: false, ..settings.solver };
    // (with every check; the conditions stay undecided, so this does not come back here)
    let full = Settings { mode: HbcMode::Full, solver, keep_conditions: true, follow: false, ..settings };
    let hbc = run(program, typed, &mut mir, full);
    // (an operation that always fails is replaced in the MIR once it is reported)
    if hbc.diags.iter().any(|d| d.severity == Severity::Error) {
        return Vec::new();
    }
    let limits = Limits { steps: STEP_LIMIT, heap_bytes: 256 << 20, ..Limits::default() };
    let mut sandbox = Sandbox::default();
    let parts = Parts { program, typed, mir: &mir, hbc: &hbc };
    interpreter::evaluate_cases(parts, def, cases, limits, TOTAL_STEPS, &mut sandbox)
}

/// Why an evaluation has no answer, as the end of a sentence about it.
fn why_stopped(stop: &Stop) -> String {
    match stop {
        Stop::Panic(_) => "the evaluation of the condition panics".into(),
        Stop::Limit(what) => {
            let what = what.strip_suffix(": the program may not terminate").unwrap_or(what);
            format!("the evaluation of the condition {what}")
        }
        Stop::OnlyAtRunTime(o) => format!("the condition {}, which is only possible at run time", o.what),
        Stop::Unsupported(what) => format!("the condition needs {what}, which the compiler does not evaluate"),
        _ => "the condition cannot be evaluated while compiling".into(),
    }
}

/// The functions and globals that the cases reach and that run at compile time.
struct Closure<'a> {
    rel: &'a TypeRel<'a>,
    mir: &'a MirOutput,
    /// whether what each function or global asked for reaches runs at compile time
    known: FxHashMap<DefId, bool>,
    /// everything reached by those that do
    included: FxHashSet<DefId>,
}

impl<'a> Closure<'a> {
    fn new(rel: &'a TypeRel<'a>, mir: &'a MirOutput) -> Closure<'a> {
        Closure { rel, mir, known: FxHashMap::default(), included: FxHashSet::default() }
    }

    /// Adds the function or global `root` with everything it reaches; `false`, and nothing is added, if some of that
    /// does not run at compile time.
    fn add(&mut self, root: DefId) -> bool {
        if let Some(known) = self.known.get(&root) {
            return *known;
        }
        let reached = self.closure(root);
        self.known.insert(root, reached.is_some());
        self.included.extend(reached.iter().flatten());
        reached.is_some()
    }

    /// `root` with everything it reaches: the functions it calls or names, the destructors that run and the globals it
    /// reads. `None` if some of that does not run at compile time.
    fn closure(&self, root: DefId) -> Option<FxHashSet<DefId>> {
        let typed = self.rel.tcx.typed;
        if !typed.statics.contains_key(&root) {
            check_evaluable(self.rel.tcx.program, typed, root).ok()?;
        }
        let mut seen = FxHashSet::default();
        let mut work = vec![root];
        while let Some(f) = work.pop() {
            if !seen.insert(f) {
                continue;
            }
            if let Some((_, initializer)) = typed.statics.get(&f) {
                if !is_constant(typed, f) {
                    return None;
                }
                work.extend(initializer.exprs.iter().filter_map(|e| named(&e.kind)));
                continue;
            }
            // (a function without a body is foreign)
            let (body, source) = (self.mir.bodies.get(&f)?, typed.bodies.get(&f)?);
            if !body.blocks.iter().all(|bb| is_fixed(self.rel, body, &bb.terminator.kind)) {
                return None;
            }
            work.extend(known_calls(self.rel, body).into_iter().map(|(_, g)| g));
            work.extend(source.exprs.iter().filter_map(|e| named(&e.kind)));
        }
        Some(seen)
    }
}

/// Whether the language fixes what the terminator `t` of `body` computes, down to the bits: `false` for the operations of
/// floating point numbers that differ between machines (see the module documentation).
fn is_fixed(rel: &TypeRel, body: &Body, t: &TerminatorKind) -> bool {
    let TerminatorKind::Call { callee: Callee::Intrinsic { kind, .. }, args, .. } = t else { return true };
    let is_float = |o: &Operand| {
        let ty = match o {
            Operand::Const(Const::Float { .. }) => return true,
            Operand::Const(_) => return false,
            Operand::Copy(p) | Operand::Move(p) => rel.place_ty(&body.locals, p),
        };
        ty.is_none_or(|t| matches!(rel.tcx.kind(t), TyKind::Float(_)))
    };
    match kind {
        Intrinsic::Cix(call) => call.op.has_fixed_result(),
        Intrinsic::Print | Intrinsic::Println => !args.iter().any(is_float),
        _ => true,
    }
}

/// The function or global that an expression names without a call.
fn named(kind: &ExprKind) -> Option<DefId> {
    match kind {
        ExprKind::FnRef { def, .. } | ExprKind::Static(def) => Some(*def),
        _ => None,
    }
}

/// Whether the global `g` has the same value in every run of the program: it cannot change, and its initializer is made
/// of literals, constructions of them and other such globals. (The globals among them are asked for by the caller.)
fn is_constant(typed: &Typed, g: DefId) -> bool {
    let may_change = typed.mut_statics.contains(&g) || typed.sync_statics.contains(&g) || typed.tls_statics.contains(&g);
    let literal = |kind: &ExprKind| {
        matches!(
            kind,
            ExprKind::Lit(_)
                | ExprKind::Str(_)
                | ExprKind::Const(_)
                | ExprKind::Static(_)
                | ExprKind::None
                | ExprKind::Some(_)
                | ExprKind::List(_)
                | ExprKind::Repeat { .. }
                | ExprKind::EmptySequence
                | ExprKind::Unary { .. }
                | ExprKind::Binary { .. }
                | ExprKind::Cast(_)
                | ExprKind::Coerce { .. }
                | ExprKind::StructInit { .. }
                | ExprKind::VariantInit { .. }
                | ExprKind::Link { mutable: false, .. }
                | ExprKind::Deref(_)
                | ExprKind::Field { .. }
        )
    };
    !may_change && typed.statics.get(&g).is_some_and(|(_, body)| body.exprs.iter().all(|e| literal(&e.kind)))
}
