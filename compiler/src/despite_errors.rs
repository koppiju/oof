//! What is known about the intact functions of a program with errors: their warnings and advice, which would otherwise
//! disappear with the first error anywhere (`docs/compiler-reference/src/editors.md`).
//!
//! The pipeline stops at the first pass that reports errors. [`check_rest`] then runs the lints, which leave out the
//! broken code ([`Damage`]), and the pipeline again on a copy of the program in which stand-ins replace the bodies of
//! the broken functions ([`stand_in`]). Errors that a later pass finds in further functions break these as well, and
//! the run starts over without them. The copy never leaves this module: the result ([`Rest`]) consists of messages, so
//! nothing can generate code from it.
//!
//! **Nothing false is shown.** A message about an intact function must also be there once the errors are repaired:
//! - A function that depends on a broken one ([`reach`]: it calls it, directly or not) is left out as a whole.
//! - The advice on references and on overflow also depends on the callers of a function, and on what the rest of the
//!   program does with the types ([`basis`]): where code is missing, more may be proven or less. This kind of advice is
//!   left out where the missing code may matter ([`Copy::unsure`]).
//! - What is stated as proven (the inferred attributes) and what is an error because of a remaining check is shown
//!   only if no such operation is involved, nor memory or functions that missing code may have an influence on.
//!
//! An error outside of the functions may change the meaning of any function, so nothing is known then.

mod reach;
mod stand_in;
#[cfg(test)]
mod tests;

use crate::datastructures::instrumentation::{CheckRef, HbcMode, Report, ReportEntry};
use crate::datastructures::ir::mir::RtKind;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::defaults::explain_uses;
use crate::datastructures::types::sigs::{StructSig, Typed};
use crate::driver::{Lowered, Options, check_borrows, lower, requirement_violations};
use crate::findings::Findings;
use crate::passes::report;
use crate::passes::resolver::Program;
use crate::passes::type_checker::damage::{Damage, Functions};
use crate::passes::type_checker::{collect_symbols, lint_program};
use crate::utils::diag::{Diag, Severity, unique};
use crate::utils::fx_hash::FxHashSet;
use crate::utils::items::item_path;

use self::reach::References;

/// How often the run starts over because a later pass found errors in further functions; a program that needs more
/// has more to repair than advice to read.
const MAX_ROUNDS: usize = 4;

/// What holds in a program despite its errors.
#[derive(Debug, Default)]
pub struct Rest {
    /// further diagnostics: the warnings about the intact code, and the errors of the passes that did not run
    pub diags: Vec<Diag>,
    /// what is known about the intact functions (`None` if the errors may affect every function)
    pub intact: Option<Intact>,
}

/// What was found in the intact functions of a program with errors.
#[derive(Debug, Default)]
pub struct Intact {
    pub findings: Findings,
    /// the functions written in the program that the findings leave out: the broken ones and those that depend on them
    pub left_out: Vec<String>,
}

/// Checks the intact code of `program`, type-checked into `typed`, for which the pipeline reported `reported` (with
/// errors) and kept back `follow_ups` ([`FrontEnd::follow_ups`]). `contents`: what the report lists.
///
/// [`FrontEnd::follow_ups`]: crate::driver::FrontEnd::follow_ups
pub fn check_rest(
    program: &Program,
    typed: &Typed,
    (reported, follow_ups): (&[Diag], &[Diag]),
    options: Options,
    contents: report::Contents,
) -> Rest {
    let functions = Functions::of(program);
    let damage = Damage::of(program, typed, &functions, reported.iter().chain(follow_ups));
    let symbols = collect_symbols(program, typed);
    let lints = program.expansions.relocate_all(lint_program(program, typed, &symbols, &damage), program);
    let (further, intact) = check_functions((program, typed), &functions, damage, options, contents).unzip();
    let found = lints.iter().chain(further.iter().flatten());
    // (without errors in the front end, the lints were reported already)
    let diags = unique(found.filter(|d| !reported.contains(d))).into_iter().cloned().collect();
    Rest { diags, intact }
}

/// Runs the passes after the front end on the functions that `damage` leaves intact: further diagnostics and what was
/// found. `None` if the errors may affect every function.
fn check_functions(
    (program, typed): (&Program, &Typed),
    functions: &Functions,
    mut damage: Damage,
    options: Options,
    contents: report::Contents,
) -> Option<(Vec<Diag>, Intact)> {
    let mut further = Vec::new();
    let declared = program.defs.len();
    for _ in 0..MAX_ROUNDS {
        let broken = damage.functions()?;
        if conditions_of_data_call(typed, broken) {
            return None;
        }
        let (mut program, mut typed) = (program.clone(), typed.clone());
        stand_in::replace(&mut typed, broken);
        let (lowered, found) = lower(&mut program, typed, options);
        let copy = Copy { program: &program, functions, damage: &damage };
        let errors: Vec<&Diag> = found.iter().filter(|d| d.severity == Severity::Error).collect();
        if errors.is_empty() {
            further.extend(found);
            let (diags, mut intact) = copy.check(lowered?, further, options, contents);
            // (the instances of generic functions exist only in the copy)
            intact.findings.inferred.retain(|f, _| (f.0 as usize) < declared);
            return Some((diags, intact));
        }
        if let Some(lowered) = &lowered {
            // (the errors of MIR construction follow from the function itself and the signatures it uses)
            let affected = copy.affected(&References::new(&program, &lowered.typed, &lowered.mir.bodies));
            let intact = |d: &&&Diag| copy.is_intact((d.module, d.span), &affected);
            further.extend(errors.iter().filter(intact).map(|d| (**d).clone()));
        }
        // (every error counts, also behind one that is new)
        let new = errors.iter().filter(|d| damage.add_error(&program, functions, d)).count();
        if new == 0 {
            return None;
        }
    }
    None
}

/// Whether the condition of a field or a global calls one of the functions `broken`: every value then depends on it.
fn conditions_of_data_call(typed: &Typed, broken: &FxHashSet<DefId>) -> bool {
    let fields = typed.structs.values().flat_map(|s| s.conditions().map(|(_, c)| c));
    fields.chain(typed.static_conds.values()).any(|c| c.expr.called_fns().iter().any(|f| broken.contains(f)))
}

/// What the proofs about an operation in a function rest on besides its own code.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Basis {
    /// nothing but the conditions of what it uses
    Function,
    /// also the arguments its callers pass
    Callers,
    /// also what the whole program does with the data
    Data,
}

/// What the proofs about operations of the kind `rt` (`None`: arithmetic) rest on.
fn basis(rt: Option<RtKind>) -> Basis {
    match rt {
        // (also: which functions a pointer may call, whose preconditions a call through it checks)
        None | Some(RtKind::PreconditionCheck) => Basis::Callers,
        Some(RtKind::BoundsCheck | RtKind::Assumption | RtKind::Unreachable | RtKind::MeasureCheck) => Basis::Function,
        Some(
            RtKind::LifetimeCheck
            | RtKind::RelocationCheck
            | RtKind::AccessCheck
            | RtKind::OwnershipCheck
            | RtKind::LinkCount
            | RtKind::ViewRegistration
            | RtKind::ParentUpdate
            | RtKind::IsolationCheck
            | RtKind::LockAcquire
            | RtKind::DeadlockCheck
            // (whether a destructor that can change the storage may run there)
            | RtKind::FrozenCheck,
        ) => Basis::Data,
    }
}

/// The functions in the source for which less may be proven because of the missing code.
struct Unsure {
    /// those whose arguments are not all known
    callers: FxHashSet<DefId>,
    /// those that work with the data of the missing code, and `callers`
    data: FxHashSet<DefId>,
}

/// The copy of the program with the stand-ins.
struct Copy<'c> {
    program: &'c Program,
    functions: &'c Functions,
    damage: &'c Damage,
}

impl Copy<'_> {
    /// The function in the source that `f` was made of.
    fn source_of(&self, f: DefId) -> Option<DefId> {
        self.functions.source_of(self.program, f)
    }

    /// Whether `f` was made of a broken function.
    fn is_broken(&self, f: DefId) -> bool {
        self.source_of(f).is_some_and(|s| self.damage.functions().is_none_or(|b| b.contains(&s)))
    }

    /// The functions in the source that are broken or depend on a broken one.
    fn affected(&self, references: &References) -> FxHashSet<DefId> {
        let broken = self.damage.functions().into_iter().flatten().copied();
        let mut out: FxHashSet<DefId> = broken.clone().collect();
        let copies = references.all().filter(|f| self.is_broken(*f));
        out.extend(self.sources(references.dependents(broken.chain(copies))));
        out
    }

    /// The functions for which less may be proven because of the missing code:
    /// - those whose arguments are not all known: only broken code may call them (their names occur in it), or
    ///   functions that use what a broken one returns; and what they run;
    /// - those that work with the same data as the broken code, from which invariants of the data are inferred: the
    ///   structs and enums in the signatures of the broken functions and of those it may call, and those of which it
    ///   names the type or a field.
    fn unsure(&self, typed: &Typed, references: &References) -> Unsure {
        let names = self.damage.all_names(self.program);
        let named = |f: DefId| self.source_of(f).is_some_and(|s| names.contains(self.program.def(s).name.as_str()));
        let unused = references.all().filter(|f| named(*f) && !references.is_used(*f));
        let returns_more = |f: &DefId| typed.fns.get(f).is_some_and(|s| !stand_in::has_literal(typed, s.result));
        let users = references.dependents(references.all().filter(|f| self.is_broken(*f) && returns_more(f)));
        let callers = self.sources(references.dependencies(unused.chain(users)));

        let missing = references.all().filter(|f| self.is_broken(*f) || named(*f));
        let has_named_field = |s: &StructSig| s.fields.iter().any(|f| names.contains(f.name.as_str()));
        let is_named = |d: DefId, s| self.is_named(d, &names) || has_named_field(s);
        let structs = typed.structs.iter().filter(|(d, s)| is_named(**d, s)).map(|(d, _)| *d);
        let enums = typed.enums.keys().filter(|d| self.is_named(**d, &names)).copied();
        let mut data = self.sources(references.sharing_data(missing, structs.chain(enums)));
        data.extend(&callers);
        Unsure { callers, data }
    }

    /// The functions in the source that the functions `fns` were made of.
    fn sources(&self, fns: impl IntoIterator<Item = DefId>) -> FxHashSet<DefId> {
        fns.into_iter().filter_map(|f| self.source_of(f)).collect()
    }

    /// Whether the name of the type `def`, without type arguments, is among `names`.
    fn is_named(&self, def: DefId, names: &FxHashSet<&str>) -> bool {
        let name = &self.program.def(def).name;
        names.contains(name.split('[').next().unwrap_or(name))
    }

    /// Whether `site` lies in a function that is not among `without`.
    fn is_intact(&self, (module, span): (ModuleId, Span), without: &FxHashSet<DefId>) -> bool {
        self.functions.at(module, span.lo).is_some_and(|f| !without.contains(&f))
    }

    /// Runs the passes from hybrid borrow checking on and keeps what they find in the intact functions; `diags` are
    /// the diagnostics of the passes before.
    fn check(&self, lowered: Lowered, diags: Vec<Diag>, options: Options, contents: report::Contents) -> (Vec<Diag>, Intact) {
        let Lowered { typed, mut mir, impure } = lowered;
        // (hybrid borrow checking may remove calls of functions that it proves to do nothing)
        let references = References::new(self.program, &typed, &mir.bodies);
        let hbc = check_borrows(self.program, &typed, &mut mir, options);
        let mut late = hbc.diags.clone();
        late.extend(requirement_violations(self.program, &typed, &mir, &hbc, options));

        let unsure = self.unsure(&typed, &references);
        let affected = self.affected(&references);
        let left_out = self.left_out(&references, &affected, &late);
        // the functions about which too much may be proven
        let of_data = hbc.table.entries.iter().map(|e| e.info.id).filter(|id| basis(Some(id.kind)) == Basis::Data);
        let unsettled = self.sources(references.dependents(of_data.map(|id| id.item).chain(references.open())));

        let is_error = |d: &Diag| d.severity == Severity::Error;
        let intact = |d: &Diag, without| self.is_intact((d.module, d.span), without);
        let mut diags: Vec<Diag> = diags.into_iter().filter(|d| is_error(d) || intact(d, &left_out)).collect();
        // (an error stays although it breaks its own function)
        let without = |d: &Diag| if is_error(d) { &affected } else { &left_out };
        diags.extend(late.into_iter().filter(|d| intact(d, without(d)) && intact(d, &unsettled)));
        let diags = explain_uses(&typed.defaults.uses, &self.program.defs, diags);
        let diags = self.program.expansions.relocate_all(diags, self.program);

        let mut findings = Findings::of(self.program, &typed, (mir, &hbc, &impure), contents, options);
        match options.hbc {
            HbcMode::Optimized => self.keep(&mut findings.report, &left_out, &unsure),
            HbcMode::Full => findings.report = Report::default(),
        }
        // (a function that waits for a lock does not call the holder, whose loops may end once the errors are repaired)
        let is_left_out = |f: DefId| self.source_of(f).is_some_and(|s| left_out.contains(&s));
        findings.lock_waits.retain(|w| is_left_out(w.holder));
        let doubtful: FxHashSet<(ModuleId, Span)> = findings.lock_waits.drain(..).map(|w| w.site).collect();
        findings.further.retain(|d| intact(d, &left_out) && !doubtful.contains(&(d.module, d.span)));
        findings.error_releases.retain(|r| self.is_intact((r.module, r.span), &left_out));
        let is_settled = |f: DefId| self.source_of(f).is_some_and(|s| !left_out.contains(&s) && !unsettled.contains(&s));
        findings.inferred.retain(|f, _| is_settled(*f));
        // (how many checks a function would need depends on the missing code, also where all are proven unnecessary)
        findings.inferred.values_mut().for_each(|i| i.evidence.proven_checks = 0);
        (diags, Intact { findings, left_out: self.own_names(&left_out) })
    }

    /// The functions `affected`, those in which the passes at the end reported errors (among `late`), and the ones that
    /// depend on them.
    fn left_out(&self, references: &References, affected: &FxHashSet<DefId>, late: &[Diag]) -> FxHashSet<DefId> {
        let errors = late.iter().filter(|d| d.severity == Severity::Error);
        let failing: FxHashSet<DefId> = errors.filter_map(|d| self.functions.at(d.module, d.span.lo)).collect();
        let is_failing = |f: &DefId| self.source_of(*f).is_some_and(|s| failing.contains(&s));
        let mut out = self.sources(references.dependents(references.all().filter(is_failing)));
        out.extend(affected);
        out
    }

    /// The names of those of the functions `fns` that the program itself declares, in order.
    fn own_names(&self, fns: &FxHashSet<DefId>) -> Vec<String> {
        let is_own = |f: &DefId| !self.program.module(self.program.def(*f).module).is_library();
        let mut own: Vec<DefId> = fns.iter().copied().filter(is_own).collect();
        own.sort();
        own.into_iter().map(|f| item_path(self.program, f)).collect()
    }

    /// Removes the entries of `report` that lie in the functions `left_out`, and those about which more may be
    /// proven without the errors; then the bookkeeping for the checks that are gone.
    fn keep(&self, report: &mut Report, left_out: &FxHashSet<DefId>, unsure: &Unsure) {
        let is_kept = |e: &ReportEntry| {
            let doubtful = match basis(e.rt) {
                Basis::Function => left_out,
                Basis::Callers => &unsure.callers,
                Basis::Data => &unsure.data,
            };
            let mut sites = [Some(e.site), e.inside.as_ref().map(|l| l.site)].into_iter().flatten();
            sites.all(|site| self.is_intact(site, left_out) && self.is_intact(site, doubtful))
        };
        report.items.iter_mut().for_each(|i| i.entries.retain(is_kept));
        let entries = report.items.iter().flat_map(|i| i.entries.iter().map(move |e| (i, e)));
        let checks: FxHashSet<CheckRef> = entries
            .filter(|(_, e)| e.observed_by.is_empty())
            .map(|(i, e)| e.key(&i.item))
            .map(|(item, id)| CheckRef { item: item.to_string(), check: id.to_string() })
            .collect();
        let is_needed = |e: &ReportEntry| e.observed_by.is_empty() || e.observed_by.iter().any(|c| checks.contains(c));
        report.items.iter_mut().for_each(|i| i.entries.retain(is_needed));
        report.items.retain(|i| !i.entries.is_empty());
        // (what is proven may not be once the errors are repaired)
        report.subsumed.clear();
        report.solver_proven.clear();
    }
}
