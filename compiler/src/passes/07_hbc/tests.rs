//! Unit tests of the analyses: each test compiles a small program, runs hybrid borrow checking and inspects the
//! verdicts of the sites of one function. The shared helpers are here, the tests are in `tests/`, by analysis.

mod access;
mod accumulators;
mod bounds;
mod carriers;
mod checked_claims;
mod claims;
mod concurrency;
mod condition_checks;
mod conditions;
mod constant_preconditions;
mod descent;
mod distinct_locks;
mod element_moves;
mod emptiness;
mod facts;
mod field_conds;
mod frozen_variants;
mod full_mode;
mod function_summaries;
mod fusion;
mod guard_changes;
mod headers;
mod invariants;
mod lifetime;
mod lock_links;
mod lock_order;
mod lock_regions;
mod locked_facts;
mod measures;
mod mirrors;
mod object_invariants;
mod own_views;
mod ownership;
mod owning_index;
mod pins;
mod postconditions;
mod preconditions;
mod pure_calls;
mod ranges;
mod refutations;
mod regions;
mod reinterpretation;
mod release_order;
mod sealed;
mod shared_types;
mod shared_writes;
mod solver;
mod stack;
mod subsumption;
mod sync_moves;
mod targets;
mod thread_locals;
mod transient_links;
mod types;
mod uncounted;
mod unlocked_uses;
mod unread_counts;
mod user_index;
mod versioning;

use super::summaries;
use super::types::TypeRel;
use crate::datastructures::instrumentation::{HbcMode, ReasonKind, Verdict};
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::mir::{RtKind, Rvalue, StatementKind};
use crate::datastructures::library::LibraryFns;
use crate::datastructures::types::def::{DefId, DefKind};
use crate::datastructures::types::sigs::Typed;
use crate::passes::mir_build::{self, MirOutput, TyCx};
use crate::passes::monomorphization;
use crate::passes::resolver::{Program, load_source};
use crate::passes::type_checker::check_program;
use crate::utils::diag::{Diag, Diags};
use crate::utils::test_sources::with_thread_import;

/// The results of [`run`].
struct Out {
    program: Program,
    typed: Typed,
    mir: MirOutput,
    hbc: super::HbcOutput,
}

/// Compiles `src` and runs hybrid borrow checking in optimized mode, on the monomorphized program (as the driver
/// does): generic items are replaced by their instances, and only the library functions the program reaches are
/// analysed.
fn run(src: &str) -> Out {
    run_in_mode(src, HbcMode::Optimized)
}

/// Compiles `src` and runs hybrid borrow checking in the given mode.
fn run_in_mode(src: &str, mode: HbcMode) -> Out {
    run_pipeline(src, per_analysis(mode), true)
}

/// The settings of the tests for `mode`: each test looks at the verdict of one analysis, so the checks that only
/// stay because the program counts some link are not proven afterwards from the counting being gone
/// (`untaken_counts`; the tests of that rule turn it on).
fn per_analysis(mode: HbcMode) -> super::Settings {
    super::Settings {
        untaken_counts: false,
        ..mode.into()
    }
}

/// Compiles `src` and runs hybrid borrow checking with the given settings.
fn run_with(src: &str, settings: super::Settings) -> Out {
    run_pipeline(src, settings, true)
}

/// Like [`run`], without monomorphization: the instances of a generic struct are one type, which share the
/// invariants of their fields; the library's functions are all analysed with the program.
fn run_unmonomorphized(src: &str) -> Out {
    run_pipeline(src, per_analysis(HbcMode::Optimized), false)
}

fn run_pipeline(src: &str, settings: super::Settings, monomorphize: bool) -> Out {
    let (program, typed, mut mir) = build_mir(src, monomorphize);
    let hbc = super::run(&program, &typed, &mut mir, settings);
    Out {
        program,
        typed,
        mir,
        hbc,
    }
}

/// Compiles `src` to MIR, fully instrumented, as hybrid borrow checking receives it.
pub(super) fn build_mir(src: &str, monomorphize: bool) -> (Program, Typed, MirOutput) {
    let mut diags = Diags::default();
    let mut program = load_source(&with_thread_import(src), &mut diags);
    let mut typed = check_program(&program, &mut diags);
    let errors: Vec<&String> = diags.errors().map(|d| &d.msg).collect();
    assert!(errors.is_empty(), "front end errors: {errors:#?}");
    if monomorphize {
        let (instances, mono_errors) =
            monomorphization::run(&mut program, typed, LibraryFns::Reached);
        assert!(
            mono_errors.is_empty(),
            "monomorphization errors: {mono_errors:#?}"
        );
        typed = instances;
    }
    let lift_errors = mir_build::lift(&mut program, &mut typed);
    assert!(
        lift_errors.is_empty(),
        "context lifting errors: {lift_errors:#?}"
    );
    let mir = mir_build::build(&program, &typed);
    assert!(mir.diags.is_empty(), "MIR errors: {:#?}", mir.diags);
    let purity = crate::passes::report::capabilities::purity::check(&program, &typed, &mir.bodies);
    assert!(
        purity.diags.is_empty(),
        "purity errors: {:#?}",
        purity.diags
    );
    typed.pure_fns = purity.pure;
    (program, typed, mir)
}

impl Out {
    /// The messages of the diagnostics of hybrid borrow checking, with the errors static mode reports for the
    /// precondition checks that remain ([`Out::static_diags`]).
    fn errors(&self) -> Vec<String> {
        self.static_diags()
            .into_iter()
            .map(|d| d.msg.clone())
            .collect()
    }

    /// The diagnostics of hybrid borrow checking, followed by the errors static mode reports for the precondition
    /// checks that remain (in the order of their sites): what a program in static mode is rejected with.
    fn static_diags(&self) -> Vec<&Diag> {
        let mut checks: Vec<_> = self.hbc.precondition_errors.iter().collect();
        checks.sort_by_key(|(id, _)| **id);
        self.hbc
            .diags
            .iter()
            .chain(checks.into_iter().map(|(_, d)| d))
            .collect()
    }

    /// The errors static mode would report for the precondition checks that remain (D-2026-12-22l), in the order of
    /// their sites.
    fn unproven_preconditions(&self) -> Vec<String> {
        self.static_diags()
            .into_iter()
            .skip(self.hbc.diags.len())
            .map(|d| d.msg.clone())
            .collect()
    }

    fn def(&self, name: &str) -> DefId {
        self.program
            .defs
            .iter()
            .find(|(_, d)| {
                d.module == self.program.root
                    && d.name == name
                    && matches!(d.kind, DefKind::Fn | DefKind::AssocFn)
            })
            .unwrap_or_else(|| panic!("no function `{name}`"))
            .0
    }

    /// Verdicts of the sites of one kind in a function, in id order.
    fn verdicts(&self, f: &str, kind: RtKind) -> Vec<Verdict> {
        let d = self.def(f);
        self.hbc
            .table
            .entries
            .iter()
            .filter(|e| e.info.id.item == d && e.info.id.kind == kind)
            .map(|e| e.verdict.clone())
            .collect()
    }

    fn all_proven(&self, f: &str, kind: RtKind) -> bool {
        let v = self.verdicts(f, kind);
        !v.is_empty() && v.iter().all(|v| *v == Verdict::Proven)
    }

    /// The kinds of the runtime operations left in the body of a function after erasure.
    fn remaining_ops(&self, f: &str) -> Vec<RtKind> {
        let body = &self.mir.bodies[&self.def(f)];
        let stmts = body.blocks.iter().flat_map(|b| b.statements.iter());
        stmts
            .filter_map(|st| match &st.kind {
                StatementKind::Rt(op) => Some(op.id.kind),
                _ => None,
            })
            .collect()
    }

    /// The integer `Add`, `Sub` and `Mul` operations of a function that keep their overflow check, in MIR order.
    fn checked(&self, f: &str) -> Vec<BinOp> {
        self.arithmetic(f)
            .into_iter()
            .filter_map(|(op, checked)| checked.then_some(op))
            .collect()
    }

    /// Whether the function has arithmetic and none of it keeps an overflow check.
    fn all_unchecked(&self, f: &str) -> bool {
        let ops = self.arithmetic(f);
        !ops.is_empty() && ops.iter().all(|(_, checked)| !checked)
    }

    /// The `Add`, `Sub` and `Mul` operations of a function, each with whether it is checked (and the other
    /// operations proven unchecked).
    fn arithmetic(&self, f: &str) -> Vec<(BinOp, bool)> {
        let statements = self.mir.bodies[&self.def(f)]
            .blocks
            .iter()
            .flat_map(|bb| &bb.statements);
        statements
            .filter_map(|st| match &st.kind {
                StatementKind::Assign(
                    _,
                    Rvalue::Binary(op @ (BinOp::Add | BinOp::Sub | BinOp::Mul), ..),
                ) => Some((*op, true)),
                StatementKind::Assign(_, Rvalue::UncheckedBinary(op, ..)) => Some((*op, false)),
                _ => None,
            })
            .collect()
    }

    fn reasons(&self, f: &str, kind: RtKind) -> Vec<ReasonKind> {
        self.verdicts(f, kind)
            .into_iter()
            .flat_map(|v| match v {
                Verdict::Residual(r) => r.into_iter().map(|r| r.kind).collect(),
                _ => vec![],
            })
            .collect()
    }
}

/// A `main` for the tests of a function `f` of the type `ty` whose callers are not known: its address is taken, and
/// memory is reinterpreted as a pointer to a function of its type, so code the compiler does not see may call it
/// with any arguments. (A function no call reaches is never run: everything holds of its parameters.)
fn exposing_main(f: &str, ty: &str) -> String {
    format!(
        "extern \"C\" {{ #mut u8 malloc(usize n) }}\n\
         u8 main() {{ discard {f}\n discard unsafe malloc(8) as #mut {ty}\n 0 }}"
    )
}

/// A list node type used by several tests.
const NODE: &str = "struct Node(i32 v, ?*mut Node next)\n";
