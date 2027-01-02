//! Unit tests of the analyses: each test compiles a small program, runs hybrid borrow checking and inspects the
//! verdicts of the sites of one function. The shared helpers are here, the tests are in `tests/`, by analysis.

mod access;
mod bounds;
mod carriers;
mod conditions;
mod concurrency;
mod descent;
mod distinct_locks;
mod element_moves;
mod emptiness;
mod facts;
mod full_mode;
mod fusion;
mod function_summaries;
mod headers;
mod invariants;
mod lifetime;
mod lock_links;
mod lock_regions;
mod locked_facts;
mod lock_order;
mod mirrors;
mod object_invariants;
mod own_views;
mod ownership;
mod pins;
mod preconditions;
mod ranges;
mod regions;
mod release_order;
mod sealed;
mod shared_writes;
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
mod versioning;

use super::summaries;
use super::types::TypeRel;
use crate::datastructures::instrumentation::{HbcMode, ReasonKind, Verdict};
use crate::datastructures::ir::mir::RtKind;
use crate::datastructures::types::def::{DefId, DefKind};
use crate::datastructures::types::sigs::Typed;
use crate::passes::mir_build::{self, MirOutput, TyCx};
use crate::datastructures::library::LibraryFns;
use crate::passes::monomorphization;
use crate::passes::resolver::{Program, load_source};
use crate::utils::test_sources::with_thread_import;
use crate::passes::type_checker::check_program;
use crate::utils::diag::Diags;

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
    super::Settings { untaken_counts: false, ..mode.into() }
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
    Out { program, typed, mir, hbc }
}

/// Compiles `src` to MIR, fully instrumented, as hybrid borrow checking receives it.
fn build_mir(src: &str, monomorphize: bool) -> (Program, Typed, MirOutput) {
    let mut diags = Diags::default();
    let mut program = load_source(&with_thread_import(src), &mut diags);
    let mut typed = check_program(&program, &mut diags);
    let errors: Vec<&String> = diags.errors().map(|d| &d.msg).collect();
    assert!(errors.is_empty(), "front end errors: {errors:#?}");
    if monomorphize {
        let (instances, mono_errors) = monomorphization::run(&mut program, typed, LibraryFns::Reached);
        assert!(mono_errors.is_empty(), "monomorphization errors: {mono_errors:#?}");
        typed = instances;
    }
    let lift_errors = mir_build::lift(&mut program, &mut typed);
    assert!(lift_errors.is_empty(), "context lifting errors: {lift_errors:#?}");
    let mir = mir_build::build(&program, &typed);
    assert!(mir.diags.is_empty(), "MIR errors: {:#?}", mir.diags);
    (program, typed, mir)
}

impl Out {
    /// The messages of the diagnostics of hybrid borrow checking.
    fn errors(&self) -> Vec<String> {
        self.hbc.diags.iter().map(|d| d.msg.clone()).collect()
    }

    fn def(&self, name: &str) -> DefId {
        self.program
            .defs
            .iter()
            .find(|(_, d)| d.module == self.program.root && d.name == name && matches!(d.kind, DefKind::Fn | DefKind::AssocFn))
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
                crate::datastructures::ir::mir::StatementKind::Rt(op) => Some(op.id.kind),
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
