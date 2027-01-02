//! Hybrid borrow checking (pass 7): static elimination of runtime checks and bookkeeping.
//!
//! **Input:** the fully instrumented MIR of all bodies and the table of all instrumentation sites (pass 6,
//! `mir_build`), and the mode: [`HbcMode::Full`] keeps every operation, [`HbcMode::Optimized`] runs the analyses.
//!
//! **Output:** [`HbcOutput`]: the classified instrumentation table ([`InstrTable`]) and the diagnostics of refuted
//! checks and of unmet static obligations ([`emptiness`], checked in both modes); in optimized mode the bodies are
//! changed in place: every proven operation is erased, the decisions that change the code generator's output are
//! recorded (`Body::uncounted_roots`, `Body::uncounted_links`), and
//! integer arithmetic proven not to overflow becomes unchecked (`Rvalue::UncheckedBinary`). The output also names
//! the metadata header each heap root type needs ([`HbcOutput::headers`]) and how each ownership check is lowered
//! ([`HbcOutput::ownership`]).
//!
//! Every runtime operation is classified as
//!
//! - **proven**: the check cannot fail, or the bookkeeping cannot be observed by any remaining check — erased;
//! - **refuted**: the check fails whenever it is executed — a compile error (book: `hbc/lifetime.md`, "A program
//!   that definitely violates the rule is rejected"); only checks whose failure is definite are refuted;
//! - **residual**: the operation stays, with the reasons that prevented a proof (book: `hbc/report.md`).
//!
//! The analyses (analysis notes `hbc-analysis.md`):
//!
//! | Module | Operations |
//! |---|---|
//! | [`ownership`] | `O` (type-level reachability, freshness, disjoint local roots, origin), `o`, lowering of `O` |
//! | [`lifetime`] | `L`, `R` (links into locals, regions of owned heap storage, counted heap root types, refutation), `l` |
//! | [`access`] | `A` (the views that may be held on the root of the access: private roots, root types), `a` (also of contexts) |
//! | [`concurrency`] | `T` (isolation), `K`, `D` (deadlock freedom), `A` conflicting with contexts |
//! | [`midpoint`] | midpoints `lo + (hi - lo) / 2` and `(lo + hi) / 2` of unsigned values (for `bounds`, `conditions`) |
//! | [`writes`] | write summaries: the array types each function may resize and the value types it may overwrite for its callers |
//! | [`lengths`] | what may change the length of a sequence (shared by `bounds` and `conditions`) |
//! | [`element_origins`] | the locals with elements of growable arrays that links from elsewhere may lead to (for `lengths`) |
//! | [`shared_writes`] | the functions that may write through shared links (exposed to unsafe code as raw pointers) |
//! | [`bounds`] | `B` (constant indices, loops over the length of the indexed sequence, an earlier check of the same values) |
//! | [`transient_links`] | locals linked only by the arguments of single calls whose callees keep nothing (for `bounds`) |
//! | [`assumptions`] | `S` (the checks of `assume` statements: proven if the condition is known to be true) |
//! | [`unreachables`] | `N` (the checks of `unreachable` expressions: proven if the range analysis shows that no path reaches them; an error if every run reaches them) |
//! | [`facts`] | `L`, `R`, `A`, `D` proven by an earlier test or check of the same predicate (`assume unlinked(x)`) |
//! | [`subsumption`] | `A` proven by an earlier access check of the same root that dominates it and still holds (reported with that check; `B` checks subsumed by `bounds` are reported the same way) |
//! | [`in_place`] | static obligation of in-place payload bindings: no link into them outlives their arm (D121) |
//! | [`lock_links`] | static obligation of `lock` blocks on shared-mutable storage: no link derived from their bindings outlives them |
//! | [`returned_links`] | static obligation: no link into the function's own frame reaches its result or an out-parameter (D151) |
//! | [`conditions`] | static obligations of preconditions at calls and of conditions of variables at writes (D86, D148; in every mode); the division, overflow and bounds checks its facts prove |
//! | [`emptiness`] | static emptiness obligations of arrays of linear elements (D100; in every mode, not in the table) |
//! | [`linear_globals`] | static obligations of linear globals: empty when their thread ends (in every mode); [`global_writes`]: the globals functions may write |
//! | [`teardown`] | static obligation of the destruction of the globals: the code it runs reaches no global destroyed before (in every mode) |
//! | [`futures`] | how futures move from the start of their context to its join (for the views and links of contexts) |
//! | [`targets`] | target sets of calls through function pointers; devirtualizes them (D155) |
//! | [`call_summaries`] | transitive summaries over the call graph, with the chains that explain them |
//! | [`summaries`] | function summaries (`keeps` / `uses_metadata` link parameters, `destroys` root types) |
//! | [`uncounted`] | link holders whose links need no count (`l`) |
//! | [`frozen`] | `F` in code that no destructor runs |
//! | [`fusion`] | link-count updates (`l`) that are undone before any check can observe them (count fusion) |
//! | [`elements`] | element ranges of arrays assigned only literals, and of the slices of them (for `ranges`, `conditions`) |
//! | [`view_lengths`] | the most elements the slices of arrays can have (for `ranges`) |
//! | [`ranges`] | integer overflow checks (ranges of integer locals, returned values and fields; not in the table) |
//! | [`versioning`] | overflow and bounds checks of index arithmetic in range loops (guarded unchecked loop copies) |
//! | [`headers`] | the header fields the remaining operations use, per heap root type (not in the table) |
//! | [`heap_blocks`] | the error for blocks of `sal.heap` in a program without the metadata table |
//! | [`start_roots`] | the heap object types whose count is found without registering the objects (not in the table) |
//! | [`stack`] | stack use: recursion with a proven depth, and the stack checks (`P`) of the other cycles of the call graph (in every mode, not in the table) |
//! | [`mirrors`] | the back links found through their mirrors, which ownership checks follow (not in the table) |
//! | [`pins`] | chains of calls across which the count updates of one root are netted (not in the table) |
//!
//! **Phases** (see [`Hbc::optimize`]): checks other than `L`/`R` are classified and erased first; then the
//! bookkeeping they alone observe (`o`, `a`) is erased (Observation 2 of the design notes: bookkeeping only
//! serves checks); then the lifetime analysis runs on what remains (it needs to know which runtime operations
//! still read the metadata of a local; its type-level filter uses the result of the uncounted-holder analysis,
//! which does not depend on `L`/`R` verdicts), then link counts (`l`) are erased where no remaining
//! lifetime, relocation or isolation check can observe them, the count updates that are undone before a check can
//! run are fused away, and the checks of `assume` statements are classified. Finally
//! the arithmetic proven not to overflow loses its overflow check (also the bounds checks that only the facts of the
//! conditions prove are erased there), and loops whose index arithmetic grows with the
//! loop counter are versioned. Header elision looks at the final bodies.
//!
//! **Invariant:** instrumentation ids are those of the full instrumentation, so the identifiers in reports and
//! runtime failures do not depend on the precision of the analysis.
//!
//! **Files:** one module per analysis (table above, `lifetime/` has sub-modules per sub-analysis), plus `types.rs`
//! (type-level relations: root types, containment, ownership reachability, crossings of places), `dataflow.rs` (the
//! forward dataflow solver), `local_map.rs` (maps and sets of locals that are cheap to clone, for dataflow states),
//! `feasibility.rs` (blocks reachable only through failure edges of calls that cannot fail, where nothing is
//! refuted), `erase.rs` (removal of erased operations) and `tests.rs`.

pub(crate) mod access;
pub(crate) mod assumable;
pub(crate) mod assumptions;
pub(crate) mod bounds;
pub(crate) mod call_summaries;
pub(crate) mod conditions;
pub(crate) mod concurrency;
pub(crate) mod dataflow;
pub(crate) mod elements;
pub(crate) mod element_origins;
pub(crate) mod emptiness;
pub(crate) mod endless_tasks;
pub(crate) mod entry_points;
pub(crate) mod erase;
pub(crate) mod facts;
pub(crate) mod frozen;
pub(crate) mod feasibility;
pub(crate) mod fusion;
pub(crate) mod guard_changes;
pub(crate) mod headers;
pub(crate) mod heap_blocks;
pub(crate) mod in_place;
pub(crate) mod known_results;
pub(crate) mod length_bound;
pub(crate) mod measures;
pub(crate) mod global_writes;
pub(crate) mod lengths;
pub(crate) mod lifetime;
pub(crate) mod linear_globals;
pub(crate) mod local_map;
pub(crate) mod lock_links;
pub(crate) mod midpoint;
pub(crate) mod mirrors;
pub(crate) mod object_invariants;
pub(crate) mod ownership;
pub(crate) mod pins;
pub(crate) mod foreign_calls;
pub(crate) mod futures;
pub(crate) mod writes;
pub(crate) mod precondition_checks;
pub(crate) mod preconditions;
pub(crate) mod ranges;
pub(crate) mod reinterpretation;
pub(crate) mod release_order;
pub(crate) mod returned_links;
pub(crate) mod shared_writes;
pub mod stack;
pub(crate) mod start_roots;
pub(crate) mod storage_writes;
pub(crate) mod subsumption;
pub(crate) mod summaries;
pub(crate) mod sync_moves;
pub(crate) mod targets;
pub(crate) mod task_code;
pub(crate) mod teardown;
pub(crate) mod transient_links;
pub(crate) mod types;
pub(crate) mod uncounted;
pub(crate) mod unreachables;
pub(crate) mod versioning;
pub(crate) mod view_lengths;

use std::collections::{BTreeSet, HashMap, HashSet};

use crate::datastructures::instrumentation::{
    Classified, HbcMode, InstrTable, OwnershipRepr, Reason, ReasonKind, Remedy, SolverProof, SolverSettings,
    UnprovenClaim, Verdict, needed_by,
};
use crate::datastructures::followed_run::Follower;
use crate::datastructures::ir::mir::{Body, Callee, InstrId, RtKind, RtOpKind, Statement, StatementKind, TerminatorKind};
use crate::datastructures::layout::{Metadata, MirrorPlan, MirrorTier, OwnershipPlan, RootHeaders};
use crate::datastructures::stack::StackPlan;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::sigs::Typed;
use crate::passes::mir_build::{MirOutput, TyCx, pretty};
use crate::passes::resolver::Program;
use crate::utils::cancel;
use crate::utils::diag::Diag;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};
use crate::utils::items::item_path;
use crate::utils::timing;

use self::lifetime::{
    ArrayParams, BufferLinks, CallBufferLinks, LinkCreations, LinkFlow, LiveLinks, LocalLinks, MustLinks, Retains,
};
use self::types::{TySet, TypeRel};

pub use self::targets::OUTSIDE_TARGET_SET;

/// Runs `go` with the check of the object invariants that follows a run of the program ([`Settings::follow`]), and
/// tells afterwards how much of the run it has compared.
pub fn follow_run<R>(program: &Program, typed: &Typed, hbc: &HbcOutput, go: impl FnOnce(&mut dyn Follower) -> R) -> Option<R> {
    let followed = hbc.followed.as_ref()?;
    let tcx = TyCx::new(program, typed);
    let rel = TypeRel::new(&tcx);
    let mut following = followed.following(&rel);
    let result = go(&mut following);
    eprintln!("followed: {} steps compared, frames given up: {:?}", following.steps, following.unfollowed);
    Some(result)
}

/// Result of hybrid borrow checking.
#[derive(Debug, Default)]
pub struct HbcOutput {
    pub table: InstrTable,
    /// refuted checks (compile errors)
    pub diags: Vec<Diag>,
    /// the condition errors among them that inputs could show better
    pub(crate) open_conditions: Vec<conditions::OpenCondition>,
    /// the header layouts of the heap root types (all full in full mode)
    pub headers: RootHeaders,
    /// the lowering of the ownership checks (the same in both modes)
    pub ownership: OwnershipPlan,
    /// the stack checks that remain and the recursions proven bounded
    pub stack: StackPlan,
    /// the back links that are found through their mirrors
    pub mirrors: MirrorPlan,
    /// the conditions only the solver proved (D216), which the report lists as their own class
    pub solver_proofs: Vec<SolverProof>,
    /// where a runtime check stays only because the solver, which may prove it, is not available
    /// ([`SolverSettings::available`]): the diagnostics there are undecided ([`Diag::settle_undecided`])
    pub undecided: Vec<(ModuleId, Span)>,
    /// the `ensure` statements of tests that are not proven, which fail their tests instead of the build
    pub unproven_claims: Vec<UnprovenClaim>,
    /// the precondition checks that remain (D-2026-12-22l), with the error that static mode reports for each
    pub precondition_errors: FxHashMap<InstrId, Diag>,
    /// what the static proofs claim, for the interpreter to test (optimized mode only; `--assert-proofs`)
    pub assertions: crate::datastructures::proof_assertions::ProofAssertions,
    /// for a run that the object invariants are to follow ([`Settings::follow`])
    pub(crate) followed: Option<Box<object_invariants::Followed>>,
    /// the range summaries the overflow checks were proven with (optimized mode only), for the search of missing
    /// preconditions of the arithmetic checks that remain (D242), which would otherwise compute them again
    pub(crate) overflow: Option<ranges::OverflowProver>,
}

/// How hybrid borrow checking runs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Settings {
    pub mode: HbcMode,
    /// whether ownership cycle checks are kept (`--no-cycle-checks` turns them off: ownership cycles then leak)
    pub cycle_checks: bool,
    /// the runtime lowering of the ownership checks: it decides which bookkeeping (`o`) and which header fields
    /// the remaining checks need
    pub ownership_repr: OwnershipRepr,
    /// whether contended `lock` blocks that are one access to a one-word global become atomic accesses
    /// (on by default, D186; `--no-atomic-locks` keeps their locks)
    pub atomic_locks: bool,
    /// where the metadata of roots lives at run time
    pub metadata: Metadata,
    /// whether the link-count updates that no check can observe are removed ([`fusion`]; `--no-count-fusion`
    /// turns it off)
    pub count_fusion: bool,
    /// how much mirrors are used ([`mirrors`]; `--mirror-tier`)
    pub mirror_tier: MirrorTier,
    /// whether the count updates of a root are netted across chains of calls ([`pins`]; `--no-pins` turns it off)
    pub pins: bool,
    /// whether the thread-local globals are followed as regions of their threads (`lifetime::thread_locals`;
    /// `--no-thread-locals` turns it off)
    pub thread_locals: bool,
    /// whether the checks whose link counts no remaining operation takes are proven after the erasure of link
    /// counts (`lifetime::verdicts`; `--no-untaken-counts` turns it off)
    pub untaken_counts: bool,
    /// whether invariants over the optional fields of objects are inferred and used by the facts analysis
    /// ([`object_invariants`]; `--no-object-invariants` turns it off)
    pub object_invariants: bool,
    /// whether heap objects whose count is found without registering them stay out of the table's bitmaps
    /// ([`start_roots`]; `--no-start-roots` turns it off)
    pub start_roots: bool,
    /// whether `none` facts survive the writes and calls that cannot change their place by type ([`facts`];
    /// `--no-empty-slots` turns it off)
    pub empty_slots: bool,
    /// whether the releases of links whose counts no check observes are left out (`lifetime`, "Unread counts";
    /// `--no-unread-counts` turns it off)
    pub unread_counts: bool,
    /// the solver tier of the conditions (D216; `--solver`, `--solver-rlimit`)
    pub solver: SolverSettings,
    /// whether the obligations of conditions stay in the MIR, undecided, for a run that evaluates them
    /// (`crate::counterexamples`)
    pub keep_conditions: bool,
    /// whether the check of the object invariants is to follow a run (`OOFC_FOLLOW` with `oofc run --interpret
    /// --assert-proofs`): the output has a solution for it then
    pub follow: bool,
}

impl Default for Settings {
    fn default() -> Settings {
        Settings {
            mode: HbcMode::default(),
            cycle_checks: true,
            ownership_repr: OwnershipRepr::default(),
            atomic_locks: true,
            metadata: Metadata::default(),
            count_fusion: true,
            mirror_tier: MirrorTier::default(),
            pins: true,
            thread_locals: true,
            untaken_counts: true,
            object_invariants: true,
            start_roots: true,
            empty_slots: true,
            unread_counts: true,
            solver: SolverSettings::default(),
            keep_conditions: false,
            follow: false,
        }
    }
}

impl From<HbcMode> for Settings {
    fn from(mode: HbcMode) -> Settings {
        Settings { mode, ..Settings::default() }
    }
}

/// Classifies every runtime operation of `mir` and, in optimized mode, erases the proven ones from the bodies.
/// Without cycle checks, the ownership checks are removed in both modes.
pub fn run(program: &Program, typed: &Typed, mir: &mut MirOutput, settings: Settings) -> HbcOutput {
    let mut verdicts: FxHashMap<InstrId, Verdict> = FxHashMap::default();
    let mut observers: FxHashMap<InstrId, Vec<InstrId>> = FxHashMap::default();
    let mut subsumed = subsumption::Subsumed::new();
    let tcx = TyCx::new(program, typed);
    let rel = timing::time("type relations", || TypeRel::of_program(&tcx, &mir.bodies));
    timing::note(|| format!("{} functions", mir.bodies.len()));
    timing::time("exchanged functions", || rel.record_exchanged(&mir.bodies));
    timing::time("write summaries", || rel.set_writes(writes::summaries(&rel, &mir.bodies)));
    let shared = timing::time("shared writes", || shared_writes::SharedWrites::of_program(&rel, &mir.bodies));
    rel.set_shared_writes(shared);
    // static obligations hold in every mode
    let obligations = timing::phase("static obligations");
    // first: the operations that always fail are errors, and the analyses below go on past them (see there)
    let mut diags = timing::time("always failing operations", || ranges::report_always_failing(&rel, &mut mir.bodies));
    let always_failing = !diags.is_empty();
    let (unchanged, reached) = timing::time("unreachable", || {
        let writes = storage_writes::StorageWrites::new(&rel, &mir.bodies);
        let (mut verdicts, errors) = unreachables::classify(&rel, &mir.bodies, &writes);
        let views = guard_changes::idle_views(program, &writes, &mir.bodies);
        verdicts.extend(views.into_iter().map(|id| (id, Verdict::Proven)));
        (verdicts, errors)
    });
    diags.extend(reached);
    let failure_free = timing::time("failure-free functions", || feasibility::failure_free(&rel, &mir.bodies));
    diags.extend(timing::time("emptiness", || emptiness::check(&rel, program, &mir.bodies, &failure_free)));
    diags.extend(timing::time("linear globals", || linear_globals::check(&rel, program, &mir.bodies)));
    diags.extend(timing::time("endless tasks", || endless_tasks::check(&rel, program, &mir.bodies)));
    diags.extend(timing::time("teardown", || teardown::check(&rel, program, &mir.bodies)));
    diags.extend(timing::time("unlocked uses", || concurrency::unlocked_uses::check(&tcx, &mir.bodies)));
    // before devirtualization: a call through a function pointer counts as code that may observe a cancellation
    diags.extend(timing::time("cancels without checks", || concurrency::cancels::check(&rel, program, &mir.bodies)));
    let mut sync_moves;
    {
        // all read the call summaries of the bodies as they are now
        let sums = summaries::Shared::new(&rel, &mir.bodies);
        diags.extend(timing::time("in place", || in_place::check(&rel, program, &mir.bodies, &sums)));
        diags.extend(timing::time("lock links", || lock_links::check(&rel, program, &mir.bodies, &sums)));
        diags.extend(timing::time("returned links", || returned_links::check(&rel, program, &mir.bodies, &sums)));
        sync_moves = timing::time("moves into sync storage", || sync_moves::plan(&rel, program, &mir.bodies, &sums));
    }
    // the isolation checks of the values that move into `sync` storage are sites of every mode
    diags.append(&mut sync_moves.diags);
    sync_moves.insert(mir);
    let mut conditions = match settings.keep_conditions {
        true => conditions::Checked::default(),
        false => timing::time("conditions", || conditions::check(&rel, program, &mir.bodies, settings.solver)),
    };
    let evaluated = timing::time("constant conditions", || {
        precondition_checks::constants::evaluate(&rel, mir, settings, &conditions.unproven_preconditions)
    });
    conditions.settle_constants(evaluated);
    // (after an operation that always fails the analyses go on with bodies that do not say so)
    let open_conditions = conditions.take_open(diags.len(), !always_failing);
    diags.extend(conditions.diags);
    if settings.mode == HbcMode::Optimized {
        // (the full mode keeps every check)
        assumptions::settle(&mut mir.bodies, &conditions.proven_assumptions);
        let removed = precondition_checks::settle(&mut mir.bodies, &conditions.unproven_preconditions);
        verdicts.extend(removed.into_iter().map(|id| (id, Verdict::Proven)));
    }
    verdicts.extend(precondition_checks::residual(&conditions.unproven_preconditions));
    emptiness::remove_obligations(&mut mir.bodies);
    if !settings.keep_conditions {
        conditions::remove_obligations(&mut mir.bodies);
    }
    drop(obligations);
    let mut root_headers = RootHeaders::default();
    let mut locks = concurrency::locks::Lowered::default();
    let mut overflow = None;
    let mut assertions = crate::datastructures::proof_assertions::ProofAssertions::default();
    let mut followed = None;
    let mut disabled = HashSet::new();
    // the lock order is the same in both modes: inferred before calls are resolved
    let (lock_order, order_diags) = timing::time("lock order", || concurrency::order::infer(&rel, program, &mir.bodies));
    let shared = std::sync::Arc::new(lock_order.order.clone());
    for body in mir.bodies.values_mut() {
        body.locks.order = shared.clone();
    }
    if settings.mode == HbcMode::Optimized {
        diags.extend(order_diags);
        let _phase = timing::phase("devirtualization");
        // calls through function pointers become direct calls of their targets (D155): the analyses join over them
        let resolution = targets::devirtualize(&rel, &mut mir.bodies);
        rel.set_escaping(resolution.escaping);
        // the calls through pointers that became direct calls have summaries now
        rel.set_writes(writes::summaries(&rel, &mir.bodies));
    }
    // the calls are final now (devirtualized): the arguments tell where parameters' targets lie
    // (this must stay after `targets::devirtualize` above: `place_roots` narrows through the parameter roots only
    // once they are set, and an analysis that runs before sees no narrowing, which is safe but less precise)
    timing::time("parameter roots", || rel.set_param_roots(access::foreign::param_roots(&rel, &mir.bodies)));
    // (the access checks are judged after this: their caller facts read the lending flags of the calls)
    timing::time("lent accesses", || access::lending::mark_lent_accesses(&rel, &mut mir.bodies));
    let plan = timing::time("ownership descent", || ownership::descent::plan(&rel, &mir.bodies, settings.ownership_repr));
    if settings.mode == HbcMode::Optimized {
        // a proven `unreachable` leaves its block without code, and the view of a guard that writes nothing it
        // conflicts with is not held
        let proven: HashSet<InstrId> = unchanged.iter().filter(|(_, v)| **v == Verdict::Proven).map(|(id, _)| *id).collect();
        for body in mir.bodies.values_mut() {
            erase::remove(body, &proven);
        }
        rel.record_part_views(&mir.bodies);
        verdicts.extend(unchanged);
        let mut hbc = Hbc {
            program,
            rel: &rel,
            plan: &plan,
            verdicts: &mut verdicts,
            observers: &mut observers,
            subsumed: &mut subsumed,
            diags: &mut diags,
            solver_proofs: &mut conditions.solver_proofs,
            followed: &mut followed,
            undecided: &mut conditions.undecided,
        };
        let (counted, prover);
        (counted, locks, prover, assertions) =
            timing::time("optimize", || hbc.optimize(mir, &failure_free, settings, (&lock_order, &mut disabled)));
        overflow = Some(prover);
        let _phase = timing::phase("headers and start roots");
        root_headers = headers::root_headers(&rel, &mir.bodies, &counted, &plan);
        // (a frozen check reads no count: the releases nothing reads stay out, as their retains do)
        if settings.unread_counts {
            let read = lifetime::read_count_roots(&rel, &mir.bodies);
            let unread = lifetime::unread_link_targets(&rel, &mir.bodies, &read);
            root_headers.set_unread_link_targets(unread);
        }
        // a frozen check finds the root of an address in the table: every heap root stays registered there
        if settings.start_roots && !freezes(mir) {
            let starts = start_roots::of_headers(&rel, &mir.bodies, &root_headers);
            root_headers.set_start_roots(starts.types, starts.links);
        }
    } else if !settings.cycle_checks {
        disabled = cycle_checks(mir);
        for body in mir.bodies.values_mut() {
            erase::remove(body, &disabled);
        }
    }
    for id in &disabled {
        verdicts.insert(*id, Verdict::Proven);
    }
    // a frozen check finds the root of an address, which only the table can
    let metadata = if freezes(mir) { Metadata::Table } else { settings.metadata };
    if metadata == Metadata::Table {
        // The table finds the root of every address, so converting a link to a raw pointer records nothing. The
        // analyses above have still seen the conversions: the roots they may point into keep their metadata.
        let exposures = exposures(mir);
        for body in mir.bodies.values_mut() {
            erase::remove(body, &exposures);
        }
        verdicts.extend(exposures.into_iter().map(|id| (id, Verdict::Proven)));
    }
    // the checks that a static proof removed (not those an option removed)
    if settings.mode == HbcMode::Optimized {
        let proven = verdicts.iter().filter(|(id, v)| **v == Verdict::Proven && !disabled.contains(id));
        assertions.proven = proven.map(|(id, _)| *id).collect();
    }
    let mut assumable = timing::time("assumable predicates", || assumable::predicates(&rel, &mir.bodies));
    let entries = mir
        .instrs
        .iter()
        .map(|i| {
            let verdict = verdicts.get(&i.id).cloned().unwrap_or(Verdict::Residual(Vec::new()));
            // (an `assume` before a destruction says nothing about the links that its destructors leave)
            let outrun = verdict.remains_for(ReasonKind::Destructor);
            Classified {
                info: i.clone(),
                assumable: assumable.remove(&i.id).filter(|_| !outrun),
                verdict,
                observers: observers.remove(&i.id).unwrap_or_default(),
            }
        })
        .collect();
    let mirrors = timing::time("mirrors", || {
        mirrors::plan(&rel, &mir.bodies, settings.mirror_tier, metadata, settings.ownership_repr)
    });
    if settings.pins {
        timing::time("pins", || pins::plan(&rel, &mut mir.bodies, metadata));
    }
    // after every analysis: changes the order of count updates only, no verdict
    timing::time("release order", || release_order::release_after_retains(&tcx, &mut mir.bodies));
    root_headers.set_uneven(rel.reinterpreted().uneven().clone());
    let stack = timing::time("stack plan", || stack::plan(&rel, &mir.bodies));
    HbcOutput {
        table: InstrTable {
            mode: settings.mode,
            entries,
            disabled,
            subsumed,
            locks: locks.summary,
            lock_blocks: locks.blocks,
        },
        diags,
        open_conditions,
        solver_proofs: conditions.solver_proofs,
        undecided: conditions.undecided,
        unproven_claims: conditions.unproven_claims,
        precondition_errors: conditions.unproven_preconditions.into_iter().map(|(id, u)| (id, u.error)).collect(),
        headers: root_headers.stored(metadata),
        ownership: plan,
        stack,
        mirrors,
        assertions,
        followed,
        overflow,
    }
}

/// The lowering of the ownership checks in `bodies` for the representation `repr`, as [`run`] decides it (for
/// callers that generate code without running hybrid borrow checking).
pub fn ownership_plan(
    program: &Program,
    typed: &Typed,
    bodies: &FxHashMap<DefId, Body>,
    repr: OwnershipRepr,
) -> OwnershipPlan {
    let tcx = TyCx::new(program, typed);
    ownership::descent::plan(&TypeRel::of_program(&tcx, bodies), bodies, repr)
}

/// Whether a frozen check remains in `mir` (`frozen`): every root is then registered in the metadata table.
fn freezes(mir: &MirOutput) -> bool {
    mir.bodies.values().any(Body::has_frozen_checks)
}

/// The ownership (cycle) checks of `mir`: the ones `--no-cycle-checks` removes. (The ownership analysis never
/// refutes a check, so none of them is a compile error that would have to be kept.) A test of `owns(p, q)` checks
/// nothing and stays: the program reads its answer.
fn cycle_checks(mir: &MirOutput) -> HashSet<InstrId> {
    let statements = mir.bodies.values().flat_map(|body| &body.blocks).flat_map(|block| &block.statements);
    let tests: HashSet<InstrId> = statements
        .filter_map(|st| match &st.kind {
            StatementKind::Rt(op) if op.test.is_some() => Some(op.id),
            _ => None,
        })
        .collect();
    mir.instrs.iter().map(|i| i.id).filter(|id| id.kind == RtKind::OwnershipCheck && !tests.contains(id)).collect()
}

/// The operations of `mir` that record the target of a link converted to a raw pointer (`RtOpKind::Expose`).
fn exposures(mir: &MirOutput) -> HashSet<InstrId> {
    let statements = mir.bodies.values().flat_map(|body| &body.blocks).flat_map(|block| &block.statements);
    let exposure = |st: &Statement| match &st.kind {
        StatementKind::Rt(op) if matches!(op.kind, RtOpKind::Expose { .. }) => Some(op.id),
        _ => None,
    };
    statements.filter_map(exposure).collect()
}

/// The state of the optimized mode.
struct Hbc<'h, 'r> {
    program: &'h Program,
    rel: &'r TypeRel<'r>,
    /// the lowering of the ownership checks
    plan: &'h OwnershipPlan,
    verdicts: &'h mut FxHashMap<InstrId, Verdict>,
    /// the checks that observe each kept bookkeeping operation (D133)
    observers: &'h mut FxHashMap<InstrId, Vec<InstrId>>,
    /// the checks erased by subsumption, with the check that subsumes each
    subsumed: &'h mut subsumption::Subsumed,
    diags: &'h mut Vec<Diag>,
    /// what only the solver proved: the conditions, and the checks of phase 6 after them (D216)
    solver_proofs: &'h mut Vec<SolverProof>,
    /// the solution for a run that is followed
    followed: &'h mut Option<Box<object_invariants::Followed>>,
    /// see [`HbcOutput::undecided`]
    undecided: &'h mut Vec<(ModuleId, Span)>,
}

/// The items of the bodies, sorted (the analyses visit bodies in a deterministic order).
pub(crate) fn sorted_defs(bodies: &FxHashMap<DefId, Body>) -> Vec<DefId> {
    let mut defs: Vec<DefId> = bodies.keys().copied().collect();
    defs.sort();
    defs
}

/// The bodies in an order in which every callee comes before its callers, except along cycles of the call graph (a
/// direct call, by depth-first search from the bodies in [`sorted_defs`] order). A pass over the bodies in this order
/// sees the final summary of every callee off the cycles; a fixpoint visits most bodies once.
pub(crate) fn callees_first(bodies: &FxHashMap<DefId, Body>) -> Vec<DefId> {
    fn visit(d: DefId, bodies: &FxHashMap<DefId, Body>, seen: &mut FxHashSet<DefId>, out: &mut Vec<DefId>) {
        if !seen.insert(d) {
            return;
        }
        let Some(body) = bodies.get(&d) else { return };
        for bb in &body.blocks {
            if let TerminatorKind::Call { callee: Callee::Fn(f), .. } = &bb.terminator.kind {
                visit(*f, bodies, seen, out);
            }
        }
        out.push(d);
    }
    let mut defs: Vec<DefId> = bodies.keys().copied().collect();
    defs.sort();
    let (mut seen, mut out) = (FxHashSet::default(), Vec::new());
    for d in defs {
        visit(d, bodies, &mut seen, &mut out);
    }
    out
}

impl Hbc<'_, '_> {
    /// The operations proven so far.
    fn proven(&self) -> FxHashSet<InstrId> {
        self.verdicts.iter().filter(|(_, v)| **v == Verdict::Proven).map(|(id, _)| *id).collect()
    }

    /// Erases the operations proven so far from all bodies.
    fn erase(&self, mir: &mut MirOutput) {
        let ids = self.proven();
        for body in mir.bodies.values_mut() {
            erase::remove(body, &ids);
        }
    }

    /// Marks the checks of the given kinds that facts prove (`facts`) as proven, unless they are refuted.
    fn prove_by_facts(&mut self, by_facts: &HashSet<InstrId>, kinds: &[RtKind]) {
        for id in by_facts.iter().filter(|id| kinds.contains(&id.kind)) {
            if !matches!(self.verdicts.get(id), Some(Verdict::Refuted(_))) {
                self.verdicts.insert(*id, Verdict::Proven);
            }
        }
    }

    /// Names, for every check that stays only because of the destructors that run before it (`relinked`, see
    /// [`facts::ByFacts`]), these destructors as its reason: no link points into the value before the destruction, so
    /// the reasons of the lifetime analysis, which are about links that exist by then, do not apply.
    fn explain_relinked(&mut self, mir: &MirOutput, relinked: &HashMap<InstrId, BTreeSet<DefId>>) {
        for (id, destructors) in relinked {
            let Some(Verdict::Residual(reasons)) = self.verdicts.get_mut(id) else { continue };
            let unlinked = match assumable::of_check(self.rel, &mir.bodies[&id.item], *id) {
                Some(a) => format!("`{}` holds", a.condition),
                None => "no link points into the value".to_string(),
            };
            let names: Vec<String> = destructors.iter().map(|d| format!("`{}`", item_path(self.program, *d))).collect();
            let names = names.join(", ");
            let (runs, them) = match destructors.len() {
                1 => (format!("the destructor {names} runs"), "it"),
                _ => (format!("the destructors {names} run"), "they"),
            };
            let detail = format!(
                "{unlinked} before the destruction, but {runs} after that and before the check, and {them} may store a \
                 link into the destroyed value or move a linked object into it"
            );
            let hint = format!(
                "let {names} leave no link into the value that is destroyed: store a copy of the data or an index \
                 instead of a link. The compiler then proves the check."
            );
            *reasons = vec![
                Reason::new(ReasonKind::Destructor, detail)
                    .about(destructors.iter().copied().collect())
                    .remedy(Some(Remedy { hint, insertion: None })),
            ];
        }
    }

    /// The conditions, as written, that hold before a destruction whose check stays because of its destructors
    /// (`relinked`), with the function they are in.
    fn outrun_conditions(
        &self,
        mir: &MirOutput,
        relinked: &HashMap<InstrId, BTreeSet<DefId>>,
    ) -> HashSet<(DefId, String)> {
        let stays = |id: &&InstrId| matches!(self.verdicts.get(*id), Some(Verdict::Residual(_)));
        let condition = |id: &InstrId| Some((id.item, assumable::of_check(self.rel, mir.bodies.get(&id.item)?, *id)?.condition));
        relinked.keys().filter(stays).filter_map(condition).collect()
    }

    /// Marks the bounds and measure checks that the facts of the conditions prove as proven (they are residual: the
    /// bounds analysis left them, measure checks start so). A check that the bounds analysis found subsumed by one of
    /// them is now proven by the facts too (its subsuming check never fails), so the report no longer names an
    /// erased check as its reason.
    fn prove_by_conditions(&mut self, proven: conditions::ProvenChecks) {
        self.solver_proofs.extend(proven.by_solver);
        self.undecided.extend(proven.undecided);
        for id in &proven.sites {
            if matches!(self.verdicts.get(id), Some(Verdict::Residual(_))) {
                self.verdicts.insert(*id, Verdict::Proven);
            }
        }
        self.subsumed.retain(|_, by| !proven.sites.contains(by));
    }

    /// Marks the checks that an earlier check subsumes (`subsumption`) as proven, unless another analysis decided
    /// them already: the report names the subsuming check only where subsumption is what proves the check.
    fn prove_subsumed(&mut self, subsumed: &subsumption::Subsumed) {
        for (id, by) in subsumed {
            if !matches!(self.verdicts.get(id), Some(Verdict::Proven | Verdict::Refuted(_))) {
                self.verdicts.insert(*id, Verdict::Proven);
                self.subsumed.insert(*id, *by);
            }
        }
    }

    /// "L3 in `f`": an instrumentation id with its item, for reasons.
    fn code(&self, id: InstrId) -> String {
        format!("{} in `{}`", pretty::instr_id(&id), item_path(self.program, id.item))
    }

    /// Marks a kept bookkeeping operation as residual, needed by the checks `observers` that may observe it (at least
    /// one; the operation itself for a view that may be registered again while it is held).
    fn observed_by(&mut self, id: InstrId, observers: Vec<InstrId>) {
        let first = observers[0];
        let kind = match self.verdicts.get(&first) {
            Some(Verdict::Residual(r)) if !r.is_empty() => r[0].kind,
            _ => ReasonKind::PathJoin,
        };
        let detail = if first == id {
            "the view may be registered again while it is held (recursion)".to_string()
        } else {
            needed_by(&observers.iter().map(|o| self.code(*o)).collect::<Vec<_>>())
        };
        self.verdicts.insert(id, Verdict::Residual(vec![Reason::new(kind, detail)]));
        if first != id {
            self.observers.insert(id, observers);
        }
    }

    /// Classifies all operations and erases the proven ones, phase by phase (see the module documentation).
    /// Returns the counted heap root types (`lifetime`, "Links into heap objects") and how the `lock` blocks are
    /// lowered. Without cycle checks (`settings`), the ownership checks are removed right after their
    /// classification (so that the parent updates only they observe are erased too) and collected in `disabled`.
    /// `failure_free`: the functions that cannot fail (`feasibility`); `lock_order`: the inferred lock order.
    fn optimize(
        &mut self,
        mir: &mut MirOutput,
        failure_free: &FxHashSet<DefId>,
        settings: Settings,
        (lock_order, disabled): (&concurrency::order::Inferred, &mut HashSet<InstrId>),
    ) -> (TySet, concurrency::locks::Lowered, ranges::OverflowProver, crate::datastructures::proof_assertions::ProofAssertions) {
        let rel = self.rel;
        let defs = sorted_defs(&mir.bodies);
        let mut summaries = timing::time("call summaries", || summaries::compute(rel, &mir.bodies));
        let regions = timing::time("regions", || lifetime::regions::analyze(rel, &mir.bodies, &mut summaries));
        // the same checks with the thread-local globals as regions of their threads' root functions
        let thread_locals = timing::time("thread locals", || {
            settings.thread_locals.then(|| lifetime::thread_locals::analyze(rel, &mir.bodies)).flatten()
        });
        // refutations only in blocks that some execution may reach (ids are stable across erasure)
        let infeasible: HashSet<InstrId> = timing::time("feasibility", || {
            defs.iter().flat_map(|d| feasibility::infeasible_sites(&mir.bodies[d], failure_free)).collect()
        });
        let mut ownership: HashMap<InstrId, Verdict> = timing::time("ownership", || {
            defs.iter().flat_map(|d| ownership::Ownership::new(rel, &mir.bodies[d], &summaries).run()).collect()
        });
        // (an invariant of a type speaks about storage written as that type)
        let has_invariants = rel.reinterpreted().is_empty();
        if settings.follow && has_invariants {
            *self.followed = object_invariants::Followed::of(rel, &mut mir.bodies, &summaries).map(Box::new);
        }
        // on the full instrumentation: every retain and view registration that may kill a fact is still there
        let invariants = match settings.object_invariants && has_invariants {
            true => timing::time("object invariants", || {
                // (with the ownership checks that are left, for the window check to judge)
                let open = ownership.iter().filter(|(_, v)| matches!(v, Verdict::Residual(_))).map(|(id, _)| *id);
                object_invariants::infer(rel, &mut mir.bodies, &summaries, open.collect())
            }),
            false => object_invariants::Invariants::default(),
        };
        for id in invariants.proven_ownership() {
            ownership.insert(*id, Verdict::Proven);
        }
        let facts::ByFacts { proven: by_facts, relinked } = timing::time("facts", || {
            facts::proven(rel, &mir.bodies, &summaries, &invariants, settings.empty_slots)
        });
        let subsumed = timing::time("subsumption", || subsumption::subsumed(rel, &mir.bodies));

        // 1. checks other than lifetime and relocation
        let phase = timing::phase("1. ownership, bounds, access, concurrency");
        self.verdicts.extend(ownership);
        for d in &defs {
            cancel::checkpoint();
            let body = &mir.bodies[d];
            let (verdicts, subsumed) = bounds::Bounds::with_summaries(rel, body, &summaries).run();
            self.verdicts.extend(verdicts);
            self.subsumed.extend(subsumed);
        }
        // installations into storage outside the regions the installed value comes from
        for id in regions.installs_apart() {
            self.verdicts.insert(id, Verdict::Proven);
        }
        self.verdicts.extend(access::classify(rel, &mir.bodies, &regions));
        self.verdicts.extend(frozen::classify(rel, self.program, &mir.bodies));
        let (verdicts, diags) = concurrency::classify(
            rel,
            self.program,
            &mir.bodies,
            &mir.instrs,
            (&infeasible, &by_facts),
            &regions,
            lock_order,
        );
        self.verdicts.extend(verdicts);
        self.verdicts.extend(concurrency::distinct::classify(rel, &mir.bodies, &summaries));
        self.diags.extend(diags);
        self.prove_by_facts(&by_facts, &[RtKind::AccessCheck, RtKind::DeadlockCheck]);
        self.prove_subsumed(&subsumed);
        if !settings.cycle_checks {
            *disabled = self::cycle_checks(mir);
            for id in disabled.iter() {
                self.verdicts.insert(*id, Verdict::Proven);
            }
        }
        self.erase(mir);
        drop(phase);

        // 2. bookkeeping observed only by those checks
        let phase = timing::phase("2. bookkeeping and locks");
        self.parent_updates(mir);
        let (views, kept) = access::erasable_views(rel, &mir.bodies, &self.proven());
        for id in views {
            self.verdicts.insert(id, Verdict::Proven);
        }
        let (views, context_kept) = access::erasable_context_views(rel, &mir.bodies, &regions, &self.proven());
        for id in views {
            self.verdicts.insert(id, Verdict::Proven);
        }
        for (id, o) in kept.into_iter().chain(context_kept) {
            self.observed_by(id, o);
        }
        self.erase(mir);

        // 2b. locks that are never contended, and blocks that are one atomic access (the access checks and views
        // that read locks are the remaining ones)
        let count_erased = concurrency::locks::deadlock_check_remains(self.verdicts);
        let lowering = concurrency::locks::Options { count_erased, atomic: settings.atomic_locks };
        let mut locks = concurrency::locks::lower(rel, self.program, &mut mir.bodies, &mir.instrs, lowering);
        self.verdicts.extend(std::mem::take(&mut locks.verdicts));
        drop(phase);

        // 3. lifetime and relocation checks (the metadata uses of callees are those of the remaining operations)
        let phase = timing::phase("3. lifetime and relocation");
        timing::time("metadata uses", || summaries::compute_metadata_uses(rel, &mir.bodies, &mut summaries));
        let local_links = timing::phase("local links and refutations");
        let names = |f: DefId| item_path(self.program, f);
        let mut links: HashMap<DefId, LocalLinks> = HashMap::new();
        let mut refutations = Vec::new();
        let mut relocations: HashMap<DefId, Vec<BufferLinks>> = HashMap::new();
        let mut lent: Vec<(DefId, CallBufferLinks)> = Vec::new();
        let arrays = timing::time("array parameters", || ArrayParams::compute(rel, &mir.bodies));
        let lends = |f: DefId, i: usize| !arrays.replaces(f, i);
        for d in &defs {
            cancel::checkpoint();
            let body = &mir.bodies[d];
            let flow = LinkFlow::new(rel, body, &summaries).inspecting();
            links.insert(*d, lifetime::local_links(&flow, &names));
            let found = MustLinks::new(rel, body, &lends).analyze();
            refutations.extend(found.refutations.into_iter().filter(|r| !infeasible.contains(&r.check)).map(|r| (*d, r)));
            relocations.insert(*d, found.relocations);
            lent.extend(found.calls.into_iter().map(|c| (*d, c)));
        }
        drop(local_links);
        let mut uncounted = timing::time("uncounted", || uncounted::compute(rel, &mir.bodies, &summaries, &regions, &links));
        for d in &defs {
            let body = mir.bodies.get_mut(d).expect("body");
            body.uncounted_roots = links[d].header_free.clone();
            body.uncounted_links = uncounted.remove(d).unwrap_or_default();
        }
        // heap roots whose count may be non-zero: linked by some link creation *and* targeted by a counted retain
        let retains = timing::time("retains", || Retains::classify(rel, &mir.bodies, &links));
        let creations = LinkCreations::of(rel, defs.iter().map(|d| &mir.bodies[d]));
        let counted = creations.roots().intersection(&retains.counted_heap);
        let mut obligations = Vec::new();
        let lifetime_checks = timing::phase("lifetime checks");
        for d in &defs {
            let tracked = lifetime::TrackedRegions { regions: &regions, thread_locals: thread_locals.as_ref() };
            let found = (&creations, relocations[d].as_slice());
            let live = self.lifetime_checks(&mir.bodies[d], &links[d], &counted, tracked, found);
            obligations.extend(live.into_iter().map(|l| (*d, l)));
        }
        drop(lifetime_checks);
        // destructions into whose group no stored link points, where no local holds a counted link either
        let mut by_facts = by_facts;
        let by_invariants = timing::time("invariant checks", || invariants.proven_checks(rel, &mir.bodies, &links));
        by_facts.extend(by_invariants.proven);
        self.prove_by_facts(&by_facts, &[RtKind::LifetimeCheck, RtKind::RelocationCheck]);
        self.explain_relinked(mir, &relinked);
        for (id, reason) in by_invariants.behind_unknown {
            if let Some(Verdict::Residual(reasons)) = self.verdicts.get_mut(&id) {
                reasons.push(reason);
            }
        }
        // a destruction that stays checked: name the link that still points into the object, where one is known
        for (id, hint) in invariants.hints() {
            if let Some(Verdict::Residual(reasons)) = self.verdicts.get_mut(&id)
                && let Some(stored) = reasons.iter_mut().find(|r| r.kind == ReasonKind::StoredLink)
            {
                stored.detail = format!("{}; on a path to this point, {hint} still points into the destroyed object", stored.detail);
            }
        }
        // ... and the invariant that would have proven it, with the write that breaks it
        let residual: Vec<InstrId> = self
            .verdicts
            .iter()
            .filter(|(id, v)| id.kind == RtKind::LifetimeCheck && matches!(v, Verdict::Residual(_)))
            .map(|(id, _)| *id)
            .collect();
        for id in residual {
            let Some(advice) = mir.bodies.get(&id.item).and_then(|body| invariants.advice(rel, body, id)) else { continue };
            if let Some(Verdict::Residual(reasons)) = self.verdicts.get_mut(&id)
                && let Some(stored) = reasons.iter_mut().find(|r| r.kind == ReasonKind::StoredLink)
            {
                stored.detail = format!("{}; {}", stored.detail, advice.detail);
                stored.remedy = stored.remedy.take().or(advice.remedy);
            }
        }
        // a check that an earlier test proves never fails: the test fails first
        let mut refuted = HashSet::new();
        for (d, r) in refutations.into_iter().filter(|(_, r)| !by_facts.contains(&r.check)) {
            refuted.insert(r.check);
            self.refute(&mir.bodies[&d], &mir.instrs, r);
        }
        // local links used after a check that they may make fail (D124), unless refuted already or assumed away
        let unmet = |l: &LiveLinks| ![&refuted, &by_facts, &infeasible].iter().any(|s| s.contains(&l.check));
        for (d, live) in obligations.iter().filter(|(_, l)| unmet(l)) {
            self.live_links_error(&mir.bodies[d], &mir.instrs, live);
        }
        // links into the elements of a growable array used after a `push` or `pop` on it on every path (D236)
        for d in &defs {
            for r in relocations[d].iter().filter(|r| ![&by_facts, &infeasible].iter().any(|s| s.contains(&r.check))) {
                self.live_element_links_error(&mir.bodies[d], &mir.instrs, r);
            }
        }
        // ... and after a call that may relocate an array it is lent, by a `push` or `pop` whose check stays
        let stays = |id: InstrId| {
            let eliminated = [&by_facts, &infeasible].iter().any(|s| s.contains(&id));
            !eliminated && !matches!(self.verdicts.get(&id), Some(Verdict::Proven))
        };
        let relocators = arrays.relocators(stays);
        for (d, call) in &lent {
            if let Some(r) = relocators.get(&call.callee).and_then(|v| v.get(call.param).copied().flatten()) {
                self.lent_element_links_error(&mir.bodies[d], call, r);
            }
        }
        self.erase(mir);
        drop(phase);

        // 4. link counts
        timing::time("4. link counts", || self.link_counts(mir, &retains));
        self.erase(mir);
        if settings.count_fusion {
            for id in timing::time("count fusion", || fusion::fuse(rel, &mut mir.bodies)) {
                self.verdicts.insert(id, Verdict::Proven);
                self.observers.remove(&id);
            }
        }

        // 4b. the checks whose link counts no operation left takes, and the counting only they observed
        let untaken = timing::phase("4b. untaken counts");
        if settings.untaken_counts && self.checks_of_untaken_counts(mir, &links) {
            self.erase(mir);
            self.link_counts(mir, &Retains::classify(rel, &mir.bodies, &links));
            self.erase(mir);
        }
        drop(untaken);

        // 5. assumptions (after the tests of memory predicates they may use have been decided)
        let (verdicts, warnings) = assumptions::classify(self.program, &mir.bodies, &self.outrun_conditions(mir, &relinked));
        self.verdicts.extend(verdicts);
        self.diags.extend(warnings);
        self.erase(mir);

        // 6. overflow, division and slice bounds checks (not instrumentation sites: they have no verdicts; the report
        //    lists the arithmetic ones that remain from the final bodies), and the bounds and measure checks that only
        //    the facts of the conditions prove (the code computing a proven measure goes with its checks)
        self.verdicts.extend(measures::residual(mir.instrs.iter().map(|i| i.id)));
        let (results, overflow) =
            timing::time("6. overflow ranges", || ranges::elide_overflow_checks(rel, &mut mir.bodies));
        let phase = timing::phase("6. division, ordered overflow and slice checks");
        // what the facts of the conditions prove: divisions, measures, and the overflow and bounds checks left so far
        let proven = timing::time("checks by conditions", || {
            conditions::elide_checks(rel, &mut mir.bodies, &results, settings.solver)
        });
        self.prove_by_conditions(proven);
        self.erase(mir);
        timing::time("ordered overflow and slices", || {
            bounds::elide_ordered_overflow_and_slice_checks(rel, &mut mir.bodies)
        });
        let proven = self.proven();
        for body in mir.bodies.values_mut() {
            measures::remove_proven(body, &proven);
        }
        drop(phase);

        // 7. loop versioning (the versioned bounds checks keep their verdicts: they remain in the original loops)
        timing::time("7. loop versioning", || versioning::version_loops(rel, &mut mir.bodies));
        (counted, locks, overflow, invariants.assertions(&mir.bodies))
    }
}

#[cfg(test)]
mod tests;
