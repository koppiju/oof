//! The C parts of a program (pass 9): everything but the code of the MIR bodies, which the LLVM backend generates
//! (`passes::llvm`), as C11 code that is compiled together with the runtime `oofrt` (`src/runtime/`), in one
//! translation unit or, for a large program, in several (`units.rs`): the type definitions, the glue (destruction,
//! ownership walks, retains, isolation), the global data and the entry. The C representation of the values defines
//! their layout, which the IR computes (`passes::llvm::layout`).
//!
//! **Input:** the program, its types and the MIR bodies after hybrid borrow checking (pass 7): the runtime
//! operations that remain, the decisions recorded in the bodies (`Body::uncounted_roots`: locals that need
//! no header; `Body::uncounted_links`: link holders whose links are not counted), the header layouts of the heap
//! root types ([`RootHeaders`]) and the lowering of the ownership checks ([`OwnershipPlan`]).
//!
//! **Output:** the C code in parts (`emit_program_with`, [`CProgram`]), which a build turns into translation units
//! ([`CProgram::sources`]) and compiles together with the IR ([`build_with_foreign`]).
//!
//! Representation of oof values in C:
//!
//! | oof type | C type |
//! |---|---|
//! | `u8`..`u64`, `i8`..`i64`, `usize`, `isize` | `<stdint.h>` types (pointer-sized integers are 64 bit) |
//! | `u1` / `char` | `bool` / `uint8_t` |
//! | `f32` / `f64` | `float` / `double` |
//! | `u0`, never | erased: no locals, fields or parameters; functions returning it are `void` |
//! | struct `S` | `struct oof_S_<def>` (fields `f<index>`) |
//! | enum `E` | `struct oof_E_<def> { tag; union { struct {..} v<variant>; } u; }` |
//! | enum set of enums without payloads | `uint32_t`: the variant id (`VariantIds::code`, 1-based) |
//! | result of a fallible call (`Result`) | `struct oof_F_<value ty> { uint32_t err; T val; }` (`err` 0 = success) |
//! | `[T; N]` | `struct oof_T_<ty> { T a[N]; }` (assignable) |
//! | `*T` | `T*` pointing to the payload of an `oofrt_alloc`ed root (in front: the header `T` needs) |
//! | `&T` | `T*`; with headers `oofrt_link { ptr, root }` if links of target type `T` are counted (`link_repr.rs`) |
//! | `[]T` | `struct oof_slice_<elem> { T* ptr; uint64_t len; }`; with headers also `oofrt_header* root` |
//! | `[T]` | `oofrt_buffer` |
//! | `Future[T]` | `oofrt_task *` (the context's thread; its value is stored in the context's environment) |
//! | `sync T` (target of `&sync T`, `*sync T`) | like `T` (the lock is in the header of the root) |
//! | `#T` | `T*` |
//! | function types | `typedef R (*oof_T_<ty>)(..)` |
//! | `?*T`, `?&T`, `?[]T`, `?fn` | the inner representation, `NULL` pointer = `none` |
//! | other `?T` | `struct oof_T_<ty> { bool some; T val; }` |
//!
//! Locals that are the root of a place that is linked (or inspected by a runtime operation) are stored
//! together with a full header (`Cx::headered_locals`), so that links to them can be counted like links into heap
//! roots (book: `hbc/runtime-checks.md`, "Metadata").
//!
//! **Phases** (see `Cx::generate`): the program's own functions (prototype, and body by the backend, `Bodies`),
//! globals and their initialization; then the glue functions and type definitions requested on the way and the
//! library functions and generic instances the generated code names, until nothing is pending; then `main`. Library
//! functions that nothing names are not generated. The sections go into a [`CProgram`] (declarations, data,
//! functions, entry).
//!
//! **Files:**
//! - `body.rs`: what the C parts know about MIR bodies (the locals stored as roots, the C expressions of places
//!   and constants that the bridge of the LLVM backend uses), with the sub-modules in `body/`,
//! - `types.rs`: C types and type definitions,
//! - `destruction.rs`: destroy glue and the glue of the destruction-group phases,
//! - `work_list.rs`: the phase glue of recursive types, which defers nested values to the runtime work list,
//! - `headers.rs`: header expressions and allocation functions of heap roots, by root type,
//! - `ownership.rs`: ownership glue (`o`, `O`) for the ownership parents and root labels,
//! - `descent.rs`: the glue of the ownership checks lowered as a descent of the moved value,
//! - `link_glue.rs`: retain glue for copies of values whose links depend on the variant held (enum payloads),
//! - `link_repr.rs`: the decision which link types are thin (plain pointers) and the C code of link values,
//! - `mirrors.rs`: mirrored back links: the ownership walk along them,
//! - `concurrency.rs`: atomic bookkeeping (shared types), context environments, isolation glue,
//! - `globals.rs`: global variables, their initialization and destruction, the C `main`,
//! - `probe_main.rs`: the C `main` of a probe executable (the test runs of preconditions, `passes::report::probe`),
//! - `glue.rs`: the traversal of the parts of a value shared by the glue functions,
//! - `symbols.rs`: function names and prototypes, string literals, instrumentation sites, source locations,
//! - `traces.rs`: the sites of error traces and their table,
//! - `stack_usage.rs`: the stack bounds of the program (frame sizes and calls reported by clang),
//! - `units.rs`: the translation units: one, or several with a shared header (linkage, partition),
//! - `c_compiler.rs`: compiling the C parts and the runtime and linking them with the IR into an executable, with the
//!   stack bounds linked in,
//! - `clang.rs`: compiling with clang and reading the frames and calls of the compiled functions.

mod body;
mod c_compiler;
pub mod clang;
pub(crate) mod rt_cache;
mod concurrency;
mod descent;
mod destruction;
mod globals;
mod glue;
mod headers;
mod link_glue;
mod link_repr;
mod mirrors;
mod ownership;
mod probe_main;
pub mod stack_usage;
mod symbols;
mod target;
mod test_main;
mod traces;
mod types;
mod units;
pub mod user_flags;
mod variant_ids;
mod work_list;

use std::collections::{BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;

use crate::datastructures::ir::mir::{self, InstrId};
use crate::datastructures::layout::{DescentScope, MirrorPlan, OwnershipPlan, RootHeaders};
use crate::datastructures::span::Span;
use crate::datastructures::stack::{NeedCheck, StackPlan};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::Typed;
use crate::datastructures::types::ty::TyId;
use crate::passes::hbc::concurrency::shared_types;
use crate::passes::mir_build::{TyCx, viewed_globals};
use crate::passes::report::failures::Failures;
use crate::passes::resolver::Program;
use crate::utils::fx_hash::FxHashMap;

pub use self::target::Target;
pub use self::c_compiler::{Foreign, ForeignBuild, build_with_foreign};
pub(crate) use self::c_compiler::{FRAMES_EXTENSION, compiler_identity, runtime_headers};
pub(crate) use self::body::c_spec;
pub(crate) use self::destruction::{Phase, avail_bit};
pub(crate) use self::link_repr::EMPTY_BUFFER;
pub(crate) use self::ownership::OwnerWalk;
pub(crate) use self::symbols::{AVAIL_PARAM, ORIGINAL_PARAM, UNPACKED_PARAM, c_str, lending_flag};
pub(crate) use self::types::OptRepr;
pub use self::units::{CProgram, CSources, HEADER_FILE, UNITS_VAR, optimizes_across_functions, unit_count};
pub(crate) use self::units::partition;
use self::units::DataDef;

/// What the generated code adds to the program for diagnosing failures at run time.
#[derive(Debug, Clone, Copy)]
pub struct Diagnostics<'s> {
    /// the functions that check the stack when they are entered (`hbc::stack`)
    pub stack: &'s StackPlan,
    /// whether the sites where errors leave functions are recorded in error traces (D227, `traces.rs`)
    pub error_traces: bool,
    /// what the failures of the checks say about their causes
    pub failures: &'s Failures,
}

/// The code generator of the function bodies (`passes::llvm`). [`emit_program_with`] hands it every body the program
/// needs, once, in the order they are found; the functions, glue, data and types its code names it requests from the
/// context, which generates the C parts for them.
pub(crate) trait Bodies<'a> {
    /// Translates `body`.
    fn translate(&mut self, cx: &mut Cx<'a>, body: &'a mir::Body);

    /// Called once every body is translated, before the C parts are assembled: may request type definitions (not
    /// functions or glue).
    fn finish(&mut self, cx: &mut Cx<'a>);
}

/// The C parts of the program whose bodies `backend` translates: the type definitions, the glue, the global data
/// and the entry, with the stack checks and the error traces `diagnostics` asks for. With `probes`, the entry is the
/// C `main` of the test runs of preconditions instead of the program's own, which runs the functions `probes` (by
/// their index) for the inputs on its command line (`probe_main.rs`; every probe is a function of the program with a
/// body and integer parameters only).
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_program_with<'a>(
    program: &'a Program,
    typed: &'a Typed,
    bodies: &'a FxHashMap<DefId, mir::Body>,
    plans: (&'a OwnershipPlan, &'a RootHeaders, &'a MirrorPlan),
    diagnostics: Diagnostics,
    probes: &[DefId],
    backend: &mut impl Bodies<'a>,
) -> CProgram {
    let mut cx = Cx::prepared(program, typed, bodies, plans, diagnostics);
    cx.probes = probes.to_vec();
    let entry = cx.generate(backend);
    backend.finish(&mut cx);
    cx.assemble(entry)
}

/// Whether `body` converts a link to a raw pointer whose target it records (`RtOpKind::Expose`).
fn exposes(body: &mir::Body) -> bool {
    body.blocks.iter().flat_map(|b| &b.statements).any(|st| {
        matches!(&st.kind, mir::StatementKind::Rt(op) if matches!(op.kind, mir::RtOpKind::Expose { .. }))
    })
}

// ------------------------------------------------------------------------------------------------
// CONTEXT
// ------------------------------------------------------------------------------------------------

/// The state of code generation.
pub(crate) struct Cx<'a> {
    pub(crate) program: &'a Program,
    pub(crate) typed: &'a Typed,
    pub(crate) bodies: &'a FxHashMap<DefId, mir::Body>,
    /// the lowering of the ownership checks (`ownership.rs`, `descent.rs`)
    pub(crate) ownership: &'a OwnershipPlan,
    /// header layouts of the heap root types (`headers.rs`)
    pub(crate) headers: &'a RootHeaders,
    /// the back links found through their mirrors (`mirrors.rs`)
    pub(crate) mirrors: &'a MirrorPlan,
    /// the names of the mirror functions emitted so far (`mirrors.rs`)
    pub(crate) mirror_fns: HashSet<String>,
    /// which links are counted and how links are represented (`link_repr.rs`)
    pub(crate) link_repr: link_repr::LinkRepr,
    /// whether the program converts links to raw pointers in code that remains (`RtOpKind::Expose`): only then
    /// can a link created from a raw pointer find a root, and frames leave the registry of exposed objects
    pub(crate) exposes: bool,
    /// whether the generated code uses the helper `oof_mklink` (see [`Cx::new_link`])
    uses_mklink: bool,
    /// the functions that check the stack when they are entered, with where the check is reported (`hbc::stack`)
    pub(crate) stack_checks: HashMap<DefId, Span>,
    /// the calls that check the stack before they enter a recursion bounded by the input, by caller and block, each
    /// with the index of its recursion and the number of the recursion's functions (`hbc::stack`)
    pub(crate) stack_needs: HashMap<(DefId, u32), (usize, usize, NeedCheck)>,
    /// what the failures of the checks say about their causes
    pub(crate) failures: Failures,
    /// the sites of error traces (`traces.rs`)
    pub(crate) traces: traces::TraceSites,
    /// the mutable globals a view may be held on, rooted (`globals.rs`, [`viewed_globals`])
    pub(crate) viewed_globals: BTreeSet<DefId>,
    /// whether a frozen check (`F`) remains: the destruction walks then freeze the roots they enter
    /// (`destruction.rs`, [`Cx::freeze`], [`Cx::freeze_span`])
    pub(crate) freezes: bool,
    /// the registrations of the views that guards hold of parts of storage roots: if there are any, writes and exclusive
    /// views are checked with the part they concern
    pub(crate) part_views: HashSet<InstrId>,
    /// the functions a probe executable runs (`probe_main.rs`); empty when generating the program itself
    probes: Vec<DefId>,

    /// forward declarations of struct tags
    fwd: String,
    fwd_done: HashSet<String>,
    /// complete type definitions in dependency order
    defs: String,
    defined: HashSet<String>,
    in_progress: HashSet<String>,
    /// types used behind pointers whose definitions are still to be emitted
    pending_types: Vec<TyId>,
    /// value and error types of fallible results used in function pointer types whose definitions are still to be
    /// emitted
    pending_fallible: Vec<(TyId, TyId)>,

    /// prototypes and definitions of the glue functions
    glue_protos: String,
    glue_defs: Vec<String>,
    glue_names: HashMap<TyId, String>,
    glue_queue: Vec<TyId>,
    phase_names: HashMap<(destruction::Phase, TyId), String>,
    phase_queue: Vec<(destruction::Phase, TyId)>,
    /// whether a type is recursive, and the work items emitted so far (`work_list.rs`)
    recursive: HashMap<TyId, bool>,
    work_items: HashSet<String>,
    /// the family whose recursive step is being generated (`work_list.rs`)
    step_of: Option<work_list::StepOf>,
    /// the chain type whose descent step is being generated: the step follows the next object in a loop instead of
    /// deferring it (`descent.rs`)
    chain_step: Option<TyId>,
    /// ownership glue (`ownership.rs`)
    pub(crate) owner_walk_names: HashMap<(ownership::OwnerWalk, TyId), String>,
    pub(crate) owner_walk_queue: Vec<(ownership::OwnerWalk, TyId)>,
    /// descent glue (`descent.rs`) and the scopes it has been requested for
    pub(crate) descent_scopes: Vec<DescentScope>,
    pub(crate) descent_names: HashMap<descent::DescentGlue, String>,
    pub(crate) descent_queue: Vec<descent::DescentGlue>,
    /// retain glue (`link_glue.rs`)
    retain_names: HashMap<TyId, String>,
    retain_queue: Vec<TyId>,
    /// the glue that counts the links of a value into a root (`link_glue.rs`)
    own_links_done: HashSet<TyId>,
    own_links_queue: Vec<TyId>,
    /// isolation glue (`concurrency.rs`)
    iso_names: HashMap<TyId, String>,
    iso_queue: Vec<TyId>,
    /// the lifted functions whose context environment has been emitted (`concurrency.rs`)
    ctx_done: HashSet<DefId>,
    /// the types whose roots need atomic bookkeeping (`concurrency.rs`)
    shared: HashSet<TyId>,

    /// prototypes of functions (oof functions with bodies, called externs)
    fn_protos: String,
    protos_done: HashSet<DefId>,
    /// the functions with a body that the generated code names (`Cx::fn_name`), which must be emitted
    referenced: HashSet<DefId>,
    /// the functions with a body emitted so far
    emitted: HashSet<DefId>,

    /// the global data: globals, sites, string literals, tables (`units.rs`)
    data: Vec<DataDef>,
    sites: HashMap<InstrId, String>,
    /// the functions whose stack-check site is defined
    stack_sites: HashSet<DefId>,
    strings: HashMap<Vec<u8>, String>,
    /// whether the tables of variant names have been emitted, indexed by whether the names are qualified: the names
    /// alone (`oof_error_ids`, `V`), the qualified names (`oof_error_names`, `Enum::V`)
    error_names_done: [bool; 2],
}

impl<'a> Cx<'a> {
    /// A context ready to generate the program: the representation of links decided, the stack checks and error
    /// traces set up as `diagnostics` asks. The interpreter uses one for the layouts of values (`crate::interpreter`).
    pub(crate) fn prepared(
        program: &'a Program,
        typed: &'a Typed,
        bodies: &'a FxHashMap<DefId, mir::Body>,
        (ownership, headers, mirrors): (&'a OwnershipPlan, &'a RootHeaders, &'a MirrorPlan),
        diagnostics: Diagnostics,
    ) -> Cx<'a> {
        let link_repr = link_repr::decide(&mut Cx::new(program, typed, bodies, ownership, headers, mirrors));
        let mut cx = Cx::new(program, typed, bodies, ownership, headers, mirrors);
        cx.link_repr = link_repr;
        cx.stack_checks = diagnostics.stack.checks.iter().map(|c| (c.func, c.span)).collect();
        let plan = diagnostics.stack;
        let need = |(k, c): (usize, &NeedCheck)| ((c.caller, c.block), (k, plan.measured[k].funcs.len(), c.clone()));
        cx.stack_needs = plan.need_checks().map(need).collect();
        for (k, m) in plan.measured.iter().enumerate() {
            cx.define_data(stack_usage::default_need_budget(k, m.funcs.len()));
            m.entries.iter().for_each(|check| cx.define_stack_need_site(check));
        }
        cx.traces.enabled = diagnostics.error_traces;
        cx.failures = diagnostics.failures.clone();
        cx
    }

    fn new(
        program: &'a Program,
        typed: &'a Typed,
        bodies: &'a FxHashMap<DefId, mir::Body>,
        ownership: &'a OwnershipPlan,
        headers: &'a RootHeaders,
        mirrors: &'a MirrorPlan,
    ) -> Cx<'a> {
        Cx {
            program,
            typed,
            bodies,
            ownership,
            headers,
            mirrors,
            mirror_fns: HashSet::new(),
            link_repr: link_repr::LinkRepr::all_counted(headers.metadata()),
            exposes: bodies.values().any(exposes),
            uses_mklink: false,
            stack_checks: HashMap::new(),
            failures: Failures::default(),
            traces: traces::TraceSites::default(),
            viewed_globals: viewed_globals(typed, bodies.values()),
            freezes: bodies.values().any(mir::Body::has_frozen_checks),
            part_views: bodies.values().flat_map(mir::Body::guard_views).collect(),
            probes: Vec::new(),
            fwd: String::new(),
            fwd_done: HashSet::new(),
            defs: String::new(),
            defined: HashSet::new(),
            in_progress: HashSet::new(),
            pending_types: Vec::new(),
            pending_fallible: Vec::new(),
            glue_protos: String::new(),
            glue_defs: Vec::new(),
            glue_names: HashMap::new(),
            glue_queue: Vec::new(),
            phase_names: HashMap::new(),
            phase_queue: Vec::new(),
            recursive: HashMap::new(),
            work_items: HashSet::new(),
            step_of: None,
            chain_step: None,
            owner_walk_names: HashMap::new(),
            owner_walk_queue: Vec::new(),
            descent_scopes: Vec::new(),
            descent_names: HashMap::new(),
            descent_queue: Vec::new(),
            retain_names: HashMap::new(),
            retain_queue: Vec::new(),
            own_links_done: HashSet::new(),
            own_links_queue: Vec::new(),
            iso_names: HashMap::new(),
            iso_queue: Vec::new(),
            ctx_done: HashSet::new(),
            shared: HashSet::new(),
            fn_protos: String::new(),
            protos_done: HashSet::new(),
            referenced: HashSet::new(),
            emitted: HashSet::new(),
            data: Vec::new(),
            sites: HashMap::new(),
            stack_sites: HashSet::new(),
            stack_needs: HashMap::new(),
            strings: HashMap::new(),
            error_names_done: [false; 2],
        }
    }

    /// Type queries shared with MIR construction.
    pub(crate) fn tcx(&self) -> TyCx<'a> {
        TyCx::new(self.program, self.typed)
    }

    /// Has `backend` translate the functions of the program (its own, the library functions and instances they
    /// name) and generates the glue they request and the entry part, which it returns.
    fn generate(&mut self, backend: &mut impl Bodies<'a>) -> String {
        self.shared = shared_types(&self.tcx(), self.bodies);
        let mut owners: Vec<DefId> = self.bodies.keys().copied().collect();
        owners.sort();
        // constant globals need no initializer function
        owners.retain(|d| self.is_fn_def(*d) && !self.typed.static_consts.contains_key(d));
        // the program's own functions are emitted; library functions and instances only where they are named
        owners.retain(|d| !self.prunable(*d));

        self.translate(owners, backend);
        let mut entry = self.globals_and_lifecycle();
        // glue may define more types, request more glue and name more functions
        self.emit_pending(backend);

        // a program built for testing may have no `main`
        let has_main = self.typed.main.is_some() || !self.typed.tests.is_empty();
        if has_main || !self.probes.is_empty() {
            let hooks = self.entry_hooks_in_use();
            let main = match self.probes.is_empty() {
                true => self.program_main(&hooks),
                false => self.probe_main(&hooks),
            };
            entry.push_str(&main);
            // the hooks and what they call
            self.emit_pending(backend);
        }
        entry
    }

    /// The C program of the generated parts and the entry `entry`, with the type definitions requested since then.
    fn assemble(&mut self, mut entry: String) -> CProgram {
        self.drain();
        assert!(self.referenced.is_subset(&self.emitted), "a function named after the bodies were translated");
        entry.push_str(&self.trace_table());

        let mut runtime = String::new();
        // count updates look at the pin of pinned windows (`hbc::pins`) only in programs that have windows
        if self.bodies.values().any(|b| !b.pinned.is_empty()) {
            runtime.push_str("#define OOFRT_PINS 1\n");
        }
        runtime.push_str("#include \"oofrt.h\"\n\n");
        let mut helpers = PRELUDE.to_string();
        if self.uses_mklink {
            helpers.push_str(MKLINK);
        }
        let declarations = format!(
            "\n/* forward declarations */\n{}\n/* types */\n{}\n/* glue */\n{}\n/* functions */\n{}",
            self.fwd, self.defs, self.glue_protos, self.fn_protos
        );
        let functions = std::mem::take(&mut self.glue_defs);
        CProgram { runtime, helpers, declarations, data: std::mem::take(&mut self.data), functions, entry }
    }

    /// Generates pending glue and type definitions and has `backend` translate the functions they name, until
    /// nothing is left.
    fn emit_pending(&mut self, backend: &mut impl Bodies<'a>) {
        loop {
            self.drain();
            if !self.translate_referenced(backend) {
                break;
            }
        }
    }

    /// Adds the definition of a glue function (or another function the generated code needs) to the program.
    pub(crate) fn define_glue(&mut self, definition: String) {
        self.glue_defs.push(definition + "\n");
    }

    /// Whether `func` checks the stack before a call that enters a recursion bounded by the input.
    pub(crate) fn checks_stack_before_calls(&self, func: DefId) -> bool {
        self.stack_needs.keys().any(|(caller, _)| *caller == func)
    }

    /// Adds the definition of a global object to the program.
    pub(crate) fn define_data(&mut self, data: DataDef) {
        self.data.push(data);
    }

    /// Whether the function `def` is emitted only if the generated code names it: a function of liboof or an
    /// instance of a generic function (keeps programs small; a bare-metal target links only what it uses), except
    /// the exported runtime functions (`@export`), which C calls by their symbols.
    fn prunable(&self, def: DefId) -> bool {
        let exported = self.typed.fns.get(&def).is_some_and(|s| s.export.is_some());
        let library = (def.0 as usize) >= self.program.defs.len() || self.program.module(self.program.def(def).module).is_library();
        library && !exported
    }

    /// Has `backend` translate the bodies of `defs` (those not translated yet) and declares them in C, so that the C
    /// parts may call them.
    fn translate(&mut self, defs: Vec<DefId>, backend: &mut impl Bodies<'a>) {
        let bodies = self.bodies;
        for def in defs {
            if !self.emitted.insert(def) {
                continue;
            }
            let body = &bodies[&def];
            if self.protos_done.insert(def) {
                let proto = self.body_prototype(body);
                let _ = writeln!(self.fn_protos, "{proto};");
            }
            backend.translate(self, body);
        }
    }

    /// Has `backend` translate the functions named so far but not translated yet, until all named ones are; whether
    /// there were any.
    fn translate_referenced(&mut self, backend: &mut impl Bodies<'a>) -> bool {
        let mut any = false;
        loop {
            let mut pending: Vec<DefId> = self.referenced.difference(&self.emitted).copied().collect();
            if pending.is_empty() {
                return any;
            }
            pending.sort();
            any = true;
            self.translate(pending, backend);
        }
    }

    /// Emits pending glue and type definitions until nothing is left.
    fn drain(&mut self) {
        loop {
            if let Some((phase, ty)) = self.phase_queue.pop() {
                self.gen_phase_glue(phase, ty);
                continue;
            }
            if let Some((walk, ty)) = self.owner_walk_queue.pop() {
                self.gen_owner_walk_glue(walk, ty);
                continue;
            }
            if let Some(glue) = self.descent_queue.pop() {
                self.gen_descent_glue(glue);
                continue;
            }
            if let Some(ty) = self.retain_queue.pop() {
                self.gen_retain_glue(ty);
                continue;
            }
            if let Some(ty) = self.own_links_queue.pop() {
                self.gen_own_links_glue(ty);
                continue;
            }
            if let Some(ty) = self.iso_queue.pop() {
                self.gen_isolation_glue(ty);
                continue;
            }
            if let Some(ty) = self.glue_queue.pop() {
                self.gen_glue(ty);
                continue;
            }
            if let Some(ty) = self.pending_types.pop() {
                self.cty(ty);
                continue;
            }
            if let Some((value, error)) = self.pending_fallible.pop() {
                self.fallible_cty(value, error, true);
                continue;
            }
            break;
        }
    }
}

/// The helper of the C parts for null-safe header access.
const PRELUDE: &str = r#"static inline oofrt_header *oof_hdr(void *p, unsigned words) {
    return p ? oofrt_header_at(p, words) : NULL;
}
"#;

/// The construction of links that carry their root, emitted if the generated code builds one ([`Cx::new_link`]).
const MKLINK: &str =
    "static inline oofrt_link oof_mklink(void *ptr, oofrt_header *root) { oofrt_link l = {ptr, root}; return l; }\n";
