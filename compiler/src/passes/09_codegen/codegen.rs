//! C code generation (pass 9): translates MIR bodies into C11 code that is compiled together with the runtime
//! `oofrt` (`src/runtime/`), in one translation unit or, for a large program, in several (`units.rs`).
//!
//! **Input:** the program, its types and the MIR bodies after hybrid borrow checking (pass 7): the runtime
//! operations that remain, the decisions recorded in the bodies (`Body::uncounted_roots`: locals that need
//! no header; `Body::uncounted_links`: link holders whose links are not counted), the header layouts of the heap
//! root types ([`RootHeaders`]) and the lowering of the ownership checks ([`OwnershipPlan`]).
//!
//! **Output:** the C code in parts ([`emit_program`], [`CProgram`]), which a build turns into one or several
//! translation units ([`CProgram::sources`]), or the C source of one unit ([`emit_c`]); [`build_executable`] compiles
//! it with the system C compiler.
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
//! together with a full header (`struct { oofrt_frame_header h; T v; } _N_r`), so that links to them can be
//! counted like links into heap roots (book: `hbc/runtime-checks.md`, "Metadata").
//!
//! **Phases** (see `Cx::run`): the program's own functions (prototype and body), globals and their
//! initialization; then the glue functions and type definitions requested on the way (`Cx::drain`) and the library
//! functions and generic instances the emitted code names, until nothing is pending; then `main`. Library functions
//! that nothing names are not emitted. The sections go into a [`CProgram`] (declarations, data, functions, entry).
//!
//! **Files:**
//! - `body.rs`: C code of MIR bodies, with the sub-modules in `body/`: `places`, `operands`, `rvalues`,
//!   `arith`, `runtime_ops`, `terminators` and `intrinsics`,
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
//! - `stack_usage.rs`: the stack bounds of the generated code (frame sizes and calls reported by the C compiler),
//! - `units.rs`: the translation units: one, or several with a shared header (linkage, partition),
//! - `c_compiler.rs`: compiling the C code and the runtime into an executable, with the stack bounds linked in.

mod body;
mod c_compiler;
mod rt_cache;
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
mod test_main;
mod traces;
mod types;
mod units;
mod variant_ids;
mod work_list;

use std::collections::{BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;

use crate::datastructures::ir::mir::{self, InstrId};
use crate::datastructures::layout::{DescentScope, MirrorPlan, OwnershipPlan, RootHeaders};
use crate::datastructures::span::Span;
use crate::datastructures::stack::{NeedCheck, StackPlan};
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::sigs::Typed;
use crate::datastructures::types::ty::TyId;
use crate::passes::hbc::concurrency::shared_types;
use crate::passes::mir_build::{TyCx, viewed_globals};
use crate::passes::resolver::Program;
use crate::utils::fx_hash::FxHashMap;

pub use self::c_compiler::{
    Foreign, ForeignBuild, OOFRT_C, OOFRT_H, build_executable, build_executable_with, build_with_foreign,
    build_with_stack_bounds, reports_frame_sizes,
};
pub(crate) use self::body::c_spec;
pub(crate) use self::destruction::{Phase, avail_bit};
pub(crate) use self::link_repr::EMPTY_BUFFER;
pub(crate) use self::ownership::OwnerWalk;
pub(crate) use self::symbols::{AVAIL_PARAM, ORIGINAL_PARAM, UNPACKED_PARAM, c_str, lending_flag};
pub(crate) use self::types::OptRepr;
pub use self::units::{CProgram, CSources, UNITS_VAR, optimizes_across_functions, unit_count};
pub(crate) use self::units::partition;
pub(crate) use self::units::CFunction;
use self::units::DataDef;

/// Generates one C11 translation unit for the program, with the ownership checks lowered as `ownership` says,
/// the heap roots laid out as `headers` says and the back links of `mirrors` found through their mirrors.
pub fn emit_c(
    program: &Program,
    typed: &Typed,
    bodies: &FxHashMap<DefId, mir::Body>,
    ownership: &OwnershipPlan,
    headers: &RootHeaders,
    mirrors: &MirrorPlan,
) -> String {
    let diagnostics = Diagnostics { stack: &StackPlan::default(), error_traces: false };
    emit_program(program, typed, bodies, ownership, headers, mirrors, diagnostics).single_unit()
}

/// What the generated code adds to the program for diagnosing failures at run time.
#[derive(Debug, Clone, Copy)]
pub struct Diagnostics<'s> {
    /// the functions that check the stack when they are entered (`hbc::stack`)
    pub stack: &'s StackPlan,
    /// whether the sites where errors leave functions are recorded in error traces (D227, `traces.rs`)
    pub error_traces: bool,
}

/// The C code of the program in parts, to be put into one or several translation units ([`CProgram::sources`]); like
/// [`emit_c`], with the stack checks and the error traces `diagnostics` asks for.
pub fn emit_program(
    program: &Program,
    typed: &Typed,
    bodies: &FxHashMap<DefId, mir::Body>,
    ownership: &OwnershipPlan,
    headers: &RootHeaders,
    mirrors: &MirrorPlan,
    diagnostics: Diagnostics,
) -> CProgram {
    emit_program_with(program, typed, bodies, ownership, headers, mirrors, diagnostics, |_, _| ()).0
}

/// Like [`emit_program`], where another code generator (`passes::llvm`) translates the bodies as well: `backend` runs
/// on the context after the C code of all functions has been generated (it is given them), before the C program is
/// assembled, so that the glue, data and type definitions it requests become part of it.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_program_with<'a, R>(
    program: &'a Program,
    typed: &'a Typed,
    bodies: &'a FxHashMap<DefId, mir::Body>,
    ownership: &'a OwnershipPlan,
    headers: &'a RootHeaders,
    mirrors: &'a MirrorPlan,
    diagnostics: Diagnostics,
    backend: impl FnOnce(&mut Cx<'a>, &[CFunction]) -> R,
) -> (CProgram, R) {
    let mut cx = Cx::prepared(program, typed, bodies, (ownership, headers, mirrors), diagnostics);
    let generated = cx.generate();
    let result = backend(&mut cx, &generated.functions);
    (cx.assemble(generated), result)
}

/// The C code (one unit) of a probe executable: the program with the C `main` of the test runs of preconditions
/// instead of its own, which runs the functions `probes` (by their index) for the inputs on its command line
/// (`probe_main.rs`). Every probe is a function of the program with a body and integer parameters only.
pub fn emit_probe_c(
    program: &Program,
    typed: &Typed,
    bodies: &FxHashMap<DefId, mir::Body>,
    plans: (&OwnershipPlan, &RootHeaders, &MirrorPlan),
    stack: &StackPlan,
    probes: &[DefId],
) -> String {
    let diagnostics = Diagnostics { stack, error_traces: false };
    let mut cx = Cx::prepared(program, typed, bodies, plans, diagnostics);
    cx.probes = probes.to_vec();
    let generated = cx.generate();
    cx.assemble(generated).single_unit()
}

/// Whether `body` converts a link to a raw pointer whose target it records (`RtOpKind::Expose`).
fn exposes(body: &mir::Body) -> bool {
    body.blocks.iter().flat_map(|b| &b.statements).any(|st| {
        matches!(&st.kind, mir::StatementKind::Rt(op) if matches!(op.kind, mir::RtOpKind::Expose { .. }))
    })
}

/// The functions and the entry part of a program, generated but not assembled into a [`CProgram`] yet
/// ([`Cx::generate`]).
pub(crate) struct Generated {
    pub(crate) functions: Vec<CFunction>,
    entry: String,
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
    /// the sites of error traces (`traces.rs`)
    pub(crate) traces: traces::TraceSites,
    /// the mutable globals a view may be held on, rooted (`globals.rs`, [`viewed_globals`])
    pub(crate) viewed_globals: BTreeSet<DefId>,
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

    line_cache: HashMap<ModuleId, Vec<usize>>,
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
            traces: traces::TraceSites::default(),
            viewed_globals: viewed_globals(typed, bodies.values()),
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
            line_cache: HashMap::new(),
        }
    }

    /// Type queries shared with MIR construction.
    pub(crate) fn tcx(&self) -> TyCx<'a> {
        TyCx::new(self.program, self.typed)
    }

    /// Generates the functions of the program (its own, the library functions and instances they name, the glue
    /// they request) and its entry part. Another backend may generate code for the same bodies between this and
    /// [`Cx::assemble`] (`passes::llvm`), requesting more glue, data and type definitions.
    pub(crate) fn generate(&mut self) -> Generated {
        self.shared = shared_types(&self.tcx(), self.bodies);
        let mut owners: Vec<DefId> = self.bodies.keys().copied().collect();
        owners.sort();
        // constant globals need no initializer function
        owners.retain(|d| self.is_fn_def(*d) && !self.typed.static_consts.contains_key(d));
        // the program's own functions are emitted; library functions and instances only where they are named
        owners.retain(|d| !self.prunable(*d));

        let mut functions = Vec::new();
        self.emit_functions(owners, &mut functions);
        let mut entry = self.globals_and_lifecycle();
        // glue may define more types, request more glue and name more functions
        self.emit_pending(&mut functions);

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
            self.emit_pending(&mut functions);
        }
        Generated { functions, entry }
    }

    /// The C program of the generated parts, with the glue and type definitions requested since then.
    pub(crate) fn assemble(&mut self, generated: Generated) -> CProgram {
        let Generated { mut functions, mut entry } = generated;
        self.emit_pending(&mut functions);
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
        let mut glue: Vec<CFunction> = self.glue_defs.drain(..).map(CFunction::glue).collect();
        glue.append(&mut functions);
        CProgram { runtime, helpers, declarations, data: std::mem::take(&mut self.data), functions: glue, entry }
    }

    /// Emits pending glue and type definitions and the functions they name into `functions`, until nothing is left.
    fn emit_pending(&mut self, functions: &mut Vec<CFunction>) {
        loop {
            self.drain();
            if !self.emit_referenced(functions) {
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
    /// instance of a generic function (keeps programs small; a bare-metal target links only what it uses).
    fn prunable(&self, def: DefId) -> bool {
        (def.0 as usize) >= self.program.defs.len() || self.program.module(self.program.def(def).module).is_library()
    }

    /// Emits the prototypes and bodies of `defs` (those not emitted yet) into `out`. A prototype goes to the
    /// prototype section, so that bodies may call each other in any order (and live in different units).
    fn emit_functions(&mut self, defs: Vec<DefId>, out: &mut Vec<CFunction>) {
        for def in defs {
            if !self.emitted.insert(def) {
                continue;
            }
            let body = &self.bodies[&def];
            if self.protos_done.insert(def) {
                let proto = self.body_prototype(body);
                let _ = writeln!(self.fn_protos, "{proto};");
            }
            let mut text = self.gen_body(body);
            text.push('\n');
            out.push(CFunction { body: Some(def), text });
        }
    }

    /// Emits the functions named so far but not emitted yet, until all named ones are; whether there were any.
    fn emit_referenced(&mut self, out: &mut Vec<CFunction>) -> bool {
        let mut any = false;
        loop {
            let mut pending: Vec<DefId> = self.referenced.difference(&self.emitted).copied().collect();
            if pending.is_empty() {
                return any;
            }
            pending.sort();
            any = true;
            self.emit_functions(pending, out);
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

/// Helpers used by the generated code: null-safe header access and saturating float to integer conversions (`as`
/// casts).
const PRELUDE: &str = r#"static inline oofrt_header *oof_hdr(void *p, unsigned words) {
    return p ? oofrt_header_at(p, words) : NULL;
}
#define OOF_SAT(name, T, MIN, MAX) \
    static inline T oof_sat_##name(double x) { \
        if (x != x) return 0; \
        if (x <= (double)(MIN)) return (MIN); \
        if (x >= (double)(MAX)) return (MAX); \
        return (T)x; \
    }
OOF_SAT(u8, uint8_t, 0, UINT8_MAX)
OOF_SAT(u16, uint16_t, 0, UINT16_MAX)
OOF_SAT(u32, uint32_t, 0, UINT32_MAX)
OOF_SAT(u64, uint64_t, 0, UINT64_MAX)
OOF_SAT(usize, uint64_t, 0, UINT64_MAX)
OOF_SAT(i8, int8_t, INT8_MIN, INT8_MAX)
OOF_SAT(i16, int16_t, INT16_MIN, INT16_MAX)
OOF_SAT(i32, int32_t, INT32_MIN, INT32_MAX)
OOF_SAT(i64, int64_t, INT64_MIN, INT64_MAX)
OOF_SAT(isize, int64_t, INT64_MIN, INT64_MAX)
"#;

/// The construction of links that carry their root, emitted if the generated code builds one ([`Cx::new_link`]).
const MKLINK: &str =
    "static inline oofrt_link oof_mklink(void *ptr, oofrt_header *root) { oofrt_link l = {ptr, root}; return l; }\n";
