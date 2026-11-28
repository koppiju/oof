//! C code generation (pass 9): translates MIR bodies into one C11 translation unit that is compiled together
//! with the runtime `oofrt` (`src/runtime/`).
//!
//! **Input:** the program, its types and the MIR bodies after hybrid borrow checking (pass 7): the runtime
//! operations that remain, the decisions recorded in the bodies (`Body::uncounted_roots`: locals that need
//! no header; `Body::uncounted_links`: link holders whose links are not counted), and the header layouts of the heap
//! root types ([`RootHeaders`]).
//!
//! **Output:** the C source ([`emit_c`]); [`build_executable`] compiles it with the system C compiler.
//!
//! Representation of oof values in C:
//!
//! | oof type | C type |
//! |---|---|
//! | `u8`..`u64`, `i8`..`i64`, `usize`, `isize` | `<stdint.h>` types (pointer-sized integers are 64 bit) |
//! | `bool` / `char` | `bool` / `uint8_t` |
//! | `f32` / `f64` | `float` / `double` |
//! | `u0`, never | erased: no locals, fields or parameters; functions returning it are `void` |
//! | struct `S` | `struct oof_S_<def>` (fields `f<index>`) |
//! | enum `E` | `struct oof_E_<def> { tag; union { struct {..} v<variant>; } u; }` |
//! | error set | `uint32_t`: the number of the error id (`ErrorIds::code`, 1-based) |
//! | result of a fallible call (`Fallible`) | `struct oof_F_<value ty> { uint32_t err; T val; }` (`err` 0 = success) |
//! | `[T; N]` | `struct oof_T_<ty> { T a[N]; }` (assignable) |
//! | `*T` | `T*` pointing to the payload of an `oofrt_alloc`ed root (in front: the header `T` needs) |
//! | `&T` | `oofrt_link { ptr, root }` |
//! | `[]T` | `struct oof_slice_<elem> { T* ptr; oofrt_header* root; uint64_t len; }` |
//! | `[T]` | `oofrt_buffer` |
//! | `Promise[T]` | `oofrt_task *` (the context's thread; its value is stored in the context's environment) |
//! | `smu T` (target of `&smu T`, `*smu T`) | like `T` (the lock is in the header of the root) |
//! | `#T` | `T*` |
//! | function types | `typedef R (*oof_T_<ty>)(..)` |
//! | `?*T`, `?&T`, `?[]T`, `?fn` | the inner representation, `NULL` pointer = `none` |
//! | other `?T` | `struct oof_T_<ty> { bool some; T val; }` |
//!
//! Locals that are the root of a place that is linked (or inspected by a runtime operation) are stored
//! together with a full header (`struct { oofrt_frame_header h; T v; } _N_r`), so that links to them can be
//! counted like links into heap roots (book: `hbc/runtime-checks.md`, "Metadata").
//!
//! **Phases** (see `Cx::run`): prototypes of all functions, function bodies, globals and their initialization,
//! `main`; then the glue functions and type definitions requested on the way are emitted until none is pending
//! (`Cx::drain`). The output sections are concatenated in dependency order.
//!
//! **Files:**
//! - `body.rs`: C code of MIR bodies, with the sub-modules in `body/`: `places`, `operands`, `rvalues`,
//!   `arith`, `runtime_ops`, `terminators` and `intrinsics`,
//! - `types.rs`: C types and type definitions,
//! - `destruction.rs`: destroy glue and the glue of the destruction-group phases,
//! - `headers.rs`: header expressions and allocation functions of heap roots, by root type,
//! - `ownership.rs`: ownership glue (`o`, `O`) for both representations of the ownership forest,
//! - `link_glue.rs`: retain glue for copies of values whose links depend on the variant held (enum payloads),
//! - `concurrency.rs`: atomic bookkeeping (shared types), context environments, isolation glue,
//! - `glue.rs`: the traversal of the parts of a value shared by the glue functions,
//! - `symbols.rs`: function names and prototypes, string literals, instrumentation sites, source locations,
//! - `c_compiler.rs`: compiling the C code and the runtime into an executable.

mod body;
mod c_compiler;
mod concurrency;
mod destruction;
mod glue;
mod headers;
mod link_glue;
mod ownership;
mod symbols;
mod types;

use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;

use crate::datastructures::instrumentation::OwnershipRepr;
use crate::datastructures::ir::mir::{self, InstrId};
use crate::datastructures::layout::RootHeaders;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::sigs::Typed;
use crate::datastructures::types::ty::TyId;
use crate::passes::mir_build::TyCx;
use crate::passes::resolver::Program;

pub use self::c_compiler::{OOFRT_C, OOFRT_H, build_executable, build_executable_with};
pub(crate) use self::symbols::c_str;

/// Generates one C11 translation unit for the program, with the ownership forest represented as `repr` and the
/// heap roots laid out as `headers` says.
pub fn emit_c(
    program: &Program,
    typed: &Typed,
    bodies: &HashMap<DefId, mir::Body>,
    repr: OwnershipRepr,
    headers: &RootHeaders,
) -> String {
    let mut cx = Cx::new(program, typed, bodies, repr, headers);
    cx.run()
}

// ------------------------------------------------------------------------------------------------
// CONTEXT
// ------------------------------------------------------------------------------------------------

/// The state of code generation.
pub(crate) struct Cx<'a> {
    pub(crate) program: &'a Program,
    pub(crate) typed: &'a Typed,
    pub(crate) bodies: &'a HashMap<DefId, mir::Body>,
    /// runtime representation of the ownership forest (`ownership.rs`)
    pub(crate) ownership_repr: OwnershipRepr,
    /// header layouts of the heap root types (`headers.rs`)
    pub(crate) headers: &'a RootHeaders,

    /// forward declarations of struct tags
    fwd: String,
    fwd_done: HashSet<String>,
    /// complete type definitions in dependency order
    defs: String,
    defined: HashSet<String>,
    in_progress: HashSet<String>,
    /// types used behind pointers whose definitions are still to be emitted
    pending_types: Vec<TyId>,
    /// value types of fallible results used in function pointer types whose definitions are still to be emitted
    pending_fallible: Vec<TyId>,

    /// destroy glue
    glue_protos: String,
    glue_bodies: String,
    glue_names: HashMap<TyId, String>,
    glue_queue: Vec<TyId>,
    phase_names: HashMap<(destruction::Phase, TyId), String>,
    phase_queue: Vec<(destruction::Phase, TyId)>,
    /// ownership glue (`ownership.rs`)
    pub(crate) owner_walk_names: HashMap<(ownership::OwnerWalk, TyId), String>,
    pub(crate) owner_walk_queue: Vec<(ownership::OwnerWalk, TyId)>,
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

    /// global variables
    globals: String,

    /// prototypes of functions (oof functions with bodies, called externs)
    fn_protos: String,
    protos_done: HashSet<DefId>,

    /// sites and string literals
    statics: String,
    sites: HashMap<InstrId, String>,
    strings: HashMap<Vec<u8>, String>,
    /// whether the table of error id names (`oof_error_names`) has been emitted
    error_names_done: bool,

    line_cache: HashMap<ModuleId, Vec<usize>>,
}

impl<'a> Cx<'a> {
    fn new(
        program: &'a Program,
        typed: &'a Typed,
        bodies: &'a HashMap<DefId, mir::Body>,
        ownership_repr: OwnershipRepr,
        headers: &'a RootHeaders,
    ) -> Cx<'a> {
        Cx {
            program,
            typed,
            bodies,
            ownership_repr,
            headers,
            fwd: String::new(),
            fwd_done: HashSet::new(),
            defs: String::new(),
            defined: HashSet::new(),
            in_progress: HashSet::new(),
            pending_types: Vec::new(),
            pending_fallible: Vec::new(),
            glue_protos: String::new(),
            glue_bodies: String::new(),
            glue_names: HashMap::new(),
            glue_queue: Vec::new(),
            phase_names: HashMap::new(),
            phase_queue: Vec::new(),
            owner_walk_names: HashMap::new(),
            owner_walk_queue: Vec::new(),
            retain_names: HashMap::new(),
            retain_queue: Vec::new(),
            iso_names: HashMap::new(),
            iso_queue: Vec::new(),
            ctx_done: HashSet::new(),
            shared: HashSet::new(),
            globals: String::new(),
            fn_protos: String::new(),
            protos_done: HashSet::new(),
            statics: String::new(),
            sites: HashMap::new(),
            strings: HashMap::new(),
            error_names_done: false,
            line_cache: HashMap::new(),
        }
    }

    /// Type queries shared with MIR construction.
    pub(crate) fn tcx(&self) -> TyCx<'a> {
        TyCx { program: self.program, typed: self.typed }
    }

    /// Generates the translation unit.
    fn run(&mut self) -> String {
        self.shared = concurrency::shared_types(self);
        let mut owners: Vec<DefId> = self.bodies.keys().copied().collect();
        owners.sort();
        // constant globals need no initializer function
        owners.retain(|d| self.is_fn_def(*d) && !self.typed.static_consts.contains_key(d));

        // prototypes first, so that bodies can call each other in any order
        for def in &owners {
            let proto = self.body_prototype(&self.bodies[def]);
            let _ = writeln!(self.fn_protos, "{proto};");
            self.protos_done.insert(*def);
        }

        let mut functions = String::new();
        for def in &owners {
            let body = &self.bodies[def];
            let code = self.gen_body(body);
            functions.push_str(&code);
            functions.push('\n');
        }

        // globals: constants are emitted as C constants (which the C compiler folds into their uses); the others
        // are initialized by their initializer bodies (if present) before `main`, in the initialization order
        let mut statics: Vec<DefId> = self.typed.statics.keys().copied().collect();
        statics.sort();
        for def in statics {
            self.declare_global(def);
        }
        let mut init = String::from("static void oof_init_globals(void) {\n");
        for def in self.typed.init_order.clone() {
            let ty = self.typed.statics[&def].0;
            if self.typed.static_consts.contains_key(&def) || !self.bodies.contains_key(&def) {
                continue;
            }
            let f = self.fn_name(def);
            if self.is_zst(ty) {
                let _ = writeln!(init, "    {f}();");
            } else {
                let field = if self.typed.smu_statics.contains(&def) { ".v" } else { "" };
                let _ = writeln!(init, "    oof_g_{}{field} = {f}();", def.0);
            }
        }
        init.push_str("}\n\n");
        functions.push_str(&init);
        functions.push_str(&self.drop_globals());

        let mut main = String::new();
        if let Some(m) = self.typed.main {
            let name = self.fn_name(m);
            let returns_value = match self.bodies.get(&m) {
                Some(b) => !self.is_zst(b.local(mir::RETURN_PLACE).ty),
                None => self.typed.fns.get(&m).map(|s| !self.is_zst(s.result)).unwrap_or(false),
            };
            if returns_value {
                let _ = writeln!(
                    main,
                    "int main(void) {{\n    oof_init_globals();\n    int status = (int){name}();\n    oof_drop_globals();\n    return status;\n}}"
                );
            } else {
                let _ = writeln!(
                    main,
                    "int main(void) {{\n    oof_init_globals();\n    {name}();\n    oof_drop_globals();\n    return 0;\n}}"
                );
            }
        }

        // glue may define more types and request more glue
        self.drain();

        let mut out = String::new();
        out.push_str("/* generated by oofc */\n#include \"oofrt.h\"\n\n");
        out.push_str(PRELUDE);
        out.push_str("\n/* forward declarations */\n");
        out.push_str(&self.fwd);
        out.push_str("\n/* types */\n");
        out.push_str(&self.defs);
        out.push_str("\n/* globals */\n");
        out.push_str(&self.globals);
        out.push_str("\n/* destroy glue */\n");
        out.push_str(&self.glue_protos);
        out.push_str("\n/* functions */\n");
        out.push_str(&self.fn_protos);
        out.push_str("\n/* sites and literals */\n");
        out.push_str(&self.statics);
        out.push('\n');
        out.push_str(&self.glue_bodies);
        out.push('\n');
        out.push_str(&functions);
        out.push_str(&main);
        out
    }

    /// Emits pending glue and type definitions until nothing is left.
    /// The C definition of the global `def`: a constant for a folded one, otherwise zero-initialized storage (with
    /// the header holding the lock for an `smu` global, which is a storage root of its own).
    fn declare_global(&mut self, def: DefId) {
        let ty = self.typed.statics[&def].0;
        if let Some(&value) = self.typed.static_consts.get(&def) {
            let cty = self.cty(ty);
            let c = self.constant(&mir::Const::Int { value: value as u128, ty }, None);
            let _ = writeln!(self.globals, "static const {cty} oof_g_{} = {c};", def.0);
            return;
        }
        if self.is_zst(ty) {
            return;
        }
        let cty = self.cty(ty);
        if self.typed.smu_statics.contains(&def) {
            let _ = writeln!(
                self.globals,
                "static struct {{ oofrt_frame_header h; {cty} v; }} oof_g_{} = {{OOFRT_SMU_GLOBAL_HEADER}};",
                def.0
            );
        } else {
            let _ = writeln!(self.globals, "static {cty} oof_g_{};", def.0);
        }
    }

    /// `oof_drop_globals`, run after `main` returns: destroys the `smu` globals in the reverse initialization order
    /// (D103). The other globals hold no objects that need destruction at the end of the program.
    fn drop_globals(&mut self) -> String {
        let mut out = String::from("static void oof_drop_globals(void) {\n");
        for def in self.typed.init_order.clone().into_iter().rev() {
            let ty = self.typed.statics[&def].0;
            if self.typed.smu_statics.contains(&def) && self.needs_drop(ty) {
                let g = self.glue(ty);
                let _ = writeln!(out, "    {g}(&oof_g_{}.v, oof_g_{}.h.words);", def.0, def.0);
            }
        }
        out.push_str("}\n\n");
        out
    }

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
            if let Some(value) = self.pending_fallible.pop() {
                self.fallible_cty(value, true);
                continue;
            }
            break;
        }
    }
}

/// Helpers used by the generated code: null-safe header access, link construction and saturating float to
/// integer conversions (`as` casts).
const PRELUDE: &str = r#"static inline oofrt_header *oof_hdr(void *p, unsigned words) {
    return p ? oofrt_header_at(p, words) : NULL;
}
static inline oofrt_link oof_mklink(void *ptr, oofrt_header *root) { oofrt_link l = {ptr, root}; return l; }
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
