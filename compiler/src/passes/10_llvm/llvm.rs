//! LLVM code generation (pass 10, D72): translates the MIR bodies into textual LLVM IR (`.ll`), which clang
//! compiles; the executable links it with the C parts of the program and the C runtime `oofrt`.
//!
//! **Phase 1 architecture** (`.agent/notes/llvm-backend.md`): the backend shares everything that is not the code of a
//! body with the C backend (`codegen`), which generates the program first:
//!
//! - the **support** in C ([`CProgram::without_bodies`]): the type definitions, the glue (destruction, ownership
//!   walks, retains, isolation), the global data (sites, string literals, globals) and the entry (`main`, the
//!   initialization of the globals), compiled by `$CC` like the C backend's code;
//! - the **IR module** ([`LlvmProgram::ir`]): one function per MIR body, generated here;
//! - the **bridge** in C ([`LlvmProgram::bridge`], `bridge.rs`), compiled by clang to bitcode and linked into the IR
//!   module before it is optimized: wrappers that make the runtime's inline functions callable (they inline back),
//!   C helpers for the statements whose code the C backend generates per type (`count_link`, `retain_links`, ...),
//!   the C-ABI entry points of the IR functions that take or return aggregates, and the checks of every layout the
//!   IR relies on (`layout.rs`).
//!
//! So the instrumentation ABI (the runtime calls, their site records, the glue) is the C backend's, unchanged: the
//! report and the runtime checks are the same with both backends.
//!
//! **Values.** Every local lives in stack memory (`alloca`), places are addresses, scalars are loaded and stored,
//! aggregates are copied with `memcpy` (`ir.rs`). Between the program's own functions aggregates are passed by
//! address and returned through a result address (`abi.rs`); C sees every function with its C prototype.
//!
//! **Coverage.** A construct the backend does not translate yet is an [`Unsupported`] error for the whole program,
//! never wrong code.
//!
//! **Files:** `ir.rs` (textual IR), `layout.rs` (layouts of the C representation), `abi.rs` (signatures, calls),
//! `bridge.rs` (the C bridge), `body.rs` with `body/` (the code of bodies), `debug.rs` with `debug/` (debug
//! information, D245), `build.rs` (clang, frames).

mod abi;
mod body;
mod bridge;
pub mod build;
mod calls;
mod debug;
pub(crate) mod ir;
pub(crate) mod layout;
mod module;

use crate::datastructures::ir::mir;
use crate::datastructures::layout::{MirrorPlan, OwnershipPlan, RootHeaders};
use crate::datastructures::stack::StackPlan;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::Typed;
use crate::passes::codegen::{self, CFunction, CProgram, Cx, Diagnostics};
use crate::passes::resolver::Program;
use crate::utils::fx_hash::FxHashMap;
use crate::utils::items;

use self::bridge::{Bridge, BridgeCode, BridgeParts};
use self::debug::DebugInfo;
use self::layout::Layouts;
use self::module::Module;

/// A construct of a body that the LLVM backend does not translate yet.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Unsupported {
    /// the function whose body has it
    pub function: String,
    /// what it is
    pub what: String,
}

impl std::fmt::Display for Unsupported {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "not yet supported by the LLVM backend: {} (in `{}`); build with `--backend=c`", self.what, self.function)
    }
}

/// The result of translating a part of a body: `Err` names the construct that is not supported yet.
pub(crate) type Gen<T> = Result<T, String>;

/// The program for the LLVM backend: the C support, the IR module and the bridge.
#[derive(Debug, Clone)]
pub struct LlvmProgram {
    /// the C code of the program; its bodies are left out of the build ([`CProgram::without_bodies`])
    pub c: CProgram,
    /// the IR module with the functions of the bodies
    module: Module,
    /// the debug information of the module, if it has any
    debug: Option<String>,
    /// the C bridge linked into the IR module
    bridge: BridgeCode,
}

impl LlvmProgram {
    /// The size of the IR of the functions in bytes.
    pub fn ir_size(&self) -> usize {
        self.module.size()
    }

    /// The size of the C code of the bridge in bytes.
    pub fn bridge_size(&self) -> usize {
        self.bridge.len()
    }

    /// The whole program as text, for looking into it: the C parts (in one unit, after their header), the bridge and
    /// the IR.
    pub fn text(&self) -> String {
        let c = self.c.without_bodies(1);
        let mut out: String = c.header.into_iter().chain(c.units).collect();
        out.push_str(&self.bridge.source(BridgeParts::All));
        out.extend(self.modules(1));
        out
    }

    /// The IR in `count` modules ([`Module::parts`]), compiled at the same time; one module if it has debug
    /// information, whose metadata is numbered over the whole module.
    pub fn modules(&self, count: usize) -> Vec<String> {
        match &self.debug {
            Some(debug) => vec![self.module.text() + debug],
            None => self.module.parts(count),
        }
    }
}

/// Generates the program for the LLVM backend (with debug information if `debug_info`, `debug.rs`), or names the
/// first construct it does not support.
#[allow(clippy::too_many_arguments)]
pub fn emit_program(
    program: &Program,
    typed: &Typed,
    bodies: &FxHashMap<DefId, mir::Body>,
    ownership: &OwnershipPlan,
    headers: &RootHeaders,
    mirrors: &MirrorPlan,
    diagnostics: Diagnostics,
    debug_info: bool,
) -> Result<LlvmProgram, Unsupported> {
    emit(program, typed, bodies, (ownership, headers, mirrors), diagnostics, &[], debug_info)
}

/// The program of a probe executable (the test runs of preconditions, `passes::report::probe`): the program with the
/// C `main` of the probe runner instead of its own, which runs the functions `probes` (by their index) for the
/// inputs on its command line. Every probe is a function of the program with a body and integer parameters only.
pub fn emit_probe_program(
    program: &Program,
    typed: &Typed,
    bodies: &FxHashMap<DefId, mir::Body>,
    plans: (&OwnershipPlan, &RootHeaders, &MirrorPlan),
    stack: &StackPlan,
    probes: &[DefId],
) -> Result<LlvmProgram, Unsupported> {
    let diagnostics = Diagnostics { stack, error_traces: false };
    emit(program, typed, bodies, plans, diagnostics, probes, false)
}

/// The program with the entry of `probes` if there are any ([`emit_probe_program`]).
fn emit(
    program: &Program,
    typed: &Typed,
    bodies: &FxHashMap<DefId, mir::Body>,
    plans: (&OwnershipPlan, &RootHeaders, &MirrorPlan),
    diagnostics: Diagnostics,
    probes: &[DefId],
    debug_info: bool,
) -> Result<LlvmProgram, Unsupported> {
    let generate = |cx: &mut Cx, functions: &[CFunction]| generate(cx, functions, debug_info);
    let (c, generated) = codegen::emit_program_with(program, typed, bodies, plans, diagnostics, probes, generate);
    let (module, debug, bridge) = generated?;
    Ok(LlvmProgram { c, module, debug, bridge })
}

/// The IR module (with its debug information, if asked for) and the bridge of the bodies whose C code is
/// `functions`, generated with the C backend's context.
fn generate(cx: &mut Cx, functions: &[CFunction], debug_info: bool) -> Result<(Module, Option<String>, BridgeCode), Unsupported> {
    let debug = debug_info.then(DebugInfo::default);
    let mut ll = Ll { cx, layouts: Layouts::default(), module: Module::default(), bridge: Bridge::default(), debug };
    for def in functions.iter().filter_map(|f| f.body) {
        let body = &ll.cx.bodies[&def];
        if let Err(what) = ll.function(body) {
            let function = items::item_path(ll.cx.program, def);
            return Err(Unsupported { function, what });
        }
    }
    let bridge = ll.bridge.code(ll.cx, &ll.layouts);
    let debug = ll.debug.as_ref().map(DebugInfo::text);
    Ok((ll.module, debug, bridge))
}

/// The state of LLVM code generation: the C backend's context (types, glue, data, names), the layouts used, the IR
/// module and the bridge.
pub(crate) struct Ll<'c, 'a> {
    pub(crate) cx: &'c mut Cx<'a>,
    pub(crate) layouts: Layouts,
    pub(crate) module: Module,
    pub(crate) bridge: Bridge,
    /// the debug information of the module, if it has any
    pub(crate) debug: Option<DebugInfo>,
}
