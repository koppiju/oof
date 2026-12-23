//! The MIR interpreter (D238, D-2026-12-22e): runs a program without a C compiler, from the final MIR the code
//! generator would translate (after hybrid borrow checking). `oofc run --interpret` uses it, and the WebAssembly
//! build (the website's playground) always does. Later the same engine evaluates `@const` functions during
//! compilation (D238).
//!
//! An engine, not a pipeline pass: it consumes the output of the pipeline ([`Checked`]) and produces the program's
//! behaviour. In short:
//!
//! - **Memory** (`memory.rs`): allocations of bytes and 64-bit addresses that carry their allocation, so an access
//!   outside of an object or into a freed one is detected and reported as undefined behaviour.
//! - **Layouts** (`layout.rs`): those of a native build, from the code generator's layout computation, so `sizeof`,
//!   offsets and the encodings of optionals and enums are the target's.
//! - **Evaluation** (`eval/`): statements, rvalues and terminators on an explicit call stack; checked arithmetic,
//!   runtime checks and panics with the native messages and exit status.
//! - **Host** (`host/`): the console, the command-line arguments and the externs of liboof the interpreter
//!   implements; every other extern panics as not available.
//! - **Limits** (`limits.rs`): steps, stack and heap; a run never hangs.
//!
//! - **Metadata** (`roots.rs`, `views.rs`): the link counts and views of the roots a native build registers, so the
//!   runtime checks of hybrid borrow checking fail where they fail natively.
//!
//! - **Tasks** (`eval/scheduler.rs`): every task has its own call stack; all run on one host thread, taking turns in
//!   a deterministic schedule that a seed varies.
//!
//! What the interpreter does not support yet stops the run with a clear message ([`Stop::Unsupported`]).
//!
//! [`evaluate`] is the entry point of compile-time evaluation (`@const`, D238, `passes::const_stages`): it runs one
//! function without arguments with a [`Sandbox`] as the host and returns the bytes of its result.

mod eval;
pub mod host;
mod layout;
pub mod limits;
pub mod memory;
mod roots;
mod values;
mod views;

pub use self::host::{Captured, Console, Host, Sandbox, Stream};
pub use self::limits::{INTERPRETER_ERROR, Limits, PANIC_STATUS, Stop};

use crate::datastructures::ir::mir::RETURN_PLACE;
use crate::datastructures::types::def::DefId;
use crate::driver::Checked;
use crate::passes::codegen::{Cx, Diagnostics};

/// What a run is given besides the program.
#[derive(Debug, Clone, Default)]
pub struct Config {
    pub limits: Limits,
    /// the command-line arguments, the program's name first
    pub args: Vec<String>,
    /// the seed of the schedule of the tasks: 0 for round robin, another seed for another interleaving
    pub schedule_seed: u64,
    /// no error traces are recorded (`--no-error-traces`)
    pub no_error_traces: bool,
}

/// How a run ended, with the steps it executed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Outcome {
    /// `Ok(status)`: `main` returned (or the program exited) with the status; `Err`: it stopped otherwise
    pub result: Result<i32, Stop>,
    pub steps: u64,
}

impl Outcome {
    /// The exit status of a process that runs the program this way.
    pub fn exit_code(&self) -> i32 {
        match &self.result {
            Ok(status) => *status,
            Err(stop) => stop.exit_code(),
        }
    }
}

/// Runs the checked program `checked` (from `driver::check`), writing its output to `host`.
pub fn run(checked: &Checked, config: &Config, host: &mut dyn Host) -> Outcome {
    let Checked { program, typed, mir, hbc, .. } = checked;
    let diagnostics = Diagnostics { stack: &hbc.stack, error_traces: false };
    let plans = (&hbc.ownership, &hbc.headers, &hbc.mirrors);
    let cx = Cx::prepared(program, typed, &mir.bodies, plans, diagnostics);
    let layouts = layout::TypeLayouts::new(cx);
    let mut machine = eval::Machine::new(program, typed, &mir.bodies, layouts, &hbc.stack, host, config);
    let result = match machine.run_program() {
        Err(Stop::Exit(status)) => Ok(status),
        other => other,
    };
    Outcome { result, steps: machine.steps() }
}

/// Evaluates the function `def` of `checked`, which takes no arguments, at compile time (D238): deterministic,
/// within `limits`, with `host` as the console (compile-time evaluation passes a [`Sandbox`], which records input
/// and output instead of doing them; files, clock and random bytes are the interpreter's own deterministic system,
/// never the real one). The globals are not initialized (the compile-time evaluable functions read only
/// the globals whose values are constants). The result is the bytes of the returned value, as a native build lays
/// it out (little-endian scalars).
pub fn evaluate(checked: &Checked, def: DefId, limits: Limits, host: &mut dyn Host) -> Result<Vec<u8>, Stop> {
    let Checked { program, typed, mir, hbc, .. } = checked;
    let diagnostics = Diagnostics { stack: &hbc.stack, error_traces: false };
    let plans = (&hbc.ownership, &hbc.headers, &hbc.mirrors);
    let cx = Cx::prepared(program, typed, &mir.bodies, plans, diagnostics);
    let layouts = layout::TypeLayouts::new(cx);
    let config = Config { limits, ..Config::default() };
    let mut machine = eval::Machine::new(program, typed, &mir.bodies, layouts, &hbc.stack, host, &config);
    let (value, _) = machine.call_nested(def, Vec::new(), None)?;
    let ty = mir.bodies[&def].local(RETURN_PLACE).ty;
    Ok(match value {
        values::Val::Zst => Vec::new(),
        values::Val::Scalar(bits) => bits.to_le_bytes()[..machine.layouts.size(ty) as usize].to_vec(),
        values::Val::Bytes(bytes) => bytes,
    })
}
