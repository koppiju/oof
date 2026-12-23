//! The MIR interpreter (D238, D-2026-12-22e): runs a program without a C compiler, from the final MIR the code
//! generator would translate (after hybrid borrow checking). `oofc run --interpret` uses it, and the WebAssembly
//! build (the website's playground) always does; `oofc check-fn` calls single functions with it ([`with_caller`]).
//! Later the same engine evaluates `@const` functions during compilation (D238).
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
pub use self::limits::{INTERPRETER_ERROR, Limits, PANIC_STATUS, Stop, WRONG_PROOF_STATUS};

use crate::datastructures::ir::mir::RETURN_PLACE;
use crate::datastructures::types::def::DefId;
use crate::driver::Checked;
use crate::passes::c_parts::{Cx, Diagnostics};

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
    /// the claims of the static proofs to test during the run (`--assert-proofs`, [`crate::datastructures::proof_assertions`])
    pub proofs: Option<std::sync::Arc<crate::datastructures::proof_assertions::ProofAssertions>>,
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
    with_machine(checked, config, host, |machine| {
        let result = match machine.run_program() {
            Err(Stop::Exit(status)) => Ok(status),
            other => other,
        };
        Outcome { result, steps: machine.steps() }
    })
}

/// A function active where a call stopped: the statement (`statement: Some(i)` of the block `block`) or the
/// terminator (`None`) it executed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StopFrame {
    pub function: DefId,
    pub block: usize,
    pub statement: Option<usize>,
}

/// How one call of a [`Caller`] ended.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallOutcome {
    /// `Ok`: the function returned; `Err`: it stopped (a panic, an exit, a limit)
    pub result: Result<(), Stop>,
    /// for a call that stopped, the functions active at the stop, outermost first
    pub frames: Vec<StopFrame>,
    pub steps: u64,
}

impl CallOutcome {
    /// The result, with the frames active at a stop.
    pub fn result_with_frames(self) -> Result<(), (Stop, Vec<StopFrame>)> {
        self.result.map_err(|stop| (stop, self.frames))
    }
}

/// Calls one function of a checked program, again and again, in one machine whose globals are initialized once
/// ([`with_caller`]). Meant for functions whose calls do not see each other (`oofc check-fn` calls pure functions
/// unless asked otherwise).
pub struct Caller<'m, 'a> {
    machine: &'m mut eval::Machine<'a>,
    f: DefId,
}

impl Caller<'_, '_> {
    /// Calls the function with the scalar arguments `input` (integers, `u1`, `char`), from an empty call stack and
    /// with the step limit of the configuration.
    pub fn call(&mut self, input: &[i128]) -> CallOutcome {
        let result = self.machine.call_function(self.f, input);
        let frames = if result.is_err() { self.machine.stop_frames() } else { Vec::new() };
        CallOutcome { result, frames, steps: self.machine.steps() }
    }
}

/// Runs `go` with a [`Caller`] of the function `f` of the checked program, after initializing the globals; `Err` if
/// their initialization stops. The output of the calls goes to `host`.
pub fn with_caller<R>(
    checked: &Checked,
    config: &Config,
    host: &mut dyn Host,
    f: DefId,
    go: impl FnOnce(&mut Caller) -> R,
) -> Result<R, Stop> {
    with_machine(checked, config, host, |machine| {
        machine.start_calls()?;
        Ok(go(&mut Caller { machine, f }))
    })
}

/// Runs `go` on a machine for the checked program `checked`.
fn with_machine<R>(
    checked: &Checked,
    config: &Config,
    host: &mut dyn Host,
    go: impl FnOnce(&mut eval::Machine) -> R,
) -> R {
    let Checked { program, typed, mir, hbc, .. } = checked;
    let diagnostics = Diagnostics { stack: &hbc.stack, error_traces: false };
    let plans = (&hbc.ownership, &hbc.headers, &hbc.mirrors);
    let cx = Cx::prepared(program, typed, &mir.bodies, plans, diagnostics);
    let layouts = layout::TypeLayouts::new(cx);
    let mut machine = eval::Machine::new(program, typed, &mir.bodies, layouts, &hbc.stack, host, config);
    go(&mut machine)
}

/// Evaluates the function `def` of `checked`, which takes no arguments, at compile time (D238): deterministic,
/// within `limits`, with `host` as the console (compile-time evaluation passes a [`Sandbox`], which records input
/// and output instead of doing them; files, clock and random bytes are the interpreter's own deterministic system,
/// never the real one). The globals are not initialized (the compile-time evaluable functions read only
/// the globals whose values are constants). The result is the bytes of the returned value, as a native build lays
/// it out (little-endian scalars).
pub fn evaluate(checked: &Checked, def: DefId, limits: Limits, host: &mut dyn Host) -> Result<Vec<u8>, Stop> {
    let config = Config { limits, ..Config::default() };
    with_machine(checked, &config, host, |machine| {
        let (value, _) = machine.call_nested(def, Vec::new(), None)?;
        let ty = checked.mir.bodies[&def].local(RETURN_PLACE).ty;
        Ok(match value {
            values::Val::Zst => Vec::new(),
            values::Val::Scalar(bits) => bits.to_le_bytes()[..machine.layouts.size(ty) as usize].to_vec(),
            values::Val::Bytes(bytes) => bytes,
        })
    })
}

/// [`evaluate`] for a function `def` that returns a growable array of `char`s (`[char]`): the bytes of the text,
/// read from the interpreter's memory before the machine ends. Generators (D239) return their code this way.
pub fn evaluate_text(checked: &Checked, def: DefId, limits: Limits, host: &mut dyn Host) -> Result<Vec<u8>, Stop> {
    let config = Config { limits, ..Config::default() };
    with_machine(checked, &config, host, |machine| {
        let (value, _) = machine.call_nested(def, Vec::new(), None)?;
        let ty = checked.mir.bodies[&def].local(RETURN_PLACE).ty;
        let values::Val::Bytes(bytes) = value else {
            return Err(Stop::Unsupported("a text result that is not a growable array".into()));
        };
        machine.text_in(&bytes, ty)
    })
}
