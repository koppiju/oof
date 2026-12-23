//! The solver backend of the WebAssembly build: the host (the website's compiler shim) runs each query with its own
//! build of z3, made from `z3wrap.c` next to this file, which repeats the calls of the native [`backend.rs`] one by
//! one, in the same order, and with z3 of the version in `z3-version.txt`. So the browser gets the same verdicts as
//! the native compiler: z3's resource limit counts the same steps in both. (The compiler reference, "The WebAssembly
//! build", documents the interface.)
//!
//! The imports live in the wasm module `oof_host`. Every answer encodes "no answer" as 0, so a host without the solver
//! (or one that stubs every import with a function returning 0) leaves every query undecided, as `--solver=none`.
//! Keep `backend.rs`, this file and `z3wrap.c` in step.
//!
//! [`backend.rs`]: super::backend

use super::super::entail::Truth;
use super::ModelConst;
#[cfg(target_family = "wasm")]
use super::translate::GOAL;

#[cfg(target_family = "wasm")]
#[link(wasm_import_module = "oof_host")]
unsafe extern "C" {
    /// `decide` ([`truth`]).
    fn z3_decide(text: *const u8, text_len: usize, goal: *const u8, goal_len: usize, rlimit: u32) -> i32;
    /// `refuting_model`: the values of the constants `names` (separated by `\n`; a bit-vector constant written
    /// `name:width`, [`const_names`]) as decimal numbers separated by `\n` in `out` (capacity `cap`) ([`model_values`]).
    fn z3_model(
        text: *const u8, text_len: usize, goal: *const u8, goal_len: usize, rlimit: u32,
        names: *const u8, names_len: usize, out: *mut u8, cap: usize,
    ) -> i32;
    /// `unsatisfiable`, the assertions already appended; `assume` as [`assumption`] ([`is_unsat`]).
    fn z3_unsat(text: *const u8, text_len: usize, goal: *const u8, goal_len: usize, rlimit: u32, assume: i32) -> i32;
}

/// See the native `decide`.
#[cfg(target_family = "wasm")]
pub(super) fn decide(text: &str, rlimit: u32) -> Truth {
    truth(unsafe { z3_decide(text.as_ptr(), text.len(), GOAL.as_ptr(), GOAL.len(), rlimit) })
}

/// See the native `refuting_model`.
#[cfg(target_family = "wasm")]
pub(super) fn refuting_model(text: &str, rlimit: u32, consts: &[ModelConst]) -> Option<Vec<i128>> {
    let joined = const_names(consts);
    let mut out = vec![0u8; MODEL_VALUE_LEN * consts.len()];
    let written = unsafe {
        z3_model(
            text.as_ptr(), text.len(), GOAL.as_ptr(), GOAL.len(), rlimit,
            joined.as_ptr(), joined.len(), out.as_mut_ptr(), out.len(),
        )
    };
    model_values(written, &out, consts.len())
}

/// The names of the constants for `z3_model`, separated by `\n`: an integer by its name, a bit-vector as
/// `name:width`.
fn const_names(consts: &[ModelConst]) -> String {
    let name = |c: &ModelConst| match c.width {
        Some(w) => format!("{}:{w}", c.name),
        None => c.name.clone(),
    };
    consts.iter().map(name).collect::<Vec<_>>().join("\n")
}

/// See the native `unsatisfiable`.
#[cfg(target_family = "wasm")]
pub(super) fn unsatisfiable(text: &str, rlimit: u32, assertions: &[String], goal: Option<bool>) -> bool {
    let extra: String = assertions.iter().map(|a| format!("(assert {a})\n")).collect();
    let text = format!("{text}{extra}");
    is_unsat(unsafe { z3_unsat(text.as_ptr(), text.len(), GOAL.as_ptr(), GOAL.len(), rlimit, assumption(goal)) })
}

/// The room for one value of a model: an `i128` has at most 39 digits and a sign, plus its separator (or, for the
/// last value, the terminating NUL the host writes).
const MODEL_VALUE_LEN: usize = 41;

/// The answer of `z3_decide`: 1 holds, 2 fails; anything else (3 unknown, 0 no solver) is unknown.
fn truth(code: i32) -> Truth {
    match code {
        1 => Truth::Holds,
        2 => Truth::Fails,
        _ => Truth::Unknown,
    }
}

/// The answer of `z3_unsat`: only 1 means unsatisfiable (2 not shown, 0 no solver).
fn is_unsat(code: i32) -> bool {
    code == 1
}

/// What `z3_unsat` assumes about the goal: 0 nothing, 1 the goal is false, 2 it is true.
fn assumption(goal: Option<bool>) -> i32 {
    match goal {
        None => 0,
        Some(false) => 1,
        Some(true) => 2,
    }
}

/// The values `z3_model` wrote into `out`: `written` is the number of bytes plus one, 0 (or less) without a model.
/// `None` unless there are exactly `count` decimal values that fit an `i128`.
fn model_values(written: i32, out: &[u8], count: usize) -> Option<Vec<i128>> {
    let len = usize::try_from(written).ok()?.checked_sub(1)?;
    let text = std::str::from_utf8(out.get(..len)?).ok()?;
    let values: Vec<i128> = if text.is_empty() {
        Vec::new()
    } else {
        text.split('\n').map(|v| v.parse().ok()).collect::<Option<_>>()?
    };
    (values.len() == count).then_some(values)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A host without the solver answers 0 everywhere: nothing may be proven, refuted or shown from that.
    #[test]
    fn no_answer_proves_nothing() {
        assert_eq!(truth(0), Truth::Unknown);
        assert!(!is_unsat(0));
        assert_eq!(model_values(0, b"", 0), None);
        assert_eq!(model_values(0, b"5", 1), None);
    }

    #[test]
    fn answers_map_to_verdicts() {
        assert_eq!(truth(1), Truth::Holds);
        assert_eq!(truth(2), Truth::Fails);
        assert_eq!(truth(3), Truth::Unknown);
        assert_eq!(truth(-1), Truth::Unknown);
        assert!(is_unsat(1));
        assert!(!is_unsat(2));
        assert_eq!([None, Some(false), Some(true)].map(assumption), [0, 1, 2]);
    }

    #[test]
    fn bit_vectors_are_named_with_their_width() {
        let consts = [ModelConst { name: "v0".into(), width: None }, ModelConst { name: "v1".into(), width: Some(32) }];
        assert_eq!(const_names(&consts), "v0\nv1:32");
    }

    #[test]
    fn models_are_decoded_exactly() {
        let out = b"-7\n170141183460469231731687303715884105727\0\0";
        assert_eq!(model_values(43, out, 2), Some(vec![-7, i128::MAX]));
        // a model without constants (the obligation depends on no input)
        assert_eq!(model_values(1, b"", 0), Some(vec![]));
        // the wrong number of values, a non-number, a value beyond `i128`, a length beyond the buffer
        assert_eq!(model_values(3, b"-7", 2), None);
        assert_eq!(model_values(3, b"x7", 1), None);
        assert_eq!(model_values(40, b"170141183460469231731687303715884105728", 1), None);
        assert_eq!(model_values(9, b"12", 1), None);
        // the room for the values suffices for the longest `i128` and its separator
        assert_eq!(i128::MIN.to_string().len() + 1, MODEL_VALUE_LEN);
    }
}
