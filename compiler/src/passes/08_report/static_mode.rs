//! Static mode (book: `hbc/static-mode.md`): residual checks in code that requires their absence are compile errors.
//!
//! An entry of the instrumentation table belongs to the item that contains the operation, so the static mode of that
//! item decides: the mode declared with `@static` on the function, its `impl` block or its module, raised for the
//! whole program by `--static`. Items without a declaration of their own inherit the mode of the code they belong
//! to:
//! - a generic instance has the mode of its generic function (monomorphization copies the signature),
//! - a lifted `context` block has the mode of its enclosing function (MIR construction copies it),
//! - functions the language implements (`*Tree::clone`, `i32::cmp`) belong to no declaration and are only
//!   static under `--static`.
//!
//! Checks in a callee are attributed to the callee, not to a static caller: making a function static constrains
//! the code written in it, and the report entries of its callees are listed under their own names.

use crate::datastructures::instrumentation::{Classified, InstrTable, StaticMode, category};
use crate::datastructures::types::sigs::Typed;
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;
use crate::utils::items::{def_module, item_path};

use super::{hints, reason_text, residual_reasons};

/// One error per residual entry of `table` that the static mode of its item forbids; `program_mode` is the mode
/// requested for the whole program (`--static`).
pub fn violations(program: &Program, typed: &Typed, table: &InstrTable, program_mode: StaticMode) -> Vec<Diag> {
    table
        .entries
        .iter()
        .filter(|e| !e.erased())
        .filter(|e| {
            let declared = typed.fns.get(&e.info.id.item).map(|s| s.static_mode).unwrap_or_default();
            declared.max(program_mode).forbids(e.info.id.kind)
        })
        .map(|e| violation(program, e))
        .collect()
}

/// The error for the residual entry `e`: the entry's text, its reasons and hints.
fn violation(program: &Program, e: &Classified) -> Diag {
    let id = &e.info.id;
    let module = def_module(program, id.item);
    let msg = format!(
        "static mode forbids the runtime {} check {} in `{}`: {}",
        category(id.kind),
        id,
        item_path(program, id.item),
        super::operation_text(&e.info.description),
    );
    let reasons = residual_reasons(&e.verdict);
    let mut d = Diag::error(module, e.info.origin.span, msg);
    for r in &reasons {
        d = d.note(format!("reason: {}", reason_text(r)));
    }
    for h in hints(id.kind, &reasons) {
        d = d.note(format!("hint: {h}"));
    }
    d
}
