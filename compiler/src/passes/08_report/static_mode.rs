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

use crate::datastructures::instrumentation::{Classified, InstrTable, SiteRole, StaticMode, Verdict};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::sigs::Typed;
use crate::passes::resolver::Program;
use crate::utils::diag::{Diag, Severity};
use crate::utils::items::item_path;

use super::entry_diag;

/// One error per residual entry of `table` that the static mode of its item forbids; `program_mode` is the mode
/// requested for the whole program (`--static`).
pub fn violations(program: &Program, typed: &Typed, table: &InstrTable, program_mode: StaticMode) -> Vec<Diag> {
    table
        .entries
        .iter()
        // tests cannot fail; the tests of an `assume` are part of its check
        .filter(|e| !e.erased() && e.info.role == SiteRole::Operation)
        .filter_map(|e| {
            let declared = typed.fns.get(&e.info.id.item).map(|s| s.static_mode).unwrap_or_default();
            let forbids = |mode: StaticMode| mode.forbids(e.info.id.kind);
            // the declaration that forbids the check: the item's own, else the program's
            let by = match (forbids(declared.mode), forbids(program_mode)) {
                (true, _) => declared.attr,
                (false, true) => None,
                (false, false) => return None,
            };
            Some(violation(program, e, by))
        })
        .collect()
}

/// The error for the residual entry `e`, forbidden by the `@static` attribute `by` (`None`: by `--static`): the
/// entry's text, its reasons and hints, the attribute and the declarations the reasons are about.
fn violation(program: &Program, e: &Classified, by: Option<(ModuleId, Span)>) -> Diag {
    let id = &e.info.id;
    let msg = format!(
        "static mode forbids the runtime {} check {} in `{}`: {}",
        e.info.category,
        id,
        item_path(program, id.item),
        super::operation_text(&e.info.description),
    );
    let d = entry_diag(program, e, Severity::Error, msg)
        .note("static mode requires memory safety to be proven at compile time: the analysis could not prove that this \
               check always succeeds, for the reasons above");
    let d = match by {
        Some((module, span)) => d.label(module, span, "static mode is declared here"),
        None => d.note("static mode is requested for the whole program (`--static`)"),
    };
    let about = match &e.verdict {
        Verdict::Residual(reasons) => reasons.iter().flat_map(|r| &r.about).copied().collect(),
        _ => Vec::new(),
    };
    about.into_iter().fold(d, |d, def: DefId| {
        let decl = program.def(def);
        let name = match decl.parent {
            Some(p) => format!("{}.{}", program.def(p).name, decl.name),
            None => decl.name.clone(),
        };
        d.label(decl.module, decl.span, format!("`{name}` is declared here; the reason above is about it"))
    })
}
