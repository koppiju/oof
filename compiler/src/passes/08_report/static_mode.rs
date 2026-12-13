//! Static and strict mode (book: `hbc/static-mode.md`): residual checks in code that requires their absence are
//! compile errors. Strict mode (`@strict`, `--strict`, D104) forbids the checks the compiler inserts but allows the
//! checks of `assume` statements, so that every runtime check is written in the source; static mode (`@static`,
//! `--static`) forbids both. Neither forbids bounds checks, unless `@static(bounds)` or `--static=bounds` does.
//!
//! An entry of the instrumentation table belongs to the item that contains the operation, so the static mode of that
//! item decides: the mode declared with `@static` or `@strict` on the function, its `impl` block or its module, raised
//! for the whole program by `--strict` or `--static`. Items without a declaration of their own inherit the mode of the code they belong
//! to:
//! - a generic instance has the mode of its generic function (monomorphization copies the signature),
//! - a lifted `context` block has the mode of its enclosing function (MIR construction copies it),
//! - functions the language implements (`*Tree::clone`, `i32::cmp`) belong to no declaration and are only
//!   static under `--static`.
//!
//! Checks in a callee are attributed to the callee, not to a static caller: making a function static constrains
//! the code written in it, and the report entries of its callees are listed under their own names.

use crate::datastructures::instrumentation::{Classified, InstrTable, SiteRole, StaticMode, Verdict};
use crate::datastructures::ir::mir::RtKind;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::sigs::Typed;
use crate::passes::resolver::Program;
use crate::utils::diag::{Diag, Fix, Severity};
use crate::utils::items::item_path;

use super::entry_diag;
use super::held_views::Registrations;

/// One error per residual entry of `table` that the static mode of its item forbids; `program_mode` is the mode
/// requested for the whole program (`--static`).
pub fn violations(program: &Program, typed: &Typed, table: &InstrTable, program_mode: StaticMode) -> Vec<Diag> {
    let registrations = Registrations::new(table);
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
                (true, _) => (declared.mode, declared.attr),
                (false, true) => (program_mode, None),
                (false, false) => return None,
            };
            Some(violation(program, &registrations, e, by))
        })
        .collect()
}

/// The error for the residual entry `e`, forbidden by the mode `by.0`, declared by the attribute `by.1` (`None`: by
/// `--strict` / `--static`): the entry's text, its reasons and hints, the attribute and the declarations the reasons
/// are about; for a check that has a memory predicate, the `assume` that replaces it (in strict mode).
fn violation(
    program: &Program,
    registrations: &Registrations,
    e: &Classified,
    (mode, attr): (StaticMode, Option<(ModuleId, Span)>),
) -> Diag {
    let id = &e.info.id;
    let what = match id.kind {
        RtKind::Assumption => format!("the assumption {id}"),
        RtKind::Unreachable => format!("the unproven `unreachable` {id}"),
        _ => format!("the runtime {} check {id}", e.info.category),
    };
    let msg = format!(
        "{} forbids {what} in `{}`: {}",
        mode.name(),
        item_path(program, id.item),
        super::operation_text(&e.info.description),
    );
    let d = entry_diag(program, registrations, e, Severity::Error, msg);
    let d = match (mode, id.kind) {
        (_, RtKind::Assumption) => d
            .note("static mode requires memory safety to be proven at compile time: an `assume` is checked at run time")
            .hint("prove the condition with a test the compiler sees (`if`), or use strict mode, which allows `assume`"),
        (_, RtKind::Unreachable) => d
            .note(format!(
                "{} requires every `unreachable` to be proven at compile time: an unproven one is a runtime check that \
                 may panic",
                mode.name()
            ))
            .hint("let the compiler see why the point cannot be reached (see the notes above), or panic explicitly \
                   with `oof \"...\"!!` if reaching it is possible"),
        (StaticMode::Strict, _) => assume_instead(
            program,
            e,
            d.note("strict mode requires every runtime check to be written in the source as an `assume`: the analysis \
                    could not prove that this check always succeeds, for the reasons above"),
        ),
        _ => d.note("static mode requires memory safety to be proven at compile time: the analysis could not prove \
                     that this check always succeeds, for the reasons above"),
    };
    let flag = match mode {
        StaticMode::Strict => "--strict",
        _ => "--static",
    };
    let d = match attr {
        Some((module, span)) => d.label(module, span, format!("{} is declared here", mode.name())),
        None => d.note(format!("{} is requested for the whole program (`{flag}`)", mode.name())),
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

/// `d` with the hint (and, where the operation starts a line, the fix) to write the check of `e` as an `assume`.
fn assume_instead(program: &Program, e: &Classified, d: Diag) -> Diag {
    let Some(a) = &e.assumable else {
        return d.hint("restructure the code as the hints above say");
    };
    let source = &program.module(d.module).source;
    match a.before.filter(|s| starts_line(source, *s)) {
        Some(at) => {
            let line_start = source[..at.lo].rfind('\n').map_or(0, |i| i + 1);
            let indent = &source[line_start..at.lo];
            let edit = format!("assume {}\n{indent}", a.condition);
            let title = format!("check it at run time where the program knows it holds: insert `assume {}`", a.condition);
            d.fix(Fix::replace(title, Span::new(at.lo, at.lo), edit))
        }
        None => d.hint(format!(
            "check it at run time where the program knows it holds: `assume {}` before {}",
            a.condition,
            if a.before.is_some() { "the operation" } else { "the end of the scope" }
        )),
    }
}

/// Whether `span` starts a line of `source` (only blanks before it on its line).
fn starts_line(source: &str, span: Span) -> bool {
    let lo = span.lo.min(source.len());
    let line_start = source[..lo].rfind('\n').map_or(0, |i| i + 1);
    source[line_start..lo].trim().is_empty()
}
