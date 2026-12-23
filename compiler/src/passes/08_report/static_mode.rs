//! Static and strict mode (book: `hbc/static-mode.md`): residual checks in code that requires their absence are
//! compile errors. Strict mode (`@strict`, `--strict`, D104) forbids the memory-safety checks the compiler inserts
//! but allows the checks of `assume` statements, so that every runtime check is written in the source; static mode
//! (`@static`, `--static`) forbids both. The arguments of `@static` and `--static=` add categories of further checks
//! (D-2026-12-17e, [`StaticCategory`]): bounds checks (`bounds`), the integer operations of the report that may
//! panic (`arith`, [`arithmetic_violations`]) and the stack checks of unbounded recursion (`stack`,
//! `super::stack::violations`); `all` adds every category.
//!
//! An entry belongs to the item that contains the operation, so the requirements of that item decide
//! ([`Requirements`]): the declarations with `@static` or `@strict` on the function, its `impl` block or its module,
//! the flags for the whole program, and the rule that the standard library is compiled in `@static(all)` mode (always
//! in force for the runtime layer `rt`, whose code must not call checks of the runtime it implements).
//! Items without a declaration of their own inherit the mode of the code they belong to:
//! - a generic instance has the mode of its generic function (monomorphization copies the signature),
//! - a lifted `context` block has the mode of its enclosing function (MIR construction copies it),
//! - functions the language implements (`*Tree::clone`, `i32::cmp`) belong to no declaration and are only
//!   static under `--static`.
//!
//! Checks in a callee are attributed to the callee, not to a static caller: making a function static constrains
//! the code written in it, and the report entries of its callees are listed under their own names.

use crate::datastructures::instrumentation::{
    Classified, InstrTable, ReportEntry, SiteRole, StaticCategories, StaticCategory, StaticDecl, StaticMode,
    StaticOrigin, Verdict,
};
use crate::datastructures::ir::mir::{Body, InstrId, RtKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::Typed;
use crate::passes::hbc::HbcOutput;
use crate::passes::resolver::Program;
use crate::utils::diag::{Diag, Fix, Severity};
use crate::utils::fx_hash::{FxHashMap, FxHashSet};
use crate::utils::items::{def_module, in_runtime, item_path};

use super::held_views::Registrations;
use super::{checked_operations, entry_diag, with_fixes};

/// What static mode requires of the items of a program: their declarations, the flags for the whole program and,
/// where it is in force, the rule that the standard library is compiled in `@static(all)` mode (D-2026-12-17e).
pub struct Requirements<'a> {
    program: &'a Program,
    typed: &'a Typed,
    /// the flags for the whole program (`--static`, `--strict`, `--static=<categories>`)
    whole: StaticDecl,
    /// whether the library is compiled in `@static(all)` mode ([`crate::driver::Options::static_library`])
    library_rule: bool,
}

impl<'a> Requirements<'a> {
    /// The requirements of the items of `program`, with `mode` and `categories` requested for the whole program and,
    /// with `library_rule`, the library compiled in `@static(all)` mode.
    pub fn new(
        program: &'a Program,
        typed: &'a Typed,
        (mode, categories): (StaticMode, StaticCategories),
        library_rule: bool,
    ) -> Self {
        Requirements { program, typed, whole: StaticDecl::new(mode, categories, StaticOrigin::Program), library_rule }
    }

    /// What is required of the function `item`: its own declaration, then the library's rule (if it is in force and
    /// `item` belongs to the library, and always for the runtime layer `rt`, D-2026-12-22j: the runtime's operations
    /// cannot call checks of the runtime), then the program's.
    pub fn of(&self, item: DefId) -> StaticDecl {
        if !(self.library_rule && self.in_library(item) || in_runtime(self.program, item)) {
            return self.without_library_rule(item);
        }
        let library = StaticDecl::new(StaticMode::Checks, StaticCategories::all(), StaticOrigin::Library);
        self.declared(item).max(library).max(self.whole)
    }

    /// What is required of the function `item` by its own declaration and the program's flags, without the rule for
    /// the library: for checks the program causes in library code (a recursion through its callbacks).
    pub fn without_library_rule(&self, item: DefId) -> StaticDecl {
        self.declared(item).max(self.whole)
    }

    /// The declaration of the function `item` (with those of its `impl` block and module).
    fn declared(&self, item: DefId) -> StaticDecl {
        self.typed.fns.get(&item).map(|s| s.static_mode).unwrap_or_default()
    }

    /// Whether `item` is a function of the standard library (`std`, `sal` or `cix`), which is compiled in
    /// `@static(all)` mode.
    pub fn in_library(&self, item: DefId) -> bool {
        self.program.module(def_module(self.program, item)).is_library()
    }

    /// Where the category `category` is requested for `item`, if it is.
    pub fn category(&self, item: DefId, category: StaticCategory) -> Option<StaticOrigin> {
        self.of(item).category(category)
    }
}

/// What requests that a check is an error: a static mode (memory safety) or a category of further checks.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Request {
    Mode(StaticMode),
    Category(StaticCategory),
}

impl Request {
    /// The request that forbids a residual operation of kind `kind` in the mode `mode`.
    fn of_kind(kind: RtKind, mode: StaticMode) -> Request {
        StaticCategory::of_kind(kind).map_or(Request::Mode(mode), Request::Category)
    }

    /// "static mode", "strict mode" or "static mode for bounds checks (`bounds`)".
    fn describe(self) -> String {
        match self {
            Request::Mode(mode) => mode.name().to_string(),
            Request::Category(c) => format!("static mode for {} (`{}`)", c.checks(), c.name()),
        }
    }

    /// The flag that requests it for the whole program.
    fn flag(self) -> String {
        match self {
            Request::Mode(StaticMode::Strict) => "--strict".to_string(),
            Request::Mode(_) => "--static".to_string(),
            Request::Category(c) => format!("--static={}", c.name()),
        }
    }
}

/// `d`, the error of a check forbidden by `request` at `origin`, with where it is requested: a label at the
/// attribute (with how to allow the checks of a category again), or a note for the whole program or the library.
pub(super) fn requested_at(d: Diag, request: Request, origin: StaticOrigin) -> Diag {
    let what = request.describe();
    match origin {
        StaticOrigin::Attribute(module, span) => {
            let d = d.label(module, span, format!("{what} is declared here"));
            match request {
                Request::Category(c) => d.hint(format!(
                    "to allow the {} here again, remove `{}` (or `all`) from the arguments of the attribute",
                    c.checks(),
                    c.name()
                )),
                Request::Mode(_) => d,
            }
        }
        StaticOrigin::Program => d.note(format!("{what} is requested for the whole program (`{}`)", request.flag())),
        StaticOrigin::Library => d.note(
            "the standard library is compiled in static mode for every category (`@static(all)`): its code must not \
             keep any runtime check, so this is a defect of the library (please report it with the program)",
        ),
    }
}

/// One error per residual entry of `table` that the requirements of its item forbid. A precondition check that
/// remains is reported as the error of its condition, from `preconditions` (D-2026-12-22l).
pub fn violations(
    requirements: &Requirements,
    table: &InstrTable,
    preconditions: &FxHashMap<InstrId, Diag>,
) -> Vec<Diag> {
    let registrations = Registrations::new(table);
    table
        .entries
        .iter()
        // tests cannot fail; the tests of an `assume` are part of its check
        .filter(|e| !e.erased() && e.info.role == SiteRole::Operation)
        .filter_map(|e| {
            let decl = requirements.of(e.info.id.item);
            let origin = decl.forbids(e.info.id.kind)?;
            let request = Request::of_kind(e.info.id.kind, decl.mode);
            Some(match preconditions.get(&e.info.id) {
                Some(error) => requested_at(error.clone(), request, origin),
                None => violation(requirements.program, &registrations, e, request, origin),
            })
        })
        .collect()
}

/// One error per integer operation whose check remains in the final `bodies` (the arithmetic checks of the report)
/// in a function that requires static mode for arithmetic (`arith`): none of them may panic. The instances of a
/// generic function share their errors.
pub fn arithmetic_violations(
    requirements: &Requirements,
    bodies: &FxHashMap<DefId, Body>,
    hbc: &HbcOutput,
) -> Vec<Diag> {
    let (program, typed) = (requirements.program, requirements.typed);
    let origin = |f| requirements.category(f, StaticCategory::Arith);
    let mut seen = FxHashSet::default();
    checked_operations::arithmetic_entries(program, typed, bodies, hbc, |f| origin(f).is_some())
        .into_iter()
        .filter(|(_, _, e)| seen.insert(e.site))
        .filter_map(|(item, _, e)| Some(arithmetic_violation(&item_path(program, item), &e, origin(item)?)))
        .collect()
}

/// The error for the arithmetic check `e` of `item`, forbidden at `origin`: its headline, explanation and hint, with
/// the quick fix of a precondition where there is one.
fn arithmetic_violation(item: &str, e: &ReportEntry, origin: StaticOrigin) -> Diag {
    let (module, span) = e.site;
    let msg = format!("static mode forbids the runtime arithmetic check {} in `{item}`: {}", e.id, e.message);
    let d = Diag::new(Severity::Error, module, span, msg).label(module, span, "checked at run time: it may panic");
    let d = e.explanation.iter().fold(d, |d, n| d.note(n.clone()));
    let d = d.note(
        "static mode for arithmetic checks requires every integer operation to be proven at compile time not to panic",
    );
    let d = with_fixes(e.hints.iter().fold(d, |d, h| d.hint(h)), e);
    requested_at(d, Request::Category(StaticCategory::Arith), origin)
}

/// The error for the residual entry `e`, forbidden by `request` at `origin`: the entry's text, its reasons and hints,
/// where static mode is requested and the declarations the reasons are about; for a check that has a memory
/// predicate, the `assume` that replaces it (in strict mode).
fn violation(
    program: &Program,
    registrations: &Registrations,
    e: &Classified,
    request: Request,
    origin: StaticOrigin,
) -> Diag {
    let id = &e.info.id;
    let what = match id.kind {
        RtKind::Assumption => format!("the assumption {id}"),
        RtKind::Unreachable => format!("the unproven `unreachable` {id}"),
        RtKind::MeasureCheck => format!("the unproven measure {id}"),
        RtKind::PreconditionCheck => format!("the unproven precondition {id}"),
        _ => format!("the runtime {} check {id}", e.info.category),
    };
    let mode = match request {
        Request::Mode(mode) => mode,
        Request::Category(_) => StaticMode::Checks,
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
        (_, RtKind::MeasureCheck) => d
            .note(format!(
                "{} requires every measure (`decreases`) to be proven at compile time: an unproven one is a runtime \
                 check that may panic",
                mode.name()
            ))
            .hint("let the compiler see why the measure decreases (see the notes above), or remove `decreases` where \
                   the compiler proves the loop or recursion to end by itself (`--report=termination`)"),
        (_, RtKind::PreconditionCheck) => d
            .note(format!(
                "{} requires every precondition of a call to be proven at compile time: without it, the compiler \
                 checks an unproven one at run time before the call",
                mode.name()
            ))
            .hint("test the condition before the call (`if .. { .. }`), or add it to the preconditions of the calling \
                   function"),
        (StaticMode::Strict, _) => assume_instead(
            program,
            e,
            d.note("strict mode requires every runtime check to be written in the source as an `assume`: the analysis \
                    could not prove that this check always succeeds, for the reasons above"),
        ),
        _ => d.note("static mode requires memory safety to be proven at compile time: the analysis could not prove \
                     that this check always succeeds, for the reasons above"),
    };
    let d = requested_at(d, request, origin);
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
