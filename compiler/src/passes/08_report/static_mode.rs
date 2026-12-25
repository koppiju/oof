//! Static and strict mode (book: `hbc/static-mode.md`): residual checks in code that requires their absence are
//! compile errors. Strict mode (`@strict`, `--strict`, D104) forbids the memory-safety checks the compiler inserts
//! but allows the checks of `assume` statements, so that every runtime check is written in the source; static mode
//! (`@static`, `--static`) forbids both. The arguments of either (`@static(..)`, `--strict=..`) add categories of
//! further checks (D-2026-12-17e, [`CheckCategory`]): the bounds checks of indexing and of slices (`bounds`), the
//! integer operations of the report that may panic (`arith`; both also in [`operation_violations`]) and the stack checks of unbounded recursion (`stack`,
//! `super::stack::violations`); `all` adds every category. The mode decides here, too, whether the program may write
//! the check itself: an `assume` proves a bounds or arithmetic check, and only static mode forbids it.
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
    AssumePlace, Assumable, CheckCategories, CheckCategory, Classified, InstrTable, ModeRequest, ReasonKind, SiteRole,
    StaticDecl, StaticMode, StaticOrigin, Verdict,
};
use crate::datastructures::ir::mir::{Body, InstrId, RtKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::sigs::Typed;
use crate::passes::hbc::HbcOutput;
use crate::passes::resolver::Program;
use crate::utils::diag::{Diag, Fix, Severity};
use crate::utils::fx_hash::{FxHashMap, FxHashSet};
use crate::utils::items::{def_module, in_runtime, item_path};

use super::checked_operations::{self, CheckedEntry};
use super::held_views::Registrations;
use super::statement::{insertable_before, starts_line};
use super::{entry_diag, with_fixes};

/// What static mode requires of the items of a program: their declarations, the flags for the whole program and,
/// where it is in force, the rule that the standard library is compiled in `@static(all)` mode (D-2026-12-17e).
pub struct Requirements<'a> {
    program: &'a Program,
    typed: &'a Typed,
    /// the flags for the whole program (`--static`, `--strict`, with or without categories)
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
        (mode, categories): (StaticMode, CheckCategories),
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
        let library = StaticDecl::new(StaticMode::Checks, CheckCategories::all(), StaticOrigin::Library);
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
}

/// Why a check of an item is an error: the declaration that forbids it, and the mode of the item.
#[derive(Debug, Clone, Copy)]
pub(super) struct Request {
    /// the declaration that forbids the check
    by: ModeRequest,
    /// the category of checks it names; `None` for the checks that the mode itself forbids
    category: Option<CheckCategory>,
    /// the mode of the item, which is stricter than that of `by` if another declaration says so; it decides whether
    /// an `assume` may take the place of the check
    item: ModeRequest,
}

impl Request {
    /// The request of `decl` that forbids a residual operation of kind `kind`; `None` if it is allowed.
    fn for_kind(decl: &StaticDecl, kind: RtKind) -> Option<Request> {
        match CheckCategory::of_kind(kind) {
            Some(c) => Request::for_category(decl, c),
            None => {
                let item = ModeRequest { mode: decl.mode, origin: decl.origin? };
                decl.mode.forbids(kind).then_some(Request { by: item, category: None, item })
            }
        }
    }

    /// The request of `decl` that forbids the checks of `category`; `None` if they are allowed.
    pub(super) fn for_category(decl: &StaticDecl, category: CheckCategory) -> Option<Request> {
        let by = decl.category(category)?;
        Some(Request { by, category: Some(category), item: ModeRequest { mode: decl.mode, origin: decl.origin? } })
    }

    /// The name of the mode of the item: "static mode" or "strict mode".
    fn mode_name(self) -> &'static str {
        self.item.mode.name()
    }

    /// The flag that requests `mode` for the whole program, with `category` if there is one: `--strict=bounds`.
    pub(super) fn program_flag(mode: StaticMode, category: Option<CheckCategory>) -> String {
        match category {
            Some(c) => format!("--{}={}", mode.keyword(), c.name()),
            None => format!("--{}", mode.keyword()),
        }
    }

    /// `d`, the error of a check that the request forbids, with where it is requested and, if that is another
    /// declaration, where the item is made static.
    pub(super) fn explain(self, d: Diag) -> Diag {
        let d = declared_at(d, self.by, self.category);
        if self.item.mode > self.by.mode { declared_at(d, self.item, None) } else { d }
    }
}

/// `d` with where the mode `by`, for the checks of `category` if there is one, is requested: a label at the attribute
/// (with how to allow the checks of the category again), or a note for the whole program or the library.
fn declared_at(d: Diag, by: ModeRequest, category: Option<CheckCategory>) -> Diag {
    let what = match category {
        Some(c) => format!("{} for {} (`{}`)", by.mode.name(), c.checks(), c.name()),
        None => by.mode.name().to_string(),
    };
    match by.origin {
        StaticOrigin::Attribute(module, span) => {
            let d = d.label(module, span, format!("{what} is declared here"));
            match category {
                Some(c) => d.hint(format!(
                    "to allow the {} here again, remove `{}` (or `all`) from the arguments of the attribute",
                    c.checks(),
                    c.name()
                )),
                None => d,
            }
        }
        StaticOrigin::Program => {
            let flag = Request::program_flag(by.mode, category);
            d.note(format!("{what} is requested for the whole program (`{flag}`)"))
        }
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
            let request = Request::for_kind(&requirements.of(e.info.id.item), e.info.id.kind)?;
            Some(match preconditions.get(&e.info.id) {
                Some(error) => request.explain(error.clone()),
                None => violation(requirements.program, &registrations, e, request),
            })
        })
        .collect()
}

/// One error per operation without an instrumentation site whose check remains in the final `bodies`, in a function
/// that requires static or strict mode for its category: an integer operation (`arith`) or the bounds of a slice
/// (`bounds`). The instances of a generic function share their errors.
pub fn operation_violations(
    requirements: &Requirements,
    bodies: &FxHashMap<DefId, Body>,
    hbc: &HbcOutput,
) -> Vec<Diag> {
    let (program, typed) = (requirements.program, requirements.typed);
    let request = |f, category| Request::for_category(&requirements.of(f), category);
    let mut seen = FxHashSet::default();
    checked_operations::remaining_entries(program, typed, bodies, hbc, |f, c| request(f, c).is_some())
        .into_iter()
        .filter(|a| seen.insert(a.entry.site))
        .filter_map(|a| Some(operation_violation(program, &a, request(a.item, a.category)?)))
        .collect()
}

/// The error for the check `a` of an integer operation or a slice, forbidden by `request`: its headline, explanation
/// and hint, with the quick fix of a precondition where there is one and, in strict mode, the `assume` that replaces
/// the check.
fn operation_violation(program: &Program, a: &CheckedEntry, request: Request) -> Diag {
    let (module, span) = a.entry.site;
    let (mode, item) = (request.mode_name(), item_path(program, a.item));
    let (check, required, example) = match a.category == CheckCategory::Bounds {
        true => (
            "bounds check".to_string(),
            "bounds checks requires the bounds of every slice to be proven at compile time",
            "is about the bounds (for example `assume lo <= hi && hi <= a.len`)",
        ),
        false => (
            format!("arithmetic check {}", a.entry.id),
            "arithmetic checks requires every integer operation to be proven at compile time not to panic",
            "bounds its operands (for example `assume a <= 1000 && b <= 1000`)",
        ),
    };
    let msg = format!("{mode} forbids the runtime {check} in `{item}`: {}", a.entry.message);
    let d = Diag::new(Severity::Error, module, span, msg).label(module, span, "checked at run time: it may panic");
    let d = a.entry.explanation.iter().fold(d, |d, n| d.note(n.clone()));
    let strict = request.item.mode == StaticMode::Strict;
    let d = d.note(format!(
        "{mode} for {required}{}",
        if strict { ", if need be with the condition of an `assume` before it" } else { "" }
    ));
    let d = with_fixes(a.entry.hints.iter().fold(d, |d, h| d.hint(h)), &a.entry);
    let d = match &a.condition {
        Some(c) if strict => assume_instead(program, &condition_at(program, module, span, c), d),
        None if strict => d.hint(format!(
            "or check it at run time where the program knows it holds: write an `assume` before the operation that \
             {example}"
        )),
        _ => d,
    };
    request.explain(d)
}

/// The error for the residual entry `e`, forbidden by `request`: the entry's text, its reasons and hints, where the
/// mode is requested and the declarations the reasons are about; in strict mode, the `assume` that replaces the check.
fn violation(program: &Program, registrations: &Registrations, e: &Classified, request: Request) -> Diag {
    let id = &e.info.id;
    let what = match id.kind {
        RtKind::Assumption => format!("the assumption {id}"),
        RtKind::Unreachable => format!("the unproven `unreachable` {id}"),
        RtKind::MeasureCheck => format!("the unproven measure {id}"),
        RtKind::PreconditionCheck => format!("the unproven precondition {id}"),
        _ => format!("the runtime {} check {id}", e.info.category),
    };
    let mode = request.mode_name();
    let msg = format!(
        "{mode} forbids {what} in `{}`: {}",
        item_path(program, id.item),
        super::operation_text(&e.info.description),
    );
    let d = entry_diag(program, registrations, e, Severity::Error, msg);
    let d = match (request.item.mode, id.kind) {
        (_, RtKind::Assumption) => d
            .note("static mode requires memory safety to be proven at compile time: an `assume` is checked at run time")
            .hint("prove the condition with a test the compiler sees (`if`), or use strict mode, which allows `assume`"),
        (_, RtKind::Unreachable) => d
            .note(format!(
                "{mode} requires every `unreachable` to be proven at compile time: an unproven one is a runtime check \
                 that may panic"
            ))
            .hint("let the compiler see why the point cannot be reached (see the notes above), or panic explicitly \
                   with `oof \"...\"!!` if reaching it is possible"),
        (_, RtKind::MeasureCheck) => d
            .note(format!(
                "{mode} requires every measure (`decreases`) to be proven at compile time: an unproven one is a runtime \
                 check that may panic"
            ))
            .hint("let the compiler see why the measure decreases (see the notes above), or remove `decreases` where \
                   the compiler proves the loop or recursion to end by itself (`--report=termination`)"),
        (_, RtKind::PreconditionCheck) => d
            .note(format!(
                "{mode} requires every precondition of a call to be proven at compile time: without it, the compiler \
                 checks an unproven one at run time before the call"
            ))
            .hint("test the condition before the call (`if .. { .. }`), or add it to the preconditions of the calling \
                   function"),
        (StaticMode::Strict, kind) => {
            let d = d.note(if e.verdict.remains_for(ReasonKind::Destructor) {
                "strict mode requires this check to be proven: an `assume` before the destruction cannot replace it, \
                 because the destructor runs later"
            } else {
                "strict mode requires every runtime check to be written in the source as an `assume`: the analysis \
                 could not prove that this check always succeeds, for the reasons above"
            });
            match assumable(program, e) {
                Some(a) => assume_instead(program, &a, d),
                None if kind == RtKind::BoundsCheck => d.hint(
                    "or check it at run time where the program knows it holds: read the index into a variable `k` and \
                     write `assume k < a.len`, with the indexed sequence `a`, before the access",
                ),
                // (its hint says what to change)
                None if e.verdict.remains_for(ReasonKind::Destructor) => d,
                None => d.hint("restructure the code as the hints above say"),
            }
        }
        _ => d.note("static mode requires memory safety to be proven at compile time: the analysis could not prove \
                     that this check always succeeds, for the reasons above"),
    };
    let d = request.explain(d);
    let about: Vec<(ReasonKind, DefId)> = match &e.verdict {
        Verdict::Residual(reasons) => reasons.iter().flat_map(|r| r.about.iter().map(|d| (r.kind, *d))).collect(),
        _ => Vec::new(),
    };
    about.into_iter().fold(d, |d, (kind, def)| {
        let decl = program.def(def);
        let name = match decl.parent {
            Some(p) => format!("{}.{}", program.def(p).name, decl.name),
            None => decl.name.clone(),
        };
        let label = match kind {
            ReasonKind::Destructor => {
                format!("`{}` runs before the check and may leave a link into the value", item_path(program, def))
            }
            _ => format!("`{name}` is declared here; the reason above is about it"),
        };
        d.label(decl.module, decl.span, label)
    })
}

/// The `assume` that proves the check of `e`: that of its memory predicate, or of the condition a reason names.
fn assumable(program: &Program, e: &Classified) -> Option<Assumable> {
    e.assumable.clone().or_else(|| {
        let Verdict::Residual(reasons) = &e.verdict else { return None };
        let condition = reasons.iter().find_map(|r| r.condition.as_ref())?;
        Some(condition_at(program, def_module(program, e.info.id.item), e.info.origin.span, condition))
    })
}

/// The `assume` of `condition`, which proves the check of the operation at `span`: before the statement that contains
/// the operation, if it has a place in front of it.
fn condition_at(program: &Program, module: ModuleId, span: Span, condition: &str) -> Assumable {
    let module = program.module(module);
    let statement = insertable_before(&module.ast, &module.source, span);
    Assumable { condition: condition.to_string(), place: statement.map_or(AssumePlace::Operation, AssumePlace::Before) }
}

/// `d` with the hint (and, where the program has a line in front of the operation, the fix) to write the check as the
/// `assume` `a`.
fn assume_instead(program: &Program, a: &Assumable, d: Diag) -> Diag {
    let source = &program.module(d.module).source;
    let at = match a.place {
        AssumePlace::Before(at) if starts_line(source, at) => at,
        AssumePlace::Before(_) | AssumePlace::Operation => return d.hint(assume_hint(&a.condition, "the operation")),
        AssumePlace::ScopeEnd => return d.hint(assume_hint(&a.condition, "the end of the scope")),
    };
    let line_start = source[..at.lo].rfind('\n').map_or(0, |i| i + 1);
    let indent = &source[line_start..at.lo];
    let edit = format!("assume {}\n{indent}", a.condition);
    let title = format!("check it at run time where the program knows it holds: insert `assume {}`", a.condition);
    d.fix(Fix::replace(title, Span::new(at.lo, at.lo), edit))
}

fn assume_hint(condition: &str, before: &str) -> String {
    format!("check it at run time where the program knows it holds: `assume {condition}` before {before}")
}

#[cfg(test)]
mod tests {
    use crate::driver::check_source;

    /// Strict mode with every category offers to insert an `assume` for each check whose condition can be written, and
    /// the program compiles with it.
    #[test]
    fn the_offered_assume_proves_the_check() {
        for (function, condition) in [
            ("u32 f([]u32 xs, usize i) {\n    xs[i]\n}", "i < xs.len"),
            ("u32 f([u32; 4] xs, usize i) {\n    x := xs[i]\n    x\n}", "i < xs.len"),
            (
                "u32 f([]u32 xs, []usize idx) {\n    mut u32 t = 0\n    for k in idx {\n        t = t ^\n            \
                 xs[k]\n    }\n    t\n}",
                "k < xs.len",
            ),
            ("u32 f(u32 a, u32 b) {\n    a / b\n}", "b != 0"),
            ("i32 f(i32 a, []i32 ds: ds.len > 0) {\n    d := ds[0]\n    return a / d\n}", "d > 0"),
            ("u32 f([]u32 ds: ds.len > 1) {\n    a := ds[0]\n    b := ds[1]\n    a - b\n}", "b <= a"),
            ("u32 f(u32 a, []u32 ds: ds.len > 0) {\n    s := ds[0]\n    a << s\n}", "s < 32"),
            ("i32 f([]i32 ds: ds.len > 0) {\n    d := ds[0]\n    -d\n}", "d > -2147483648"),
            ("[]u32 f([]u32 xs, usize i, usize j) {\n    xs[i..j]\n}", "i <= j && j <= xs.len"),
            ("[]u32 f([]u32 xs, usize j) {\n    return xs[..j]\n}", "j <= xs.len"),
            ("usize f([u32] xs, usize i) {\n    s := xs[i..]\n    s.len\n}", "i <= xs.len"),
            ("[]u32 f([]u32 xs) {\n    xs[2..5]\n}", "5 <= xs.len"),
            ("u32 f(u32 a, u32 b) {\n    a + b\n}", "a <= 2147483647 && b <= 2147483647"),
        ] {
            let src = format!("@!strict(all)\npub {function}\nu8 main() {{ 0 }}\n");
            let found = check_source(&src);
            assert_eq!(found.len(), 1, "{function}: {found:#?}");
            let title = format!("check it at run time where the program knows it holds: insert `assume {condition}`");
            let fix = found[0].fixes.iter().find(|f| f.title == title);
            let fixed = fix.unwrap_or_else(|| panic!("{function}: {:#?}", found[0])).apply(&src);
            let left = check_source(&fixed);
            assert!(left.is_empty(), "{fixed}: {left:#?}");
        }
    }
}
