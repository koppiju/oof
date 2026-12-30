//! Static and strict mode (book: `hbc/static-mode.md`): residual checks in code that requires their absence are
//! compile errors. Strict mode (`@strict`, `--strict`, D104) forbids the checks the compiler inserts but allows the
//! checks of `assume` statements, so that every runtime check is written in the source; static mode (`@static`,
//! `--static`) forbids both. The arguments of either (`@static(..)`, `--strict=..`) name the categories of checks it is
//! about ([`CheckCategory`]); without arguments it is about all of them (D-2026-12-25y). The entries of the
//! instrumentation table are judged in [`violations`], the integer operations and the slices in
//! [`operation_violations`], the stack checks in `super::stack::violations`. The strictest declaration of the item
//! decides, too, whether the program may write a check itself: an `assume` proves a bounds check, and static code has
//! none.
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
    AssumePlace, Assumable, CheckCategory, Classified, InstrTable, ModeRequest, ReasonKind, SiteRole,
    StaticDecl, StaticMode, StaticOrigin, Verdict, is_guard_claim,
};
use crate::datastructures::ir::mir::{Body, InstrId, RtKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::sigs::Typed;
use crate::passes::hbc::HbcOutput;
use crate::passes::resolver::Program;
use crate::utils::diag::{Diag, Fix, Severity};
use crate::utils::fx_hash::{FxHashMap, FxHashSet};
use crate::utils::items::{def_module, in_raw_memory, in_runtime, item_path};

use super::checked_operations::{self, CheckedEntry};
use super::held_views::Registrations;
use super::statement::{insertable_before, starts_line};
use super::{entry_diag, with_fixes};

/// What static mode requires of the items of a program: their declarations, the flags for the whole program and,
/// where it is in force, the rule that the standard library is compiled in `@static(all)` mode (D-2026-12-17e).
pub struct Requirements<'a> {
    program: &'a Program,
    typed: &'a Typed,
    /// what the flags require of the whole program (`--static`, `--strict`, with or without categories)
    whole: StaticDecl,
    /// whether the library is compiled in `@static(all)` mode ([`crate::driver::Options::static_library`])
    library_rule: bool,
}

impl<'a> Requirements<'a> {
    /// The requirements of the items of `program`, with `whole` required of the whole program and, with
    /// `library_rule`, the library compiled in `@static(all)` mode.
    pub fn new(program: &'a Program, typed: &'a Typed, whole: StaticDecl, library_rule: bool) -> Self {
        Requirements { program, typed, whole, library_rule }
    }

    /// What is required of the function `item`: its own declaration, then the library's rule (if it is in force and
    /// `item` belongs to the library, and always for the runtime layer `rt`, D-2026-12-22j: the runtime's operations
    /// cannot call checks of the runtime), then the program's.
    pub fn of(&self, item: DefId) -> StaticDecl {
        if !(self.library_rule && self.in_library(item) || in_runtime(self.program, item)) {
            return self.without_library_rule(item);
        }
        let library = StaticDecl::new(StaticMode::Checks, None, StaticOrigin::Library);
        self.declared(item).max(library).max(self.whole)
    }

    /// What is required of the function `item` by its own declaration and the program's flags, without the rule for
    /// the library: for checks the program causes in library code (a recursion through its callbacks).
    pub fn without_library_rule(&self, item: DefId) -> StaticDecl {
        self.declared(item).max(self.whole)
    }

    /// What is required of a check of kind `kind` in the function `item`. The lifetime checks of `mem::destroy` and
    /// `heap::dealloc` are about the links that the program makes into its memory, so the rule for the library does not
    /// forbid them.
    fn of_check(&self, item: DefId, kind: RtKind) -> StaticDecl {
        match kind {
            RtKind::LifetimeCheck if in_raw_memory(self.program, item) => self.without_library_rule(item),
            _ => self.of(item),
        }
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

/// Why a check of an item is an error: the declaration that forbids it, and the strictest one of the item.
#[derive(Debug, Clone, Copy)]
pub(super) struct Request {
    /// the declaration that forbids the check
    by: ModeRequest,
    /// the category of the check; `None` for the check of an `assume`, which every static declaration forbids
    category: Option<CheckCategory>,
    /// the strictest declaration of the item, for whatever category; it decides whether an `assume` may take the place
    /// of the check
    strictest: ModeRequest,
}

impl Request {
    /// The request of `decl` that forbids a residual operation of kind `kind`; `None` if it is allowed.
    fn for_kind(decl: &StaticDecl, kind: RtKind) -> Option<Request> {
        if kind == RtKind::Assumption {
            let by = decl.strictest().filter(|r| r.mode == StaticMode::Checks)?;
            return Some(Request { by, category: None, strictest: by });
        }
        Request::for_category(decl, CheckCategory::of_kind(kind)?)
    }

    /// The request of `decl` that forbids the checks of `category`; `None` if they are allowed.
    pub(super) fn for_category(decl: &StaticDecl, category: CheckCategory) -> Option<Request> {
        Some(Request { by: decl.category(category)?, category: Some(category), strictest: decl.strictest()? })
    }

    /// The name of the mode that forbids the check: "static mode" or "strict mode".
    fn mode_name(self) -> &'static str {
        self.by.mode.name()
    }

    /// Whether the program may write the check itself, as an `assume`.
    fn allows_assume(self) -> bool {
        self.strictest.mode == StaticMode::Strict
    }

    /// `d`, the error of a check that the request forbids, with where it is requested and, if another declaration makes
    /// the item static, where that is.
    pub(super) fn explain(self, program: &Program, d: Diag) -> Diag {
        let d = declared_at(program, d, self.by, self.category);
        if self.strictest.mode > self.by.mode { declared_at(program, d, self.strictest, None) } else { d }
    }
}

/// `d` with where `by`, which forbids the check of `category`, is requested: a label at the attribute or a note for the
/// whole program or the library, and how to allow the checks of the category again. (No hint proposes to give up memory
/// safety.)
fn declared_at(program: &Program, d: Diag, by: ModeRequest, category: Option<CheckCategory>) -> Diag {
    let what = match category.filter(|_| by.named.is_some()) {
        Some(c) => format!("{} for {} (`{}`)", by.mode.name(), c.checks(), c.name()),
        None => by.mode.name().to_string(),
    };
    let keyword = by.mode.keyword();
    let optional = category.filter(|c| *c != CheckCategory::Memory);
    match by.origin {
        StaticOrigin::Attribute(module, span) => {
            let d = d.label(module, span, format!("{what} is declared here"));
            let inner = program.module(module).source[span.lo..span.hi].starts_with("@!");
            let attribute = format!("@{}{keyword}", if inner { "!" } else { "" });
            match optional {
                Some(c) => d.hint(narrower(by, c, &attribute, |names| format!("{attribute}({})", names.join(", ")))),
                None => d,
            }
        }
        StaticOrigin::Program => {
            let flag = category.map_or_else(|| format!("--{keyword}"), |c| by.flag(c));
            let d = d.note(format!("{what} is requested for the whole program (`{flag}`)"));
            match optional.filter(|_| by.named.is_none()) {
                Some(c) => d.hint(narrower(by, c, &flag, |names| format!("{flag}={}", names.join(",")))),
                None => d,
            }
        }
        StaticOrigin::Library => d.note(
            "the standard library is compiled in static mode for every category (`@static(all)`): its code must not \
             keep any runtime check, so this is a defect of the library (please report it with the program)",
        ),
    }
}

/// How to change the declaration `by`, written `written`, so that it does not cover `category`; `write` gives the
/// declaration that covers the named categories only.
fn narrower(by: ModeRequest, category: CheckCategory, written: &str, write: impl Fn(&[&str]) -> String) -> String {
    let checks = category.checks();
    match by.named {
        None => format!(
            "`{written}` without categories covers all of them; name those that it should cover to allow the {checks}, \
             e.g. `{}` for memory safety only",
            write(&[CheckCategory::Memory.name()])
        ),
        Some(named) => match named.without(category).names().as_slice() {
            [] => format!("to allow the {checks} here again, remove the attribute"),
            others => format!("to allow the {checks} here again, write `{}`", write(others)),
        },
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
            let request = Request::for_kind(&requirements.of_check(e.info.id.item, e.info.id.kind), e.info.id.kind)?;
            Some(match preconditions.get(&e.info.id) {
                Some(error) => {
                    let program = requirements.program;
                    let assumed = assumable(program, e).filter(|_| request.allows_assume());
                    let error = assumed.iter().fold(error.clone(), |d, a| assume_instead(program, a, d));
                    request.explain(program, error)
                }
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
    let strict = request.allows_assume();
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
    request.explain(program, d)
}

/// The error for the residual entry `e`, forbidden by `request`: the entry's text, its reasons and hints, where the
/// mode is requested and the declarations the reasons are about; in strict mode, the `assume` that replaces the check.
fn violation(program: &Program, registrations: &Registrations, e: &Classified, request: Request) -> Diag {
    let id = &e.info.id;
    let guard = is_guard_claim(&e.info.description);
    let what = match id.kind {
        RtKind::Assumption => format!("the assumption {id}"),
        RtKind::Unreachable if guard => format!("the test {id} of a matched value after its guard"),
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
    let d = match id.kind {
        RtKind::Assumption => d
            .note("static code requires proofs at compile time, whatever categories it names: an `assume` is checked at \
                   run time")
            .hint("prove the condition with a test the compiler sees (`if`), or use strict mode, which allows `assume`"),
        RtKind::Unreachable if guard => d
            .note(format!("{mode} requires a proof at compile time that a guard does not change the matched value")),
        RtKind::Unreachable => d
            .note(format!(
                "{mode} requires every `unreachable` to be proven at compile time: an unproven one is a runtime check \
                 that may panic"
            ))
            .hint("let the compiler see why the point cannot be reached (see the notes above), or panic explicitly \
                   with `oof \"...\"!!` if reaching it is possible"),
        RtKind::MeasureCheck => d
            .note(format!(
                "{mode} requires every measure (`decreases`) to be proven at compile time: an unproven one is a runtime \
                 check that may panic"
            ))
            .hint("let the compiler see why the measure decreases (see the notes above), or remove `decreases` where \
                   the compiler proves the loop or recursion to end by itself (`--report=termination`)"),
        RtKind::PreconditionCheck => d
            .note(format!(
                "{mode} requires every precondition of a call to be proven at compile time: without it, the compiler \
                 checks an unproven one at run time before the call"
            ))
            .hint("test the condition before the call (`if .. { .. }`), or add it to the preconditions of the calling \
                   function"),
        kind if request.allows_assume() => {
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
        kind => {
            let what = if kind == RtKind::BoundsCheck { "the bounds of every access" } else { "memory safety" };
            d.note(format!(
                "{mode} requires {what} to be proven at compile time: the analysis could not prove that this check always \
                 succeeds, for the reasons above"
            ))
        }
    };
    let d = request.explain(program, d);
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
    use std::collections::BTreeMap;

    use super::*;
    use crate::datastructures::stack::STACK_CHECK_ID;
    use crate::driver::check_source;
    use crate::passes::report::checked_operations::{DIVISION_CODE, OVERFLOW_CODE};

    /// The letters of the table rows of `book` that start with a code or a name in backticks, by that name: those of the
    /// column `column`.
    fn letters(book: &str, column: usize) -> BTreeMap<String, Vec<char>> {
        let rows = book.lines().filter(|l| l.starts_with("| `"));
        let row = |l: &str| {
            let cells: Vec<&str> = l.split('|').map(str::trim).collect();
            let quoted = cells[column].split('`').skip(1).step_by(2);
            let letters = quoted.filter_map(|q| q.parse::<char>().ok()).filter(char::is_ascii_uppercase).collect();
            (cells[1].trim_matches('`').to_string(), letters)
        };
        rows.map(row).collect()
    }

    /// Every kind of check belongs to exactly one category, except the check of an `assume`; the tables of the book list
    /// the same letters.
    #[test]
    fn every_kind_of_check_belongs_to_one_category() {
        const CHECKS: &str = include_str!("../../../../docs/language-reference/src/hbc/runtime-checks.md");
        const STATIC_MODE: &str = include_str!("../../../../docs/language-reference/src/hbc/static-mode.md");
        let mut codes: BTreeMap<char, CheckCategory> = BTreeMap::from([
            (OVERFLOW_CODE, CheckCategory::Arith),
            (DIVISION_CODE, CheckCategory::Arith),
            (STACK_CHECK_ID.chars().next().expect("a letter"), CheckCategory::Stack),
        ]);
        for kind in RtKind::ALL {
            let category = CheckCategory::of_kind(kind);
            assert_eq!(category.is_some(), kind.is_check() && kind != RtKind::Assumption, "{kind:?}");
            if let Some(category) = category {
                assert_eq!(codes.insert(kind.code(), category), None, "{kind:?} shares its letter");
            }
        }
        // the checks the book describes are these, `assume` and waiting for a lock
        let described = letters(CHECKS, 1).into_values().flatten().filter(|c| !"SK".contains(*c));
        assert_eq!(described.collect::<std::collections::BTreeSet<_>>(), codes.keys().copied().collect());
        let table = letters(STATIC_MODE, 2);
        for category in CheckCategory::ALL {
            let mut listed = table[category.name()].clone();
            listed.sort_unstable();
            let expected: Vec<char> = codes.iter().filter(|(_, c)| **c == category).map(|(code, _)| *code).collect();
            assert_eq!(listed, expected, "the letters of `{}`", category.name());
        }
    }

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
            ("u32 g(u32 a: a != 7) {\n    a\n}\npub u32 f([]u32 ds: ds.len > 0) {\n    d := ds[0]\n    g(d)\n}", "d != 7"),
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
